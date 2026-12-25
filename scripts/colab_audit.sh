#!/usr/bin/env bash
set -Eeuo pipefail

export PATH="$HOME/.elan/bin:$PATH"
REPO="${REPO:-/content/no-three-in-line-lean}"
RUN_LEANCHECKER="${RUN_LEANCHECKER:-1}"
cd "$REPO"

TMP_AUDIT=$(mktemp -d "${TMPDIR:-/tmp}/no3-audit.XXXXXXXX")
trap 'rm -rf "$TMP_AUDIT"' EXIT

echo "=== [0/7] Machine, Locked Toolchain & Package Revision Verification ==="
echo "CPU cores: $(nproc)"
free -h
df -h "$REPO"
lean --version | tee "$TMP_AUDIT/lean_version.txt"
lake --version
echo "lean-toolchain: $(cat lean-toolchain)"

python3 -I - "$TMP_AUDIT/lean_version.txt" <<'PY'
import json, pathlib, subprocess, sys

def fail(msg: str):
    print(f"FAIL: {msg}", file=sys.stderr)
    raise SystemExit(1)

root = pathlib.Path.cwd()
tc = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
if tc != "leanprover/lean4:v4.36.0":
    fail(f"unexpected lean-toolchain: {tc!r}")
lv = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
if "version 4.36.0," not in lv or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in lv:
    fail(f"unexpected lean --version output: {lv!r}")
manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
pkgs = manifest.get("packages", [])
if not pkgs:
    fail("empty packages list in lake-manifest.json")
for pkg in pkgs:
    name = pkg["name"]
    want_rev = pkg["rev"]
    pdir = root / ".lake" / "packages" / name
    if not pdir.is_dir():
        fail(f"missing locked package directory: {pdir}")
    got_rev = subprocess.check_output(
        ["git", "--no-optional-locks", "-C", str(pdir), "rev-parse", "HEAD"],
        text=True,
    ).strip()
    if got_rev != want_rev:
        fail(f"package {name} rev mismatch: {got_rev} != {want_rev}")
    diff_rc = subprocess.run(
        ["git", "--no-optional-locks", "-c", "core.fsmonitor=false", "-C", str(pdir),
         "diff", "--quiet", "--no-ext-diff", "HEAD", "--"],
        check=False,
    ).returncode
    if diff_rc != 0:
        fail(f"package {name} has dirty working tree")
print(f"PASS: locked toolchain v4.36.0 and {len(pkgs)}/9 package revisions verified clean.")
PY

echo "=== [1/7] Stateful Lean Lexer Scan (All Library & Script Lean Files) ==="
python3 -I - <<'PY'
import pathlib, re, sys

def fail(msg: str):
    print(f"FAIL: {msg}", file=sys.stderr)
    raise SystemExit(1)

def lex_lean_code_tokens(text: str):
    """Yield (line_no, token) for Lean identifiers strictly outside comments, strings, chars.

    Handles nested block comments, raw strings, normal strings, interpolated strings
    (e.g. s!"...{expr}..." with nested braces/strings and {{ escapes), char literals,
    and French-guillemet quoted identifiers («...»).
    """
    n = len(text)
    i = 0
    line = 1
    interp_braces = []
    interp_start_lines = []

    def scan_interp_str(pos: int, cur_line: int, start_line: int):
        while pos < n:
            c = text[pos]
            if c == '\\':
                if pos + 1 < n and text[pos + 1] == '\n':
                    cur_line += 1
                pos += 2
            elif c == '{':
                if pos + 1 < n and text[pos + 1] == '{':
                    pos += 2
                else:
                    interp_braces.append(0)
                    interp_start_lines.append(start_line)
                    return pos + 1, cur_line
            elif c == '"':
                return pos + 1, cur_line
            else:
                if c == '\n':
                    cur_line += 1
                pos += 1
        fail(f"unterminated interpolated string starting at line {start_line}")

    while i < n:
        ch = text[i]
        # Track brace balance inside active interpolated string expressions
        if interp_braces:
            if ch == '{':
                interp_braces[-1] += 1
                i += 1
                continue
            if ch == '}':
                if interp_braces[-1] > 0:
                    interp_braces[-1] -= 1
                    i += 1
                    continue
                interp_braces.pop()
                s_line = interp_start_lines.pop()
                i, line = scan_interp_str(i + 1, line, s_line)
                continue
        # Line comment --
        if ch == '-' and i + 1 < n and text[i + 1] == '-':
            i += 2
            while i < n and text[i] != '\n':
                i += 1
            continue
        # Nested block comment /- ... -/
        if ch == '/' and i + 1 < n and text[i + 1] == '-':
            depth = 1
            start_line = line
            i += 2
            while i < n and depth > 0:
                if text[i] == '\n':
                    line += 1
                    i += 1
                elif text[i] == '/' and i + 1 < n and text[i + 1] == '-':
                    depth += 1
                    i += 2
                elif text[i] == '-' and i + 1 < n and text[i + 1] == '/':
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth != 0:
                fail(f"unterminated block comment starting at line {start_line}")
            continue
        # Raw string r#"..."# (with 0+ #)
        if ch == 'r' and i + 1 < n and text[i + 1] in ('#', '"'):
            j = i + 1
            hashes = 0
            while j < n and text[j] == '#':
                hashes += 1
                j += 1
            if j < n and text[j] == '"':
                start_line = line
                i = j + 1
                closing = '"' + ('#' * hashes)
                pos = text.find(closing, i)
                if pos == -1:
                    fail(f"unterminated raw string starting at line {start_line}")
                line += text[i:pos].count('\n')
                i = pos + len(closing)
                continue
        # Interpolated string prefix !"..." (e.g. s!"...", m!"...", f!"...")
        if ch == '!' and i + 1 < n and text[i + 1] == '"':
            i, line = scan_interp_str(i + 2, line, line)
            continue
        # Normal string "..."
        if ch == '"':
            start_line = line
            i += 1
            closed = False
            while i < n:
                if text[i] == '\\':
                    if i + 1 < n and text[i + 1] == '\n':
                        line += 1
                    i += 2
                elif text[i] == '"':
                    i += 1
                    closed = True
                    break
                else:
                    if text[i] == '\n':
                        line += 1
                    i += 1
            if not closed:
                fail(f"unterminated string literal starting at line {start_line}")
            continue
        # Char literal 'x' or '\n' (Lean identifiers can contain prime `'`, e.g. x')
        if ch == '\'' and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in ('_', '\'', '»'))):
            if i + 1 < n and text[i + 1] == '\\':
                j = i + 2
                while j < n and text[j] not in ('\'', '\n'):
                    j += 1
                if j < n and text[j] == '\'':
                    i = j + 1
                    continue
            elif i + 2 < n and text[i + 2] == '\'' and text[i + 1] != '\n':
                i += 3
                continue
        if ch == '\n':
            line += 1
            i += 1
            continue
        # Identifier or dotted identifier (including French-guillemet «...» segments)
        if ch.isalpha() or ch == '_' or ch == '«':
            tok_line = line
            parts = []
            while i < n:
                if text[i] == '«':
                    q_start = line
                    j = i + 1
                    while j < n and text[j] != '»':
                        if text[j] == '\n':
                            line += 1
                        j += 1
                    if j >= n:
                        fail(f"unterminated quoted identifier starting at line {q_start}")
                    parts.append(text[i + 1:j])
                    i = j + 1
                elif text[i].isalpha() or text[i] == '_':
                    j = i + 1
                    while j < n and (text[j].isalnum() or text[j] in ('_', '\'')):
                        j += 1
                    parts.append(text[i:j])
                    i = j
                else:
                    break
                if i < n and text[i] == '.' and i + 1 < n and (text[i + 1].isalpha() or text[i + 1] in ('_', '«')):
                    i += 1
                    continue
                break
            yield tok_line, ".".join(parts)
            continue
        i += 1
    if interp_braces:
        fail(f"unterminated interpolated string expression starting at line {interp_start_lines[-1]}")

root = pathlib.Path.cwd()
files = (
    sorted((root / "NoThreeInLine").rglob("*.lean"))
    + [root / "NoThreeInLine.lean"]
    + sorted((root / "scripts").rglob("*.lean"))
)

FORBIDDEN = {
    "sorry", "sorryAx", "admit", "axiom", "unsafe",
    "implemented_by", "extern", "csimp", "partial",
    "ofReduceBool", "ofReduceNat", "Lean.ofReduceBool",
    "Lean.ofReduceNat", "Lean.trustCompiler", "trustCompiler",
}
ALLOWED_NATIVE = {
    "NoThreeInLine/Continuum/Phase2Cert/GridBridge.lean": 2,
    "NoThreeInLine/Continuum/CertM400Global.lean": 11,
}
for idx in range(32):
    ALLOWED_NATIVE[f"NoThreeInLine/Continuum/Phase2Cert/Chunk{idx:02d}.lean"] = 2

bad = []
native_counts = {}
for f in files:
    rel = f.relative_to(root).as_posix()
    text = f.read_text(encoding="utf-8")
    for line_no, tok in lex_lean_code_tokens(text):
        parts = tok.split(".")
        if tok in FORBIDDEN or any(p in FORBIDDEN for p in parts):
            bad.append(f"{rel}:{line_no}: forbidden token `{tok}`")
        if tok == "native_decide" or "native_decide" in parts:
            native_counts[rel] = native_counts.get(rel, 0) + 1

if bad:
    print("FORBIDDEN TOKENS FOUND:")
    print("\n".join(bad[:50]))
    fail(f"{len(bad)} forbidden token hits")
if native_counts != ALLOWED_NATIVE:
    fail(f"native_decide inventory mismatch!\n  got={native_counts}\n  want={ALLOWED_NATIVE}")

print(
    f"PASS: lexed {len(files)} Lean files -- 0 forbidden tokens; "
    f"native_decide exact match: 66 Phase-2 + 11 legacy CertM400Global = 77 total."
)
PY

echo "=== [2/7] Verify Complete 517-Module .olean Closure & Lean 4.36.0 Headers ==="
python3 -I - <<'PY'
import pathlib, re, sys

def fail(msg: str):
    print(f"FAIL: {msg}", file=sys.stderr)
    raise SystemExit(1)

root = pathlib.Path.cwd()
lib = root / ".lake" / "build" / "lib" / "lean"
EXPECTED_HEADER = b"olean\x02\x014.36.0".ljust(40, b"\x00")
EXPECTED_COMMIT = b"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"

def strip_comments(text: str) -> str:
    out = []
    n = len(text)
    i = 0
    while i < n:
        ch = text[i]
        if ch == '-' and i + 1 < n and text[i + 1] == '-':
            i += 2
            while i < n and text[i] != '\n':
                i += 1
        elif ch == '/' and i + 1 < n and text[i + 1] == '-':
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text[i] == '\n':
                    out.append('\n')
                    i += 1
                elif text[i] == '/' and i + 1 < n and text[i + 1] == '-':
                    depth += 1
                    i += 2
                elif text[i] == '-' and i + 1 < n and text[i + 1] == '/':
                    depth -= 1
                    i += 2
                else:
                    i += 1
            out.append(' ')
        elif ch == '"':
            out.append(ch)
            i += 1
            while i < n:
                out.append(text[i])
                if text[i] == '\\' and i + 1 < n:
                    out.append(text[i + 1])
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)

def local_imports(mod: str):
    rel = mod.replace(".", "/") + ".lean"
    p = root / rel
    if not p.is_file():
        fail(f"missing source for module {mod}: {p}")
    imps = []
    cleaned = strip_comments(p.read_text(encoding="utf-8"))
    for line in cleaned.splitlines():
        m = re.match(r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+([A-Za-z_][A-Za-z0-9_.]*)", line)
        if m:
            target = m.group(1)
            if target == "NoThreeInLine" or target.startswith("NoThreeInLine."):
                imps.append(target)
    return imps

seen = set()
stack = ["NoThreeInLine.VerificationTarget", "NoThreeInLine.AxiomAudit"]
while stack:
    m = stack.pop()
    if m in seen:
        continue
    seen.add(m)
    for dep in local_imports(m):
        if dep not in seen:
            stack.append(dep)

if len(seen) != 517:
    fail(f"unexpected transitive local module count for VerificationTarget+AxiomAudit: {len(seen)} (expected 517)")

for mod in sorted(seen):
    ol = lib / (mod.replace(".", "/") + ".olean")
    if not (ol.is_file() and not ol.is_symlink() and ol.stat().st_size > 96):
        fail(f"missing/invalid .olean for {mod}: {ol}")
    hdr = ol.open("rb").read(96)
    if hdr[:40] != EXPECTED_HEADER or hdr[40:80] != EXPECTED_COMMIT:
        fail(f"bad .olean header in {mod}")

print(f"PASS: all {len(seen)}/517 required .olean artifacts present with verified Lean 4.36.0 headers.")
PY

echo "=== [3/7] Verify VerificationTarget.lean ==="
if ! lake env lean NoThreeInLine/VerificationTarget.lean >"$TMP_AUDIT/vt.log" 2>&1; then
  cat "$TMP_AUDIT/vt.log"
  exit 1
fi
cat "$TMP_AUDIT/vt.log"

echo "=== [4/7] Verify AxiomAudit.lean ==="
if ! lake env lean NoThreeInLine/AxiomAudit.lean >"$TMP_AUDIT/ax.log" 2>&1; then
  cat "$TMP_AUDIT/ax.log"
  exit 1
fi
cat "$TMP_AUDIT/ax.log"

echo "=== [5/7] Verify scripts/colab_axiom_audit.lean (In-Kernel Independent Audit) ==="
if ! lake env lean scripts/colab_axiom_audit.lean >"$TMP_AUDIT/ind.log" 2>&1; then
  cat "$TMP_AUDIT/ind.log"
  exit 1
fi
cat "$TMP_AUDIT/ind.log"

echo "=== [6/7] Strict Fail-Closed External Cross-Check Parser (No assert, Total Consumption) ==="
python3 -I - "$TMP_AUDIT/vt.log" "$TMP_AUDIT/ax.log" "$TMP_AUDIT/ind.log" <<'PY'
import pathlib, re, sys

def fail(msg: str):
    print(f"FAIL: {msg}", file=sys.stderr)
    raise SystemExit(1)

root = pathlib.Path.cwd()
vt_log = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
ax_log = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
ind_log = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")

STD = {"Classical.choice", "propext", "Quot.sound"}
A = "NoThreeInLine.Continuum.Phase2Cert."
C = "NoThreeInLine.Closure."
E = "NoThreeInLine.Continuum."
SUFFIX = "._native.native_decide.ax_1_1"

PHASE66 = {
    A + k + SUFFIX
    for k in [
        "certStageArr_eq",
        "certValArr_eq",
        *[f"chunk{i:02d}_{t}_ok" for i in range(32) for t in ("cover", "stages")],
    ]
}
if len(PHASE66) != 66:
    fail("internal whitelist error")

CLOSED10 = {
    "paperMainTarget_unconditional",
    E + "phase2Cert_proved",
    *(
        C + n
        for n in (
            "paperMainTarget_unconditional",
            "phase2CertProp_proved",
            "concretePaperFullFourTails_unconditional",
            "thm14_unconditional",
            "exactFloorPointCount_unconditional",
            "f2_strict_unconditional",
            "f2_gt_coeff_unconditional",
            "sharp_qSl_exit_unconditional",
        )
    ),
}
LEGACY = {
    E + "certM400_total_mass": {E + "checkTotalSumM400_true" + SUFFIX + "✝"},
    E + "certM400_tightest_leaf_subcritical": {E + "tightestLeaf_val_eq" + SUFFIX + "✝"},
    E + "certM400_all_directions": {
        E + "check" + n + "M400_true" + SUFFIX + "✝"
        for n in ("MaxCell", "Rows", "Cols", "DiagPos", "DiagNeg", "HalfHPos", "HalfHNeg", "HalfVPos", "HalfVNeg")
    },
}
ZERO_AXIOM_OK = {
    "NoThreeInLineCert.homogeneous_scaling_margin_M400",
    "NoThreeInLineCert.phase1_M400_kernel_verified",
    "NoThreeInLineCert.tightest_leaf_M400_kernel_verified",
    "NoThreeInLineCert.directional_capacity_M400_kernel_verified",
    "NoThreeInLine.Closure.bool_toNat_sq_eq",
}
EXPECTED_COUNTS = {
    "VerificationTarget": 10,
    "AxiomAudit": 288,
    "IndependentAudit": 34,
}
AX_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.]*✝?$")
GUARD_EXACT = "INDEPENDENT_AUDIT_OK modules=516 proofs=29359 project=77 main=66"

def expected_targets(src_rel: str):
    txt = (root / src_rel).read_text(encoding="utf-8")
    return re.findall(r"(?m)^#print axioms (\S+)[ \t]*$", txt)

def check_log(label: str, text: str, want_list: list[str], require_guard: bool = False):
    if "sorryAx" in text:
        fail(f"{label}: forbidden sorryAx detected")
    if label in EXPECTED_COUNTS and len(want_list) != EXPECTED_COUNTS[label]:
        fail(f"{label}: expected {EXPECTED_COUNTS[label]} #print axioms directives, got {len(want_list)}")
    ls = text.splitlines()
    pos = 0
    verified = {}
    for expected in want_list:
        if expected in verified:
            fail(f"{label}: duplicate expected directive {expected}")
        if pos >= len(ls):
            fail(f"{label}: missing axiom output for {expected}")
        line = ls[pos]
        pos += 1
        head = "'" + expected + "' "
        if not line.startswith(head):
            fail(f"{label}: expected record for {expected} at line {pos}, got {line[:100]!r}")
        tail = line[len(head):]
        if tail == "does not depend on any axioms":
            names = []
        else:
            pref = "depends on axioms: ["
            if not tail.startswith(pref):
                fail(f"{label}: malformed axiom header for {expected}: {tail[:80]!r}")
            raw = tail[len(pref):]
            while not raw.endswith("]"):
                if not (raw.endswith(",") and pos < len(ls) and ls[pos].startswith(" ")):
                    fail(f"{label}: malformed wrapped axiom list for {expected} near line {pos}")
                raw += ls[pos]
                pos += 1
            inner = raw[:-1]
            if not inner.strip():
                fail(f"{label}: forbidden empty bracket axiom list [] for {expected}")
            names = [x.strip() for x in inner.split(",")]
            if any(not AX_NAME_RE.fullmatch(x) for x in names) or len(set(names)) != len(names):
                fail(f"{label}: malformed or duplicate axiom entry for {expected}: {names[:10]}")
        ax = set(names)
        if expected in CLOSED10:
            if ax != (STD | PHASE66):
                missing = sorted((STD | PHASE66) - ax)
                extra = sorted(ax - (STD | PHASE66))
                fail(f"{label}: closed target {expected} mismatch (missing={missing[:5]}, extra={extra[:5]})")
        elif expected in LEGACY:
            if ax != (STD | LEGACY[expected]):
                fail(f"{label}: legacy target {expected} mismatch: got {sorted(ax)}")
        else:
            if not (ax <= STD):
                fail(f"{label}: pure target {expected} has extra axioms: {sorted(ax - STD)}")
            if not ax and expected not in ZERO_AXIOM_OK:
                fail(f"{label}: pure target {expected} unexpectedly dropped standard axioms")
        verified[expected] = ax

    if require_guard:
        if not (CLOSED10 <= set(want_list)):
            fail(f"{label}: CLOSED10 not fully covered")
        pure_want = [n for n in want_list if n not in CLOSED10]
        closed_want = [n for n in want_list if n in CLOSED10]
        expected_tail = (
            [f"REDUCTION {n} count={len(verified[n])}" for n in pure_want]
            + [f"CLOSED {n} standard=3 phase=66" for n in closed_want]
            + [GUARD_EXACT]
        )
        if ls[pos:] != expected_tail:
            fail(
                f"{label}: trailing guard/summary mismatch "
                f"(got {len(ls) - pos} lines vs expected {len(expected_tail)}; first={ls[pos:pos+1]})"
            )
    else:
        if pos != len(ls):
            fail(f"{label}: unexpected extra output at line {pos + 1}: {ls[pos]!r}")
    print(f"PASS {label}: {len(want_list)}/{len(want_list)} exact axiom records verified.")

want_vt = expected_targets("NoThreeInLine/VerificationTarget.lean")
want_ax = expected_targets("NoThreeInLine/AxiomAudit.lean")
want_ind = expected_targets("scripts/colab_axiom_audit.lean")

check_log("VerificationTarget", vt_log, want_vt, require_guard=False)
check_log("AxiomAudit", ax_log, want_ax, require_guard=False)
check_log("IndependentAudit", ind_log, want_ind, require_guard=True)
print(
    f"PASS EXACT AXIOM AUDIT: {len(want_vt)+len(want_ax)+len(want_ind)} total records "
    f"(10/10 closed targets == 3 std + 66 Phase-2; all pure targets <= 3 std; 0 sorryAx)."
)
PY

if [[ "$RUN_LEANCHECKER" == "1" ]]; then
  echo "=== [7/7] Fresh Kernel Replay (leanchecker --fresh --verbose NoThreeInLine.VerificationTarget) ==="
  if ! lake env leanchecker --fresh --verbose NoThreeInLine.VerificationTarget >"$TMP_AUDIT/leanchecker.log" 2>&1; then
    tail -n 60 "$TMP_AUDIT/leanchecker.log"
    exit 1
  fi
  tail -n 15 "$TMP_AUDIT/leanchecker.log"
  echo "KERNEL_REPLAY_OK"
  echo "=== [7/7] ALL COLAB ACCEPTANCE AUDIT CHECKS PASSED ==="
else
  echo "=== [7/7] Fresh Kernel Replay SKIPPED (RUN_LEANCHECKER=$RUN_LEANCHECKER) ==="
  echo "=== [7/7] PARTIAL AUDIT ONLY (NOT FULL ACCEPTANCE — rerun with RUN_LEANCHECKER=1) ==="
  exit 2
fi
