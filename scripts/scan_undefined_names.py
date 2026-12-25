"""Static scan: identifiers referenced in changed Lean files that are declared nowhere
(project + Mathlib + Lean core sources found under .lake/packages and the elan toolchain).
Heuristic (no elaboration): matches on the last dotted component."""
import re, pathlib, sys, os, glob

ROOT = pathlib.Path(__file__).resolve().parent.parent
mods = [m.strip() for m in (ROOT / "scripts" / "colab_modules.txt").read_text().splitlines() if m.strip()]
targets = [ROOT / (m.replace(".", "/") + ".lean") for m in mods]

decl_re = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
                     r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom|alias)\s+([^\s:({\[]+)", re.M)
field_re = re.compile(r"^\s{2,}([a-zA-Z_][\w']*)\s*:", re.M)       # structure fields
ctor_re = re.compile(r"^\s*\|\s*([a-zA-Z_][\w']*)", re.M)           # inductive ctors / match arms

declared = set()
src_roots = [ROOT / "NoThreeInLine", ROOT / ".lake" / "packages"]
tc = pathlib.Path(os.path.expanduser("~/.elan/toolchains"))
if tc.exists():
    src_roots += list(tc.glob("*/src/lean"))
nfiles = 0
for r in src_roots:
    for f in r.rglob("*.lean"):
        try:
            t = f.read_text(encoding="utf-8", errors="replace")
        except Exception:
            continue
        nfiles += 1
        for m in decl_re.finditer(t):
            declared.add(m.group(1).split(".")[-1])
        for m in field_re.finditer(t):
            declared.add(m.group(1))
        for m in ctor_re.finditer(t):
            declared.add(m.group(1))

tok_re = re.compile(r"(?<![\w.'`])((?:[A-Za-z_][\w']*\.)*(?:[a-z][\w']*_[\w']*|[a-z]+[A-Z][A-Za-z0-9']*))")
binder_re = re.compile(r"(?:\bfun\b|\blet\b|\bhave\b|\bobtain\b|\bset\b|\bintro\b|\brintro\b|\bcases\b|⟨|\(|\{)\s*([^:=⟩)]*)")
TACTICS = {"conv_lhs", "conv_rhs", "exact_mod_cast", "field_simp", "linear_combination", "push_cast",
           "set_option", "simp_rw", "split_ifs", "interval_cases", "fin_cases", "norm_num", "norm_cast",
           "rw_mod_cast", "apply_fun", "simp_all", "by_contra", "by_cases", "push_neg", "refine_lift",
           "apply_mod_cast", "assumption_mod_cast", "filter_upwards", "induction_on", "exists_prop",
           "decide_eq_true", "native_decide", "simp_arith", "gcongr_discharger", "positivity_ext"}
TO_MUL = [("sum", "prod"), ("add", "mul"), ("zero", "one"), ("neg", "inv"), ("sub", "div"),
          ("abs", "mabs"), ("nsmul", "pow"), ("zsmul", "zpow"), ("nonneg", "one_le"), ("pos", "one_lt")]

def known(last):
    if last in declared or last in TACTICS:
        return True
    cands = {last}
    for a, m in TO_MUL:
        cands |= {c.replace(a, m) for c in cands}
    return any(c in declared for c in cands)

report = {}
for f in targets:
    if not f.exists():
        continue
    t = f.read_text(encoding="utf-8", errors="replace")
    t = re.sub(r"/-[\s\S]*?-/", "", t)
    t = re.sub(r"--[^\n]*", "", t)
    t = re.sub(r"`[^`\n]*`", "", t)
    local = set(re.findall(r"\b([a-zA-Z_][\w']*)\b\s*(?=[:,⟩)]|\s+:=)", t))  # crude local binder names
    miss = set()
    for m in tok_re.finditer(t):
        name = m.group(1)
        last = name.split(".")[-1]
        if known(last) or last in local:
            continue
        head = name.split(".")[0] if "." in name else ""
        if head and head[0].islower() and head not in ("le", "lt", "ne", "eq") and "_" not in head:
            continue  # dot-notation on a local hypothesis/term, e.g. `hSum.tendsto_sum_nat`
        if re.match(r"^h[A-Z0-9_]|^h_", last):  # hypothesis-style names
            continue
        miss.add(name)
    if miss:
        report[f.relative_to(ROOT).as_posix()] = sorted(miss)

print(f"scanned decl sources: {nfiles} files, {len(declared)} names")
tot = 0
for k, v in report.items():
    tot += len(v)
    print(f"\n{k} ({len(v)}):")
    for n in v:
        print("   ", n)
print(f"\nTOTAL suspicious names: {tot} in {len(report)} files")
