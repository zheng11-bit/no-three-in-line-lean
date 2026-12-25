import hashlib, pathlib, re, sys

ROOT = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parent.parent

root_imp = re.findall(
    r"^import\s+(NoThreeInLine(?:\.\w+)+)",
    (ROOT / "NoThreeInLine.lean").read_text(encoding="utf-8").replace("\r\n", "\n"),
    flags=re.M,
)
assert len(root_imp) == 39, f"Expected 39 root imports, got {len(root_imp)}"

mods = {}
for m in root_imp:
    p = ROOT / (m.replace(".", "/") + ".lean")
    txt = p.read_text(encoding="utf-8").replace("\r\n", "\n")
    local_imps = re.findall(r"^import\s+(NoThreeInLine(?:\.\w+)*)", txt, flags=re.M)
    math_imps = re.findall(r"^import\s+((?!NoThreeInLine)\S+)", txt, flags=re.M)
    mods[m] = (p, txt, local_imps, math_imps)

order, visited, visiting = [], set(), set()
def dfs(m):
    if m in visited:
        return
    assert m not in visiting, f"Cycle at {m}"
    visiting.add(m)
    for dep in mods[m][2]:
        if dep in mods:
            dfs(dep)
    visiting.remove(m)
    visited.add(m)
    order.append(m)

for m in root_imp:
    dfs(m)

math_imports = sorted({im for m in order for im in mods[m][3]})

audit_txt = (ROOT / "NoThreeInLine/AxiomAudit.lean").read_text(encoding="utf-8").replace("\r\n", "\n")
n_audited = len(re.findall(r"^#print\s+axioms\b", audit_txt, flags=re.M))

chunks = []
for im in math_imports:
    chunks.append(f"import {im}")
chunks.append("")
chunks.append("/-!")
chunks.append("# NoThreeInLineComplete -- Standalone Single-File Lean 4.36.0 + Mathlib4 Formalization")
chunks.append("")
chunks.append("Auto-assembled deterministically in topological dependency order from all 39 library")
chunks.append(f"modules of `NoThreeInLine` plus all {n_audited} `#print axioms` zero-trust audit checks.")
chunks.append("Imports ONLY Mathlib (zero local `NoThreeInLine.*` module imports).")
chunks.append("-/")
chunks.append("")

for idx, m in enumerate(order, 1):
    _, txt, _, _ = mods[m]
    body_lines = [ln for ln in txt.splitlines() if not re.match(r"^\s*import\s+\S+", ln)]
    # Strip leading blank lines after import removal
    while body_lines and not body_lines[0].strip():
        body_lines.pop(0)
    sec_name = f"Mod_{idx:02d}_" + m.replace(".", "_")
    chunks.append(f"-- ============================================================================")
    chunks.append(f"-- [{idx:02d}/{len(order)}] {m}")
    chunks.append(f"-- ============================================================================")
    chunks.append(f"section {sec_name}")
    chunks.append("")
    chunks.extend(body_lines)
    chunks.append("")
    chunks.append(f"end {sec_name}")
    chunks.append("")

# Append all #print axioms checks from AxiomAudit.lean (without `import NoThreeInLine`)
audit_body = [ln for ln in audit_txt.splitlines() if not re.match(r"^\s*import\s+\S+", ln)]
while audit_body and not audit_body[0].strip():
    audit_body.pop(0)
chunks.append("-- ============================================================================")
chunks.append(f"-- [AUDIT] Zero-Trust `#print axioms` Verification ({n_audited} Audited Theorems)")
chunks.append("-- ============================================================================")
chunks.extend(audit_body)
chunks.append("")

out_txt = "\n".join(chunks)
out_path = ROOT / "NoThreeInLineComplete.lean"
out_path.write_text(out_txt, encoding="utf-8", newline="\n")

# Static scan on the single merged file
clean = re.sub(r"/-.*?-/", "", out_txt, flags=re.S)
clean = re.sub(r"--.*", "", clean)
bad = [pat for pat in [r"\bsorry\b", r"\badmit\b", r"^\s*axiom\b"] if re.search(pat, clean, flags=re.M)]
sha = hashlib.sha256(out_txt.encode("utf-8")).hexdigest()[:16]
print(f"WROTE {out_path} lines={len(out_txt.splitlines())} bytes={len(out_txt.encode('utf-8'))} mods={len(order)} math_imports={len(math_imports)} BAD={len(bad)} sha={sha}")
assert not bad, f"Static scan failed: {bad}"
