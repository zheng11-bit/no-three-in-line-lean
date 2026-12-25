"""Generate 13 parallel 32-row pure-kernel SupportChunk modules for CertM400StageBijection."""
import os

ROOT = os.path.join("NoThreeInLine", "Continuum", "StageBijection")
os.makedirs(ROOT, exist_ok=True)


def write_file(path, content):
    if os.path.exists(path) and open(path, encoding="utf-8").read() == content:
        return
    with open(path, "w", encoding="utf-8") as f:
        f.write(content)


def main():
    write_file(os.path.join(ROOT, "SupportCore.lean"), """import NoThreeInLine.Continuum.PureDirCapCore

/-! Row-level Phase-1/Phase-2 support validator for 13-way parallel `CertM400StageBijection` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

def checkSupportRow (u : ℕ) : Bool :=
  let vRow := certValGrid.get512 u
  let sRow := certStageGrid.get512 u
  if u < 150 then
    vRow.allIdx400 (fun v val => decide (val = 19960 ∧ sRow.get512 v = 0))
  else
    vRow.allIdx400 (fun v val =>
      let st := sRow.get512 v
      decide (st ≤ 594 ∧ (st = 0 → val = 0)))

end NoThreeInLine.Continuum
""")

    chunks = []
    for idx in range(13):
        lo = idx * 32
        mod = f"SupportChunk{idx}"
        chunks.append((idx, lo, mod))
        write_file(os.path.join(ROOT, f"{mod}.lean"), f"""import NoThreeInLine.Continuum.StageBijection.SupportCore

/-! Pure-kernel Phase-1/Phase-2 support chunk `{idx}` (rows `[{lo}, {min(lo + 32, 400)})`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkSupport_chunk_{idx} :
    allBinNat 400 checkSupportRow 5 {lo} = true := rfl

end NoThreeInLine.Continuum
""")

    # Patch CertM400StageBijection.lean to use SupportChunk0..12
    bi_path = os.path.join("NoThreeInLine", "Continuum", "CertM400StageBijection.lean")
    txt = open(bi_path, encoding="utf-8").read()
    sup_imports = "\n".join(f"import NoThreeInLine.Continuum.StageBijection.{m}" for _, _, m in chunks)
    if "SupportChunk0" not in txt:
        txt = txt.replace(
            "import NoThreeInLine.Continuum.StageBijection.Chunk9",
            "import NoThreeInLine.Continuum.StageBijection.Chunk9\n" + sup_imports,
        )
    dispatch_lines = []
    for i, (idx, lo, _) in enumerate(chunks):
        hi = min(lo + 32, 400)
        if i == len(chunks) - 1:
            dispatch_lines.append(f"  exact allBinNat_sound 400 checkSupportRow 5 {lo} checkSupport_chunk_{idx} u (by omega) (by omega) (by omega)")
        else:
            dispatch_lines.append(f"  if h{idx} : u < {hi} then")
            dispatch_lines.append(f"    exact allBinNat_sound 400 checkSupportRow 5 {lo} checkSupport_chunk_{idx} u (by omega) (by omega) (by omega)")
            dispatch_lines.append("  else")
    dispatch_body = "\n".join(dispatch_lines)

    old_block = """set_option maxHeartbeats 4000000 in
private theorem checkPhase1AndPhase2Support :
    certValGrid.allIdx400 (fun u vRow =>
      let sRow := certStageGrid.get512 u
      if u < 150 then
        vRow.allIdx400 (fun v val => decide (val = 19960 ∧ sRow.get512 v = 0))
      else
        vRow.allIdx400 (fun v val =>
          let st := sRow.get512 v
          decide (st ≤ 594 ∧ (st = 0 → val = 0)))) = true := rfl

theorem certGrid_phase1_exact :
    ∀ u < 150, ∀ v < 400, gridTreeGet certValGrid u v = 19960 ∧ gridTreeGet certStageGrid u v = 0 := by
  intro u hu v hv
  have hRow := Vec8.allIdx400_sound _ certValGrid_hasDepth2 checkPhase1AndPhase2Support u (by omega)
  dsimp only at hRow
  rw [if_pos hu] at hRow
  have hCell := Vec8.allIdx400_sound _ (certValGrid_row_depth2' u (by omega)) hRow v hv
  exact decide_eq_true_eq.mp hCell

theorem certGrid_phase2_support :
    ∀ u, 150 ≤ u → u < 400 → ∀ v < 400,
      gridTreeGet certStageGrid u v ≤ 594 ∧
      (gridTreeGet certStageGrid u v = 0 → gridTreeGet certValGrid u v = 0) := by
  intro u hu1 hu2 v hv
  have hRow := Vec8.allIdx400_sound _ certValGrid_hasDepth2 checkPhase1AndPhase2Support u hu2
  dsimp only at hRow
  have hNot : ¬ (u < 150) := by omega
  rw [if_neg hNot] at hRow
  have hCell := Vec8.allIdx400_sound _ (certValGrid_row_depth2' u hu2) hRow v hv
  exact decide_eq_true_eq.mp hCell"""

    new_block = f"""private theorem checkSupportRow_true (u : ℕ) (hu : u < 400) : checkSupportRow u = true := by
{dispatch_body}

theorem certGrid_phase1_exact :
    ∀ u < 150, ∀ v < 400, gridTreeGet certValGrid u v = 19960 ∧ gridTreeGet certStageGrid u v = 0 := by
  intro u hu v hv
  have hRow := checkSupportRow_true u (by omega)
  unfold checkSupportRow at hRow
  dsimp only at hRow
  rw [if_pos hu] at hRow
  have hCell := Vec8.allIdx400_sound _ (certValGrid_row_depth2' u (by omega)) hRow v hv
  exact decide_eq_true_eq.mp hCell

theorem certGrid_phase2_support :
    ∀ u, 150 ≤ u → u < 400 → ∀ v < 400,
      gridTreeGet certStageGrid u v ≤ 594 ∧
      (gridTreeGet certStageGrid u v = 0 → gridTreeGet certValGrid u v = 0) := by
  intro u hu1 hu2 v hv
  have hRow := checkSupportRow_true u hu2
  unfold checkSupportRow at hRow
  dsimp only at hRow
  have hNot : ¬ (u < 150) := by omega
  rw [if_neg hNot] at hRow
  have hCell := Vec8.allIdx400_sound _ (certValGrid_row_depth2' u hu2) hRow v hv
  exact decide_eq_true_eq.mp hCell"""

    if old_block in txt:
        txt = txt.replace(old_block, new_block)
        open(bi_path, "w", encoding="utf-8").write(txt)
        print("Patched CertM400StageBijection.lean OK!")
    else:
        print("CertM400StageBijection.lean already patched or mismatch!")
    print("Generated 13 SupportChunk modules OK!")


if __name__ == "__main__":
    main()
