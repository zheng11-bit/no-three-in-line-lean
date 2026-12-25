import NoThreeInLine.Continuum.TightestLeaf.Grid370
import Mathlib.Tactic.FinCases

namespace NoThreeInLine.Continuum

/-- The certificate stage table is one-based. Phase 2 stage 370 therefore
includes the cells assigned to batches 1 through 371. -/
def stage370CellWeight (u v : ℕ) : ℕ :=
  if u < 150 then 19960
  else
    let batch := gridTreeGet certStageGrid u v
    if 0 < batch ∧ batch ≤ 371 then gridTreeGet certValGrid u v else 0

private def stage370RowCheck (u : ℕ) : Bool :=
  (g370Tree.get512 u).allIdx400 (fun v w => decide (w = stage370CellWeight u v))

private def stage370BlockCheck (b : ℕ) : Bool :=
  (List.range 10).all (fun i => stage370RowCheck (150 + 10 * b + i))

set_option maxHeartbeats 6000000 in
private theorem stage370Block0_checked : stage370BlockCheck 0 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block1_checked : stage370BlockCheck 1 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block2_checked : stage370BlockCheck 2 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block3_checked : stage370BlockCheck 3 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block4_checked : stage370BlockCheck 4 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block5_checked : stage370BlockCheck 5 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block6_checked : stage370BlockCheck 6 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block7_checked : stage370BlockCheck 7 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block8_checked : stage370BlockCheck 8 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block9_checked : stage370BlockCheck 9 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block10_checked : stage370BlockCheck 10 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block11_checked : stage370BlockCheck 11 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block12_checked : stage370BlockCheck 12 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block13_checked : stage370BlockCheck 13 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block14_checked : stage370BlockCheck 14 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block15_checked : stage370BlockCheck 15 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block16_checked : stage370BlockCheck 16 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block17_checked : stage370BlockCheck 17 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block18_checked : stage370BlockCheck 18 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block19_checked : stage370BlockCheck 19 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block20_checked : stage370BlockCheck 20 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block21_checked : stage370BlockCheck 21 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block22_checked : stage370BlockCheck 22 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block23_checked : stage370BlockCheck 23 = true := rfl

set_option maxHeartbeats 6000000 in
private theorem stage370Block24_checked : stage370BlockCheck 24 = true := rfl

private theorem stage370Block_checked (b : Fin 25) : stage370BlockCheck b.1 = true := by
  fin_cases b
  · exact stage370Block0_checked
  · exact stage370Block1_checked
  · exact stage370Block2_checked
  · exact stage370Block3_checked
  · exact stage370Block4_checked
  · exact stage370Block5_checked
  · exact stage370Block6_checked
  · exact stage370Block7_checked
  · exact stage370Block8_checked
  · exact stage370Block9_checked
  · exact stage370Block10_checked
  · exact stage370Block11_checked
  · exact stage370Block12_checked
  · exact stage370Block13_checked
  · exact stage370Block14_checked
  · exact stage370Block15_checked
  · exact stage370Block16_checked
  · exact stage370Block17_checked
  · exact stage370Block18_checked
  · exact stage370Block19_checked
  · exact stage370Block20_checked
  · exact stage370Block21_checked
  · exact stage370Block22_checked
  · exact stage370Block23_checked
  · exact stage370Block24_checked

theorem g370Tree_get_eq_stage370CellWeight (u v : ℕ) (hu : u < 400) (hv : v < 400) :
    gridTreeGet g370Tree u v = stage370CellWeight u v := by
  by_cases hPhase1 : u < 150
  · simpa only [stage370CellWeight, if_pos hPhase1] using g370Tree_phase1_pure u hPhase1 v hv
  let b : Fin 25 := ⟨(u - 150) / 10, by omega⟩
  let d := (u - 150) % 10
  have hd : d < 10 := Nat.mod_lt _ (by decide)
  have hIndex : 150 + 10 * b.1 + d = u := by
    dsimp only [b, d]
    omega
  have hChecked := List.all_eq_true.mp (stage370Block_checked b) d (List.mem_range.mpr hd)
  rw [hIndex] at hChecked
  have hCell := Vec8.allIdx400_sound _ (g370Tree_row_depth2 u hu) hChecked v hv
  exact of_decide_eq_true hCell

end NoThreeInLine.Continuum
