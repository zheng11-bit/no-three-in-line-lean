import NoThreeInLine.Continuum.CertM400StageBijection

/-!
# Pure-Kernel Phase-2 Positive-Value Witness (`CertM400ValPos`)

**100% PURE KERNEL (ZERO `native_decide`, ZERO `Lean.ofReduceBool`, ZERO `sorry`)!**
Proves that every Phase-2 cell `(u, v)` assigned to a positive stage (`0 < gridTreeGet certStageGrid u v`)
has strictly positive integer density (`0 < gridTreeGet certValGrid u v`, matching `min_val = 1`
in `data/cert_M400_g2.5.txt`).
-/

namespace NoThreeInLine.Continuum

def checkValPosRow (u : ℕ) : Bool :=
  let vRow := certValGrid.get512 u
  let sRow := certStageGrid.get512 u
  vRow.allIdx400 (fun v val => decide (0 < sRow.get512 v → 0 < val))

set_option maxHeartbeats 2500000 in
private theorem checkValPos_c0 : allBinNat 400 checkValPosRow 5 128 = true := rfl
set_option maxHeartbeats 2500000 in
private theorem checkValPos_c1 : allBinNat 400 checkValPosRow 5 160 = true := rfl
set_option maxHeartbeats 2500000 in
private theorem checkValPos_c2 : allBinNat 400 checkValPosRow 5 192 = true := rfl
set_option maxHeartbeats 2500000 in
private theorem checkValPos_c3 : allBinNat 400 checkValPosRow 5 224 = true := rfl
set_option maxHeartbeats 2500000 in
private theorem checkValPos_c4 : allBinNat 400 checkValPosRow 5 256 = true := rfl
set_option maxHeartbeats 2500000 in
private theorem checkValPos_c5 : allBinNat 400 checkValPosRow 5 288 = true := rfl
set_option maxHeartbeats 2500000 in
private theorem checkValPos_c6 : allBinNat 400 checkValPosRow 5 320 = true := rfl
set_option maxHeartbeats 2500000 in
private theorem checkValPos_c7 : allBinNat 400 checkValPosRow 5 352 = true := rfl
set_option maxHeartbeats 2500000 in
private theorem checkValPos_c8 : allBinNat 400 checkValPosRow 5 384 = true := rfl

private theorem certValGrid_row_depth2_valpos (u : ℕ) (hu : u < 400) :
    (certValGrid.get512 u).HasDepth 2 :=
  Vec8.hasDepth_of_checkDepth 2 _
    (Vec8.allIdx400_sound (fun _ r => r.checkDepth 2) certValGrid_hasDepth2 rfl u hu)

/-- Every cell `(u, v)` (`u, v < 400`) with `0 < gridTreeGet certStageGrid u v` satisfies
    `0 < gridTreeGet certValGrid u v` (100% pure kernel, ZERO `native_decide`)! -/
theorem certValGrid_pos_of_stage_pos (u v : ℕ) (hu : u < 400) (hv : v < 400)
    (hSt : 0 < gridTreeGet certStageGrid u v) :
    0 < gridTreeGet certValGrid u v := by
  by_cases hu150 : u < 150
  · exfalso
    have h0 := (certGrid_phase1_exact u hu150 v hv).2
    omega
  · have hRow : checkValPosRow u = true := by
      if h0 : u < 160 then
        exact allBinNat_sound 400 checkValPosRow 5 128 checkValPos_c0 u (by omega) (by omega) hu
      else if h1 : u < 192 then
        exact allBinNat_sound 400 checkValPosRow 5 160 checkValPos_c1 u (by omega) (by omega) hu
      else if h2 : u < 224 then
        exact allBinNat_sound 400 checkValPosRow 5 192 checkValPos_c2 u (by omega) (by omega) hu
      else if h3 : u < 256 then
        exact allBinNat_sound 400 checkValPosRow 5 224 checkValPos_c3 u (by omega) (by omega) hu
      else if h4 : u < 288 then
        exact allBinNat_sound 400 checkValPosRow 5 256 checkValPos_c4 u (by omega) (by omega) hu
      else if h5 : u < 320 then
        exact allBinNat_sound 400 checkValPosRow 5 288 checkValPos_c5 u (by omega) (by omega) hu
      else if h6 : u < 352 then
        exact allBinNat_sound 400 checkValPosRow 5 320 checkValPos_c6 u (by omega) (by omega) hu
      else if h7 : u < 384 then
        exact allBinNat_sound 400 checkValPosRow 5 352 checkValPos_c7 u (by omega) (by omega) hu
      else
        exact allBinNat_sound 400 checkValPosRow 5 384 checkValPos_c8 u (by omega) (by omega) hu
    have hCell := Vec8.allIdx400_sound _ (certValGrid_row_depth2_valpos u hu) hRow v hv
    exact (decide_eq_true_eq.mp hCell) hSt

end NoThreeInLine.Continuum
