import NoThreeInLine.Continuum.PureDirCapCore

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
