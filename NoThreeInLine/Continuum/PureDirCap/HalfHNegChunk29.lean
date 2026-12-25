import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `29` (`[928, 960)`) for `HalfHNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfHNeg_chunk_29 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGrid kp ≤ 7797896)) 5 928 = true := rfl

end NoThreeInLine.Continuum
