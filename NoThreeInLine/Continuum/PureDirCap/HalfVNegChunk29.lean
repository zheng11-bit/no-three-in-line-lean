import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `29` (`[928, 960)`) for `HalfVNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVNeg_chunk_29 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 928 = true := rfl

end NoThreeInLine.Continuum
