import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `10` (`[320, 352)`) for `HalfHNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfHNeg_chunk_10 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGrid kp ≤ 7797896)) 5 320 = true := rfl

end NoThreeInLine.Continuum
