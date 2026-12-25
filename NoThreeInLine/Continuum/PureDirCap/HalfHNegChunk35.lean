import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `35` (`[1120, 1152)`) for `HalfHNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfHNeg_chunk_35 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGrid kp ≤ 7797896)) 5 1120 = true := rfl

end NoThreeInLine.Continuum
