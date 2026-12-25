import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `4` (`[128, 160)`) for `HalfVNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVNeg_chunk_4 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 128 = true := rfl

end NoThreeInLine.Continuum
