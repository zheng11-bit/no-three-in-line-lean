import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `19` (`[608, 640)`) for `HalfVNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVNeg_chunk_19 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 608 = true := rfl

end NoThreeInLine.Continuum
