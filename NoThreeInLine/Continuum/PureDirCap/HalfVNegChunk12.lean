import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `12` (`[384, 416)`) for `HalfVNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVNeg_chunk_12 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 384 = true := rfl

end NoThreeInLine.Continuum
