import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `24` (`[768, 800)`) for `HalfVNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVNeg_chunk_24 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 768 = true := rfl

end NoThreeInLine.Continuum
