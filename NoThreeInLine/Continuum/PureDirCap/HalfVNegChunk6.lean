import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `6` (`[192, 224)`) for `HalfVNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVNeg_chunk_6 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 192 = true := rfl

end NoThreeInLine.Continuum
