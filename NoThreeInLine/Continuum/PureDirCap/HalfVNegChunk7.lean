import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `7` (`[224, 256)`) for `HalfVNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVNeg_chunk_7 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 224 = true := rfl

end NoThreeInLine.Continuum
