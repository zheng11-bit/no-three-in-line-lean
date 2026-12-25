import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `33` (`[1056, 1088)`) for `HalfVNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVNeg_chunk_33 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 1056 = true := rfl

end NoThreeInLine.Continuum
