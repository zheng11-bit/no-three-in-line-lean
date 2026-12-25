import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `33` (`[1056, 1088)`) for `HalfHNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfHNeg_chunk_33 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGrid kp ≤ 7797896)) 5 1056 = true := rfl

end NoThreeInLine.Continuum
