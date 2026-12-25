import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `11` (`[352, 384)`) for `HalfHNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfHNeg_chunk_11 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGrid kp ≤ 7797896)) 5 352 = true := rfl

end NoThreeInLine.Continuum
