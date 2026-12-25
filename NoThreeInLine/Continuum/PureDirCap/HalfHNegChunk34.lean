import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `34` (`[1088, 1120)`) for `HalfHNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfHNeg_chunk_34 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGrid kp ≤ 7797896)) 5 1088 = true := rfl

end NoThreeInLine.Continuum
