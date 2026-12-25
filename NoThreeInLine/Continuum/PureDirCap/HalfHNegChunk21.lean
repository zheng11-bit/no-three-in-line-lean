import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `21` (`[672, 704)`) for `HalfHNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfHNeg_chunk_21 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGrid kp ≤ 7797896)) 5 672 = true := rfl

end NoThreeInLine.Continuum
