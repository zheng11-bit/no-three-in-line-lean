import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `21` (`[672, 704)`) for `HalfVNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVNeg_chunk_21 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 672 = true := rfl

end NoThreeInLine.Continuum
