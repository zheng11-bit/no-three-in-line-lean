import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `32` (`[1024, 1056)`) for `HalfVNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVNeg_chunk_32 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 1024 = true := rfl

end NoThreeInLine.Continuum
