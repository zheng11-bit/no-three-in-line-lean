import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `0` (`[0, 32)`) for `HalfVPos` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVPos_chunk_0 :
    allBinNat 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 0 = true := rfl

end NoThreeInLine.Continuum
