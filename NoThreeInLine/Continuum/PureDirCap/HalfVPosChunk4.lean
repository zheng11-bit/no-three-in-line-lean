import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `4` (`[128, 160)`) for `HalfVPos` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVPos_chunk_4 :
    allBinNat 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 128 = true := rfl

end NoThreeInLine.Continuum
