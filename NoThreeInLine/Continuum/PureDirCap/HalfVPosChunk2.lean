import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `2` (`[64, 96)`) for `HalfVPos` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVPos_chunk_2 :
    allBinNat 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 64 = true := rfl

end NoThreeInLine.Continuum
