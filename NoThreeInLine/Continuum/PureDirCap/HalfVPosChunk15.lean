import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `15` (`[480, 512)`) for `HalfVPos` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVPos_chunk_15 :
    allBinNat 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 480 = true := rfl

end NoThreeInLine.Continuum
