import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `18` (`[576, 608)`) for `HalfVPos` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVPos_chunk_18 :
    allBinNat 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 576 = true := rfl

end NoThreeInLine.Continuum
