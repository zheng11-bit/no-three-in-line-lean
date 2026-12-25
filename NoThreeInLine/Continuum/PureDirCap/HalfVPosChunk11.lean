import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `11` (`[352, 384)`) for `HalfVPos` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVPos_chunk_11 :
    allBinNat 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 352 = true := rfl

end NoThreeInLine.Continuum
