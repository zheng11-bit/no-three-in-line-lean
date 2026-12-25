import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `25` (`[800, 832)`) for `HalfVPos` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVPos_chunk_25 :
    allBinNat 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 800 = true := rfl

end NoThreeInLine.Continuum
