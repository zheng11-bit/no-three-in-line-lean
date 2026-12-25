import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `14` (`[448, 480)`) for `HalfVPos` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVPos_chunk_14 :
    allBinNat 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 448 = true := rfl

end NoThreeInLine.Continuum
