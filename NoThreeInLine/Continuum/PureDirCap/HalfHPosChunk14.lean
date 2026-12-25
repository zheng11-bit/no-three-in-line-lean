import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `14` (`[448, 480)`) for `HalfHPos` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfHPos_chunk_14 :
    allBinNat 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 448 = true := rfl

end NoThreeInLine.Continuum
