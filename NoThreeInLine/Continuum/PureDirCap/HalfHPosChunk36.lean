import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `36` (`[1152, 1184)`) for `HalfHPos` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfHPos_chunk_36 :
    allBinNat 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 1152 = true := rfl

end NoThreeInLine.Continuum
