import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `27` (`[864, 896)`) for `HalfVNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVNeg_chunk_27 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 864 = true := rfl

end NoThreeInLine.Continuum
