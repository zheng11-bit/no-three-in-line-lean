import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `30` (`[960, 992)`) for `HalfVNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkHalfVNeg_chunk_30 :
    allBinNat 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 960 = true := rfl

end NoThreeInLine.Continuum
