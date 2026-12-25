import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `0` (`[0, 32)`) for `DiagPos` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkDiagPos_chunk_0 :
    allBinNat 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 0 = true := rfl

end NoThreeInLine.Continuum
