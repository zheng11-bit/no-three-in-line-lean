import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `18` (`[576, 608)`) for `DiagPos` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkDiagPos_chunk_18 :
    allBinNat 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 576 = true := rfl

end NoThreeInLine.Continuum
