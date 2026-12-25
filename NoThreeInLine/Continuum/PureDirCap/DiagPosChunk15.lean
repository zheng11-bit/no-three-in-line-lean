import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `15` (`[480, 512)`) for `DiagPos` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkDiagPos_chunk_15 :
    allBinNat 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 480 = true := rfl

end NoThreeInLine.Continuum
