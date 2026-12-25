import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `20` (`[640, 672)`) for `DiagPos` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkDiagPos_chunk_20 :
    allBinNat 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 640 = true := rfl

end NoThreeInLine.Continuum
