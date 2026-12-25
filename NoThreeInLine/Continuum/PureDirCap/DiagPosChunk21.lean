import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `21` (`[672, 704)`) for `DiagPos` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkDiagPos_chunk_21 :
    allBinNat 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 672 = true := rfl

end NoThreeInLine.Continuum
