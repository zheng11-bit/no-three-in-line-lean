import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `25` (`[800, 801)`) for `DiagPos` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkDiagPos_chunk_25 :
    allBinNat 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 800 = true := rfl

end NoThreeInLine.Continuum
