import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `18` (`[576, 608)`) for `DiagNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkDiagNeg_chunk_18 :
    allBinNat 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 576 = true := rfl

end NoThreeInLine.Continuum
