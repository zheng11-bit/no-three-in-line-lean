import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `5` (`[160, 192)`) for `DiagNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkDiagNeg_chunk_5 :
    allBinNat 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 160 = true := rfl

end NoThreeInLine.Continuum
