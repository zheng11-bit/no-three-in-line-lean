import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `25` (`[800, 801)`) for `DiagNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkDiagNeg_chunk_25 :
    allBinNat 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 800 = true := rfl

end NoThreeInLine.Continuum
