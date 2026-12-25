import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `0` (`[0, 32)`) for `DiagNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkDiagNeg_chunk_0 :
    allBinNat 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 0 = true := rfl

end NoThreeInLine.Continuum
