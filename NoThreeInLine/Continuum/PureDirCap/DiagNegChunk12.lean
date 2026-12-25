import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `12` (`[384, 416)`) for `DiagNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkDiagNeg_chunk_12 :
    allBinNat 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 384 = true := rfl

end NoThreeInLine.Continuum
