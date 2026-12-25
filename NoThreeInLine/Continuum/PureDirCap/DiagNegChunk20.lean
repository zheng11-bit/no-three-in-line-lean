import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `20` (`[640, 672)`) for `DiagNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkDiagNeg_chunk_20 :
    allBinNat 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 640 = true := rfl

end NoThreeInLine.Continuum
