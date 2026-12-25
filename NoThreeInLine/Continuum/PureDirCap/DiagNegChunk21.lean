import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `21` (`[672, 704)`) for `DiagNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkDiagNeg_chunk_21 :
    allBinNat 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 672 = true := rfl

end NoThreeInLine.Continuum
