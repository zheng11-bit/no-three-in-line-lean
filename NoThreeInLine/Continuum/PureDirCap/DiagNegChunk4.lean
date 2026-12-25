import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `4` (`[128, 160)`) for `DiagNeg` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkDiagNeg_chunk_4 :
    allBinNat 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 128 = true := rfl

end NoThreeInLine.Continuum
