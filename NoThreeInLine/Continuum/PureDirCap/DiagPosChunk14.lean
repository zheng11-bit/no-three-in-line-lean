import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `14` (`[448, 480)`) for `DiagPos` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkDiagPos_chunk_14 :
    allBinNat 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 448 = true := rfl

end NoThreeInLine.Continuum
