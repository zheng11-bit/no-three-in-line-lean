import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `9` (`[288, 320)`) for `DiagPos` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkDiagPos_chunk_9 :
    allBinNat 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 288 = true := rfl

end NoThreeInLine.Continuum
