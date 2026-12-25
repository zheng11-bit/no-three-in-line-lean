import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `5` (`[160, 192)`) for `Trans` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkTrans_chunk_5 :
    allBinNat 400 (fun u => (certValGrid.get512 u).allIdx400 (fun v val => decide (gridTreeGet certValGridT v u = val))) 5 160 = true := rfl

end NoThreeInLine.Continuum
