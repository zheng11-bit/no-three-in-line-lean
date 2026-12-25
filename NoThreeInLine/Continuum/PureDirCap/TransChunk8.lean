import NoThreeInLine.Continuum.PureDirCapCore

/-! Pure-kernel chunk `8` (`[256, 288)`) for `Trans` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkTrans_chunk_8 :
    allBinNat 400 (fun u => (certValGrid.get512 u).allIdx400 (fun v val => decide (gridTreeGet certValGridT v u = val))) 5 256 = true := rfl

end NoThreeInLine.Continuum
