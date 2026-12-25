import NoThreeInLine.Continuum.PureDirCap.TransChunk0
import NoThreeInLine.Continuum.PureDirCap.TransChunk1
import NoThreeInLine.Continuum.PureDirCap.TransChunk2
import NoThreeInLine.Continuum.PureDirCap.TransChunk3
import NoThreeInLine.Continuum.PureDirCap.TransChunk4
import NoThreeInLine.Continuum.PureDirCap.TransChunk5
import NoThreeInLine.Continuum.PureDirCap.TransChunk6
import NoThreeInLine.Continuum.PureDirCap.TransChunk7
import NoThreeInLine.Continuum.PureDirCap.TransChunk8
import NoThreeInLine.Continuum.PureDirCap.TransChunk9
import NoThreeInLine.Continuum.PureDirCap.TransChunk10
import NoThreeInLine.Continuum.PureDirCap.TransChunk11
import NoThreeInLine.Continuum.PureDirCap.TransChunk12

/-! Pure-kernel proof of `IsTranspose 400 certValArray certValArrayT` and column capacity `≤ 7984011` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert

private theorem certValGrid_row_depth2 (u : ℕ) (hu : u < 400) :
    (certValGrid.get512 u).HasDepth 2 :=
  Vec8.hasDepth_of_checkDepth 2 _
    (Vec8.allIdx400_sound (fun _ r => r.checkDepth 2) certValGrid_hasDepth2 rfl u hu)

private theorem checkTrans_row_true (u : ℕ) (hu : u < 400) :
    (certValGrid.get512 u).allIdx400 (fun v val => decide (gridTreeGet certValGridT v u = val)) = true := by
  if h0 : u < 32 then
    exact allBinNat_sound 400 (fun u => (certValGrid.get512 u).allIdx400 (fun v val => decide (gridTreeGet certValGridT v u = val))) 5 0 checkTrans_chunk_0 u (by omega) (by omega) (by omega)
  else
  if h1 : u < 64 then
    exact allBinNat_sound 400 (fun u => (certValGrid.get512 u).allIdx400 (fun v val => decide (gridTreeGet certValGridT v u = val))) 5 32 checkTrans_chunk_1 u (by omega) (by omega) (by omega)
  else
  if h2 : u < 96 then
    exact allBinNat_sound 400 (fun u => (certValGrid.get512 u).allIdx400 (fun v val => decide (gridTreeGet certValGridT v u = val))) 5 64 checkTrans_chunk_2 u (by omega) (by omega) (by omega)
  else
  if h3 : u < 128 then
    exact allBinNat_sound 400 (fun u => (certValGrid.get512 u).allIdx400 (fun v val => decide (gridTreeGet certValGridT v u = val))) 5 96 checkTrans_chunk_3 u (by omega) (by omega) (by omega)
  else
  if h4 : u < 160 then
    exact allBinNat_sound 400 (fun u => (certValGrid.get512 u).allIdx400 (fun v val => decide (gridTreeGet certValGridT v u = val))) 5 128 checkTrans_chunk_4 u (by omega) (by omega) (by omega)
  else
  if h5 : u < 192 then
    exact allBinNat_sound 400 (fun u => (certValGrid.get512 u).allIdx400 (fun v val => decide (gridTreeGet certValGridT v u = val))) 5 160 checkTrans_chunk_5 u (by omega) (by omega) (by omega)
  else
  if h6 : u < 224 then
    exact allBinNat_sound 400 (fun u => (certValGrid.get512 u).allIdx400 (fun v val => decide (gridTreeGet certValGridT v u = val))) 5 192 checkTrans_chunk_6 u (by omega) (by omega) (by omega)
  else
  if h7 : u < 256 then
    exact allBinNat_sound 400 (fun u => (certValGrid.get512 u).allIdx400 (fun v val => decide (gridTreeGet certValGridT v u = val))) 5 224 checkTrans_chunk_7 u (by omega) (by omega) (by omega)
  else
  if h8 : u < 288 then
    exact allBinNat_sound 400 (fun u => (certValGrid.get512 u).allIdx400 (fun v val => decide (gridTreeGet certValGridT v u = val))) 5 256 checkTrans_chunk_8 u (by omega) (by omega) (by omega)
  else
  if h9 : u < 320 then
    exact allBinNat_sound 400 (fun u => (certValGrid.get512 u).allIdx400 (fun v val => decide (gridTreeGet certValGridT v u = val))) 5 288 checkTrans_chunk_9 u (by omega) (by omega) (by omega)
  else
  if h10 : u < 352 then
    exact allBinNat_sound 400 (fun u => (certValGrid.get512 u).allIdx400 (fun v val => decide (gridTreeGet certValGridT v u = val))) 5 320 checkTrans_chunk_10 u (by omega) (by omega) (by omega)
  else
  if h11 : u < 384 then
    exact allBinNat_sound 400 (fun u => (certValGrid.get512 u).allIdx400 (fun v val => decide (gridTreeGet certValGridT v u = val))) 5 352 checkTrans_chunk_11 u (by omega) (by omega) (by omega)
  else
  exact allBinNat_sound 400 (fun u => (certValGrid.get512 u).allIdx400 (fun v val => decide (gridTreeGet certValGridT v u = val))) 5 384 checkTrans_chunk_12 u (by omega) (by omega) (by omega)

/-- Pure-kernel (ZERO `native_decide`, ZERO axioms!) proof of `IsTranspose 400 certValArray certValArrayT`. -/
theorem certValArray_isTranspose_pure : IsTranspose 400 certValArray certValArrayT := by
  unfold certValArray certValArrayT
  apply isTranspose_gridTreeToArray
  intro u hu v hv
  have hRow := checkTrans_row_true u hu
  have hCell := Vec8.allIdx400_sound _ (certValGrid_row_depth2 u hu) hRow v hv
  exact decide_eq_true_eq.mp hCell

/-- Pure-kernel column-sum capacity bound `≤ 7984011` on `certValArray` (ZERO `native_decide`). -/
theorem certValArray_cols_pure : ∀ v < 400, gridColSum 400 certValArray v ≤ 7984011 := by
  intro v hv
  have hEq : gridColSum 400 certValArray v = gridRowSum 400 certValArrayT v := by
    unfold gridColSum gridRowSum
    apply Finset.sum_congr rfl; intro u hu
    exact (certValArray_isTranspose_pure v hv u (Finset.mem_range.mp hu)).symm
  rw [hEq]
  exact certValArrayT_rows_pure v hv

end NoThreeInLine.Continuum
