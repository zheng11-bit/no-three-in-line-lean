import NoThreeInLine.Continuum.TightestLeaf.TransChunk0
import NoThreeInLine.Continuum.TightestLeaf.TransChunk1
import NoThreeInLine.Continuum.TightestLeaf.TransChunk2
import NoThreeInLine.Continuum.TightestLeaf.TransChunk3
import NoThreeInLine.Continuum.TightestLeaf.TransChunk4
import NoThreeInLine.Continuum.TightestLeaf.TransChunk5
import NoThreeInLine.Continuum.TightestLeaf.TransChunk6
import NoThreeInLine.Continuum.TightestLeaf.TransChunk7
import NoThreeInLine.Continuum.TightestLeaf.TransChunk8
import NoThreeInLine.Continuum.TightestLeaf.TransChunk9
import NoThreeInLine.Continuum.TightestLeaf.TransChunk10
import NoThreeInLine.Continuum.TightestLeaf.TransChunk11
import NoThreeInLine.Continuum.TightestLeaf.TransChunk12

namespace NoThreeInLine.Continuum

open NoThreeInLineCert

private theorem checkG370Trans_row_true (u : ℕ) (hu : u < 400) :
    (g370Tree.get512 u).allIdx400 (fun v val => decide (gridTreeGet g370TreeT v u = val)) = true := by
  if h0 : u < 32 then
    exact allBinNat_sound 400 (fun u => (g370Tree.get512 u).allIdx400 (fun v val => decide (gridTreeGet g370TreeT v u = val))) 5 0 checkG370Trans_chunk_0 u (by omega) (by omega) (by omega)
  else
  if h1 : u < 64 then
    exact allBinNat_sound 400 (fun u => (g370Tree.get512 u).allIdx400 (fun v val => decide (gridTreeGet g370TreeT v u = val))) 5 32 checkG370Trans_chunk_1 u (by omega) (by omega) (by omega)
  else
  if h2 : u < 96 then
    exact allBinNat_sound 400 (fun u => (g370Tree.get512 u).allIdx400 (fun v val => decide (gridTreeGet g370TreeT v u = val))) 5 64 checkG370Trans_chunk_2 u (by omega) (by omega) (by omega)
  else
  if h3 : u < 128 then
    exact allBinNat_sound 400 (fun u => (g370Tree.get512 u).allIdx400 (fun v val => decide (gridTreeGet g370TreeT v u = val))) 5 96 checkG370Trans_chunk_3 u (by omega) (by omega) (by omega)
  else
  if h4 : u < 160 then
    exact allBinNat_sound 400 (fun u => (g370Tree.get512 u).allIdx400 (fun v val => decide (gridTreeGet g370TreeT v u = val))) 5 128 checkG370Trans_chunk_4 u (by omega) (by omega) (by omega)
  else
  if h5 : u < 192 then
    exact allBinNat_sound 400 (fun u => (g370Tree.get512 u).allIdx400 (fun v val => decide (gridTreeGet g370TreeT v u = val))) 5 160 checkG370Trans_chunk_5 u (by omega) (by omega) (by omega)
  else
  if h6 : u < 224 then
    exact allBinNat_sound 400 (fun u => (g370Tree.get512 u).allIdx400 (fun v val => decide (gridTreeGet g370TreeT v u = val))) 5 192 checkG370Trans_chunk_6 u (by omega) (by omega) (by omega)
  else
  if h7 : u < 256 then
    exact allBinNat_sound 400 (fun u => (g370Tree.get512 u).allIdx400 (fun v val => decide (gridTreeGet g370TreeT v u = val))) 5 224 checkG370Trans_chunk_7 u (by omega) (by omega) (by omega)
  else
  if h8 : u < 288 then
    exact allBinNat_sound 400 (fun u => (g370Tree.get512 u).allIdx400 (fun v val => decide (gridTreeGet g370TreeT v u = val))) 5 256 checkG370Trans_chunk_8 u (by omega) (by omega) (by omega)
  else
  if h9 : u < 320 then
    exact allBinNat_sound 400 (fun u => (g370Tree.get512 u).allIdx400 (fun v val => decide (gridTreeGet g370TreeT v u = val))) 5 288 checkG370Trans_chunk_9 u (by omega) (by omega) (by omega)
  else
  if h10 : u < 352 then
    exact allBinNat_sound 400 (fun u => (g370Tree.get512 u).allIdx400 (fun v val => decide (gridTreeGet g370TreeT v u = val))) 5 320 checkG370Trans_chunk_10 u (by omega) (by omega) (by omega)
  else
  if h11 : u < 384 then
    exact allBinNat_sound 400 (fun u => (g370Tree.get512 u).allIdx400 (fun v val => decide (gridTreeGet g370TreeT v u = val))) 5 352 checkG370Trans_chunk_11 u (by omega) (by omega) (by omega)
  else
  exact allBinNat_sound 400 (fun u => (g370Tree.get512 u).allIdx400 (fun v val => decide (gridTreeGet g370TreeT v u = val))) 5 384 checkG370Trans_chunk_12 u (by omega) (by omega) (by omega)

theorem g370Array_isTranspose_pure : IsTranspose 400 g370Array g370ArrayT := by
  unfold g370Array g370ArrayT
  apply isTranspose_gridTreeToArray
  intro u hu v hv
  have hRow := checkG370Trans_row_true u hu
  exact decide_eq_true_eq.mp (Vec8.allIdx400_sound _ (g370Tree_row_depth2 u hu) hRow v hv)

end NoThreeInLine.Continuum
