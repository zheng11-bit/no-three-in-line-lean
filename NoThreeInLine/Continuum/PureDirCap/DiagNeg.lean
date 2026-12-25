import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk0
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk1
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk2
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk3
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk4
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk5
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk6
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk7
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk8
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk9
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk10
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk11
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk12
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk13
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk14
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk15
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk16
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk17
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk18
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk19
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk20
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk21
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk22
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk23
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk24
import NoThreeInLine.Continuum.PureDirCap.DiagNegChunk25

/-! Pure-kernel proof of slope `-1` anti-diagonal capacity `≤ 5548019` on `certValArray` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert

private theorem checkDiagNeg_kn_true (kn : ℕ) (hkn : kn < 801) :
    decide (fastDiagNeg400 certValGrid kn ≤ 5548019) = true := by
  if h0 : kn < 32 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 0 checkDiagNeg_chunk_0 kn (by omega) (by omega) (by omega)
  else
  if h1 : kn < 64 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 32 checkDiagNeg_chunk_1 kn (by omega) (by omega) (by omega)
  else
  if h2 : kn < 96 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 64 checkDiagNeg_chunk_2 kn (by omega) (by omega) (by omega)
  else
  if h3 : kn < 128 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 96 checkDiagNeg_chunk_3 kn (by omega) (by omega) (by omega)
  else
  if h4 : kn < 160 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 128 checkDiagNeg_chunk_4 kn (by omega) (by omega) (by omega)
  else
  if h5 : kn < 192 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 160 checkDiagNeg_chunk_5 kn (by omega) (by omega) (by omega)
  else
  if h6 : kn < 224 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 192 checkDiagNeg_chunk_6 kn (by omega) (by omega) (by omega)
  else
  if h7 : kn < 256 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 224 checkDiagNeg_chunk_7 kn (by omega) (by omega) (by omega)
  else
  if h8 : kn < 288 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 256 checkDiagNeg_chunk_8 kn (by omega) (by omega) (by omega)
  else
  if h9 : kn < 320 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 288 checkDiagNeg_chunk_9 kn (by omega) (by omega) (by omega)
  else
  if h10 : kn < 352 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 320 checkDiagNeg_chunk_10 kn (by omega) (by omega) (by omega)
  else
  if h11 : kn < 384 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 352 checkDiagNeg_chunk_11 kn (by omega) (by omega) (by omega)
  else
  if h12 : kn < 416 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 384 checkDiagNeg_chunk_12 kn (by omega) (by omega) (by omega)
  else
  if h13 : kn < 448 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 416 checkDiagNeg_chunk_13 kn (by omega) (by omega) (by omega)
  else
  if h14 : kn < 480 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 448 checkDiagNeg_chunk_14 kn (by omega) (by omega) (by omega)
  else
  if h15 : kn < 512 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 480 checkDiagNeg_chunk_15 kn (by omega) (by omega) (by omega)
  else
  if h16 : kn < 544 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 512 checkDiagNeg_chunk_16 kn (by omega) (by omega) (by omega)
  else
  if h17 : kn < 576 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 544 checkDiagNeg_chunk_17 kn (by omega) (by omega) (by omega)
  else
  if h18 : kn < 608 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 576 checkDiagNeg_chunk_18 kn (by omega) (by omega) (by omega)
  else
  if h19 : kn < 640 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 608 checkDiagNeg_chunk_19 kn (by omega) (by omega) (by omega)
  else
  if h20 : kn < 672 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 640 checkDiagNeg_chunk_20 kn (by omega) (by omega) (by omega)
  else
  if h21 : kn < 704 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 672 checkDiagNeg_chunk_21 kn (by omega) (by omega) (by omega)
  else
  if h22 : kn < 736 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 704 checkDiagNeg_chunk_22 kn (by omega) (by omega) (by omega)
  else
  if h23 : kn < 768 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 736 checkDiagNeg_chunk_23 kn (by omega) (by omega) (by omega)
  else
  if h24 : kn < 800 then
    exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 768 checkDiagNeg_chunk_24 kn (by omega) (by omega) (by omega)
  else
  exact allBinNat_sound 801 (fun kn => decide (fastDiagNeg400 certValGrid kn ≤ 5548019)) 5 800 checkDiagNeg_chunk_25 kn (by omega) (by omega) (by omega)

theorem certValArray_diagNeg_pure : ∀ k : ℤ, gridDiagNegSum 400 certValArray k ≤ 5548019 := by
  intro k
  by_cases hIn : 0 ≤ k ∧ k ≤ 800
  · unfold certValArray
    rw [← fastDiagNeg400_eq certValGrid_hasDepth2 hIn.1 hIn.2]
    exact decide_eq_true_eq.mp (checkDiagNeg_kn_true k.toNat (by omega))
  · have hZero : gridDiagNegSum 400 certValArray k = 0 := by
      unfold gridDiagNegSum gridCellZ
      apply Finset.sum_eq_zero; intro u hu
      have huLt : u < 400 := Finset.mem_range.mp hu
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hZero]; omega

end NoThreeInLine.Continuum
