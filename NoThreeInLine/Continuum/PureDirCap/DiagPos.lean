import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk0
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk1
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk2
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk3
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk4
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk5
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk6
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk7
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk8
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk9
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk10
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk11
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk12
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk13
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk14
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk15
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk16
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk17
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk18
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk19
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk20
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk21
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk22
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk23
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk24
import NoThreeInLine.Continuum.PureDirCap.DiagPosChunk25

/-! Pure-kernel proof of slope `+1` diagonal capacity `≤ 5548019` on `certValArray` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert

private theorem checkDiagPos_kp_true (kp : ℕ) (hkp : kp < 801) :
    decide (fastDiagPos400 certValGrid kp ≤ 5548019) = true := by
  if h0 : kp < 32 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 0 checkDiagPos_chunk_0 kp (by omega) (by omega) (by omega)
  else
  if h1 : kp < 64 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 32 checkDiagPos_chunk_1 kp (by omega) (by omega) (by omega)
  else
  if h2 : kp < 96 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 64 checkDiagPos_chunk_2 kp (by omega) (by omega) (by omega)
  else
  if h3 : kp < 128 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 96 checkDiagPos_chunk_3 kp (by omega) (by omega) (by omega)
  else
  if h4 : kp < 160 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 128 checkDiagPos_chunk_4 kp (by omega) (by omega) (by omega)
  else
  if h5 : kp < 192 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 160 checkDiagPos_chunk_5 kp (by omega) (by omega) (by omega)
  else
  if h6 : kp < 224 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 192 checkDiagPos_chunk_6 kp (by omega) (by omega) (by omega)
  else
  if h7 : kp < 256 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 224 checkDiagPos_chunk_7 kp (by omega) (by omega) (by omega)
  else
  if h8 : kp < 288 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 256 checkDiagPos_chunk_8 kp (by omega) (by omega) (by omega)
  else
  if h9 : kp < 320 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 288 checkDiagPos_chunk_9 kp (by omega) (by omega) (by omega)
  else
  if h10 : kp < 352 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 320 checkDiagPos_chunk_10 kp (by omega) (by omega) (by omega)
  else
  if h11 : kp < 384 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 352 checkDiagPos_chunk_11 kp (by omega) (by omega) (by omega)
  else
  if h12 : kp < 416 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 384 checkDiagPos_chunk_12 kp (by omega) (by omega) (by omega)
  else
  if h13 : kp < 448 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 416 checkDiagPos_chunk_13 kp (by omega) (by omega) (by omega)
  else
  if h14 : kp < 480 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 448 checkDiagPos_chunk_14 kp (by omega) (by omega) (by omega)
  else
  if h15 : kp < 512 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 480 checkDiagPos_chunk_15 kp (by omega) (by omega) (by omega)
  else
  if h16 : kp < 544 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 512 checkDiagPos_chunk_16 kp (by omega) (by omega) (by omega)
  else
  if h17 : kp < 576 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 544 checkDiagPos_chunk_17 kp (by omega) (by omega) (by omega)
  else
  if h18 : kp < 608 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 576 checkDiagPos_chunk_18 kp (by omega) (by omega) (by omega)
  else
  if h19 : kp < 640 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 608 checkDiagPos_chunk_19 kp (by omega) (by omega) (by omega)
  else
  if h20 : kp < 672 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 640 checkDiagPos_chunk_20 kp (by omega) (by omega) (by omega)
  else
  if h21 : kp < 704 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 672 checkDiagPos_chunk_21 kp (by omega) (by omega) (by omega)
  else
  if h22 : kp < 736 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 704 checkDiagPos_chunk_22 kp (by omega) (by omega) (by omega)
  else
  if h23 : kp < 768 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 736 checkDiagPos_chunk_23 kp (by omega) (by omega) (by omega)
  else
  if h24 : kp < 800 then
    exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 768 checkDiagPos_chunk_24 kp (by omega) (by omega) (by omega)
  else
  exact allBinNat_sound 801 (fun kp => decide (fastDiagPos400 certValGrid kp ≤ 5548019)) 5 800 checkDiagPos_chunk_25 kp (by omega) (by omega) (by omega)

theorem certValArray_diagPos_pure : ∀ k : ℤ, gridDiagPosSum 400 certValArray k ≤ 5548019 := by
  intro k
  by_cases hIn : -400 ≤ k ∧ k ≤ 400
  · unfold certValArray
    rw [← fastDiagPos400_eq certValGrid_hasDepth2 hIn.1 hIn.2]
    exact decide_eq_true_eq.mp (checkDiagPos_kp_true (k + 400).toNat (by omega))
  · have hZero : gridDiagPosSum 400 certValArray k = 0 := by
      unfold gridDiagPosSum gridCellZ
      apply Finset.sum_eq_zero; intro u hu
      have huLt : u < 400 := Finset.mem_range.mp hu
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hZero]; omega

end NoThreeInLine.Continuum
