import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk0
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk1
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk2
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk3
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk4
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk5
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk6
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk7
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk8
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk9
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk10
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk11
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk12
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk13
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk14
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk15
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk16
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk17
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk18
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk19
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk20
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk21
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk22
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk23
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk24
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk25
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk26
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk27
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk28
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk29
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk30
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk31
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk32
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk33
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk34
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk35
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk36
import NoThreeInLine.Continuum.PureDirCap.HalfHPosChunk37

/-! Pure-kernel proof of slope `+1/2` capacity `≤ 7797896` on `certValArray` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert

private theorem checkHalfHPos_kp_true (kp : ℕ) (hkp : kp < 1205) :
    decide (fastHalfPos400 certValGrid kp ≤ 7797896) = true := by
  if h0 : kp < 32 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 0 checkHalfHPos_chunk_0 kp (by omega) (by omega) (by omega)
  else
  if h1 : kp < 64 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 32 checkHalfHPos_chunk_1 kp (by omega) (by omega) (by omega)
  else
  if h2 : kp < 96 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 64 checkHalfHPos_chunk_2 kp (by omega) (by omega) (by omega)
  else
  if h3 : kp < 128 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 96 checkHalfHPos_chunk_3 kp (by omega) (by omega) (by omega)
  else
  if h4 : kp < 160 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 128 checkHalfHPos_chunk_4 kp (by omega) (by omega) (by omega)
  else
  if h5 : kp < 192 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 160 checkHalfHPos_chunk_5 kp (by omega) (by omega) (by omega)
  else
  if h6 : kp < 224 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 192 checkHalfHPos_chunk_6 kp (by omega) (by omega) (by omega)
  else
  if h7 : kp < 256 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 224 checkHalfHPos_chunk_7 kp (by omega) (by omega) (by omega)
  else
  if h8 : kp < 288 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 256 checkHalfHPos_chunk_8 kp (by omega) (by omega) (by omega)
  else
  if h9 : kp < 320 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 288 checkHalfHPos_chunk_9 kp (by omega) (by omega) (by omega)
  else
  if h10 : kp < 352 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 320 checkHalfHPos_chunk_10 kp (by omega) (by omega) (by omega)
  else
  if h11 : kp < 384 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 352 checkHalfHPos_chunk_11 kp (by omega) (by omega) (by omega)
  else
  if h12 : kp < 416 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 384 checkHalfHPos_chunk_12 kp (by omega) (by omega) (by omega)
  else
  if h13 : kp < 448 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 416 checkHalfHPos_chunk_13 kp (by omega) (by omega) (by omega)
  else
  if h14 : kp < 480 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 448 checkHalfHPos_chunk_14 kp (by omega) (by omega) (by omega)
  else
  if h15 : kp < 512 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 480 checkHalfHPos_chunk_15 kp (by omega) (by omega) (by omega)
  else
  if h16 : kp < 544 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 512 checkHalfHPos_chunk_16 kp (by omega) (by omega) (by omega)
  else
  if h17 : kp < 576 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 544 checkHalfHPos_chunk_17 kp (by omega) (by omega) (by omega)
  else
  if h18 : kp < 608 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 576 checkHalfHPos_chunk_18 kp (by omega) (by omega) (by omega)
  else
  if h19 : kp < 640 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 608 checkHalfHPos_chunk_19 kp (by omega) (by omega) (by omega)
  else
  if h20 : kp < 672 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 640 checkHalfHPos_chunk_20 kp (by omega) (by omega) (by omega)
  else
  if h21 : kp < 704 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 672 checkHalfHPos_chunk_21 kp (by omega) (by omega) (by omega)
  else
  if h22 : kp < 736 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 704 checkHalfHPos_chunk_22 kp (by omega) (by omega) (by omega)
  else
  if h23 : kp < 768 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 736 checkHalfHPos_chunk_23 kp (by omega) (by omega) (by omega)
  else
  if h24 : kp < 800 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 768 checkHalfHPos_chunk_24 kp (by omega) (by omega) (by omega)
  else
  if h25 : kp < 832 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 800 checkHalfHPos_chunk_25 kp (by omega) (by omega) (by omega)
  else
  if h26 : kp < 864 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 832 checkHalfHPos_chunk_26 kp (by omega) (by omega) (by omega)
  else
  if h27 : kp < 896 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 864 checkHalfHPos_chunk_27 kp (by omega) (by omega) (by omega)
  else
  if h28 : kp < 928 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 896 checkHalfHPos_chunk_28 kp (by omega) (by omega) (by omega)
  else
  if h29 : kp < 960 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 928 checkHalfHPos_chunk_29 kp (by omega) (by omega) (by omega)
  else
  if h30 : kp < 992 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 960 checkHalfHPos_chunk_30 kp (by omega) (by omega) (by omega)
  else
  if h31 : kp < 1024 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 992 checkHalfHPos_chunk_31 kp (by omega) (by omega) (by omega)
  else
  if h32 : kp < 1056 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 1024 checkHalfHPos_chunk_32 kp (by omega) (by omega) (by omega)
  else
  if h33 : kp < 1088 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 1056 checkHalfHPos_chunk_33 kp (by omega) (by omega) (by omega)
  else
  if h34 : kp < 1120 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 1088 checkHalfHPos_chunk_34 kp (by omega) (by omega) (by omega)
  else
  if h35 : kp < 1152 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 1120 checkHalfHPos_chunk_35 kp (by omega) (by omega) (by omega)
  else
  if h36 : kp < 1184 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 1152 checkHalfHPos_chunk_36 kp (by omega) (by omega) (by omega)
  else
  exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGrid kp ≤ 7797896)) 5 1184 checkHalfHPos_chunk_37 kp (by omega) (by omega) (by omega)

theorem certValArray_halfHPos_pure : ∀ k : ℤ, gridHalfPosSum 400 certValArray k ≤ 7797896 := by
  intro k
  by_cases hIn : -402 ≤ k ∧ k ≤ 802
  · unfold certValArray
    rw [← fastHalfPos400_eq certValGrid_hasDepth2 hIn.1 hIn.2]
    exact decide_eq_true_eq.mp (checkHalfHPos_kp_true (k + 402).toNat (by omega))
  · have hZero : gridHalfPosSum 400 certValArray k = 0 := by
      unfold gridHalfPosSum gridCellZ
      apply Finset.sum_eq_zero; intro u hu
      have huLt : u < 400 := Finset.mem_range.mp hu
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hZero]; omega

end NoThreeInLine.Continuum
