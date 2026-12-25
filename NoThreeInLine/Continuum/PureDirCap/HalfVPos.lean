import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk0
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk1
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk2
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk3
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk4
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk5
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk6
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk7
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk8
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk9
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk10
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk11
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk12
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk13
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk14
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk15
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk16
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk17
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk18
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk19
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk20
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk21
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk22
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk23
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk24
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk25
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk26
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk27
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk28
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk29
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk30
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk31
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk32
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk33
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk34
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk35
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk36
import NoThreeInLine.Continuum.PureDirCap.HalfVPosChunk37

/-! Pure-kernel proof of slope `+2` capacity `≤ 7797896` on `certValArrayT` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert

private theorem checkHalfVPos_kp_true (kp : ℕ) (hkp : kp < 1205) :
    decide (fastHalfPos400 certValGridT kp ≤ 7797896) = true := by
  if h0 : kp < 32 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 0 checkHalfVPos_chunk_0 kp (by omega) (by omega) (by omega)
  else
  if h1 : kp < 64 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 32 checkHalfVPos_chunk_1 kp (by omega) (by omega) (by omega)
  else
  if h2 : kp < 96 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 64 checkHalfVPos_chunk_2 kp (by omega) (by omega) (by omega)
  else
  if h3 : kp < 128 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 96 checkHalfVPos_chunk_3 kp (by omega) (by omega) (by omega)
  else
  if h4 : kp < 160 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 128 checkHalfVPos_chunk_4 kp (by omega) (by omega) (by omega)
  else
  if h5 : kp < 192 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 160 checkHalfVPos_chunk_5 kp (by omega) (by omega) (by omega)
  else
  if h6 : kp < 224 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 192 checkHalfVPos_chunk_6 kp (by omega) (by omega) (by omega)
  else
  if h7 : kp < 256 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 224 checkHalfVPos_chunk_7 kp (by omega) (by omega) (by omega)
  else
  if h8 : kp < 288 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 256 checkHalfVPos_chunk_8 kp (by omega) (by omega) (by omega)
  else
  if h9 : kp < 320 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 288 checkHalfVPos_chunk_9 kp (by omega) (by omega) (by omega)
  else
  if h10 : kp < 352 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 320 checkHalfVPos_chunk_10 kp (by omega) (by omega) (by omega)
  else
  if h11 : kp < 384 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 352 checkHalfVPos_chunk_11 kp (by omega) (by omega) (by omega)
  else
  if h12 : kp < 416 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 384 checkHalfVPos_chunk_12 kp (by omega) (by omega) (by omega)
  else
  if h13 : kp < 448 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 416 checkHalfVPos_chunk_13 kp (by omega) (by omega) (by omega)
  else
  if h14 : kp < 480 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 448 checkHalfVPos_chunk_14 kp (by omega) (by omega) (by omega)
  else
  if h15 : kp < 512 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 480 checkHalfVPos_chunk_15 kp (by omega) (by omega) (by omega)
  else
  if h16 : kp < 544 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 512 checkHalfVPos_chunk_16 kp (by omega) (by omega) (by omega)
  else
  if h17 : kp < 576 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 544 checkHalfVPos_chunk_17 kp (by omega) (by omega) (by omega)
  else
  if h18 : kp < 608 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 576 checkHalfVPos_chunk_18 kp (by omega) (by omega) (by omega)
  else
  if h19 : kp < 640 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 608 checkHalfVPos_chunk_19 kp (by omega) (by omega) (by omega)
  else
  if h20 : kp < 672 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 640 checkHalfVPos_chunk_20 kp (by omega) (by omega) (by omega)
  else
  if h21 : kp < 704 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 672 checkHalfVPos_chunk_21 kp (by omega) (by omega) (by omega)
  else
  if h22 : kp < 736 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 704 checkHalfVPos_chunk_22 kp (by omega) (by omega) (by omega)
  else
  if h23 : kp < 768 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 736 checkHalfVPos_chunk_23 kp (by omega) (by omega) (by omega)
  else
  if h24 : kp < 800 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 768 checkHalfVPos_chunk_24 kp (by omega) (by omega) (by omega)
  else
  if h25 : kp < 832 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 800 checkHalfVPos_chunk_25 kp (by omega) (by omega) (by omega)
  else
  if h26 : kp < 864 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 832 checkHalfVPos_chunk_26 kp (by omega) (by omega) (by omega)
  else
  if h27 : kp < 896 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 864 checkHalfVPos_chunk_27 kp (by omega) (by omega) (by omega)
  else
  if h28 : kp < 928 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 896 checkHalfVPos_chunk_28 kp (by omega) (by omega) (by omega)
  else
  if h29 : kp < 960 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 928 checkHalfVPos_chunk_29 kp (by omega) (by omega) (by omega)
  else
  if h30 : kp < 992 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 960 checkHalfVPos_chunk_30 kp (by omega) (by omega) (by omega)
  else
  if h31 : kp < 1024 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 992 checkHalfVPos_chunk_31 kp (by omega) (by omega) (by omega)
  else
  if h32 : kp < 1056 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 1024 checkHalfVPos_chunk_32 kp (by omega) (by omega) (by omega)
  else
  if h33 : kp < 1088 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 1056 checkHalfVPos_chunk_33 kp (by omega) (by omega) (by omega)
  else
  if h34 : kp < 1120 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 1088 checkHalfVPos_chunk_34 kp (by omega) (by omega) (by omega)
  else
  if h35 : kp < 1152 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 1120 checkHalfVPos_chunk_35 kp (by omega) (by omega) (by omega)
  else
  if h36 : kp < 1184 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 1152 checkHalfVPos_chunk_36 kp (by omega) (by omega) (by omega)
  else
  exact allBinNat_sound 1205 (fun kp => decide (fastHalfPos400 certValGridT kp ≤ 7797896)) 5 1184 checkHalfVPos_chunk_37 kp (by omega) (by omega) (by omega)

theorem certValArray_halfVPos_pure : ∀ k : ℤ, gridHalfPosSum 400 certValArrayT k ≤ 7797896 := by
  intro k
  by_cases hIn : -402 ≤ k ∧ k ≤ 802
  · unfold certValArrayT
    rw [← fastHalfPos400_eq certValGridT_hasDepth2 hIn.1 hIn.2]
    exact decide_eq_true_eq.mp (checkHalfVPos_kp_true (k + 402).toNat (by omega))
  · have hZero : gridHalfPosSum 400 certValArrayT k = 0 := by
      unfold gridHalfPosSum gridCellZ
      apply Finset.sum_eq_zero; intro u hu
      have huLt : u < 400 := Finset.mem_range.mp hu
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hZero]; omega

end NoThreeInLine.Continuum
