import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk0
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk1
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk2
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk3
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk4
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk5
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk6
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk7
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk8
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk9
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk10
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk11
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk12
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk13
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk14
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk15
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk16
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk17
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk18
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk19
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk20
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk21
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk22
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk23
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk24
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk25
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk26
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk27
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk28
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk29
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk30
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk31
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk32
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk33
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk34
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk35
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk36
import NoThreeInLine.Continuum.PureDirCap.HalfVNegChunk37

/-! Pure-kernel proof of slope `-2` capacity `≤ 7797896` on `certValArrayT` (ZERO `native_decide`). -/

namespace NoThreeInLine.Continuum

open scoped BigOperators
open NoThreeInLineCert

private theorem checkHalfVNeg_kp_true (kp : ℕ) (hkp : kp < 1205) :
    decide (fastHalfNeg400 certValGridT kp ≤ 7797896) = true := by
  if h0 : kp < 32 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 0 checkHalfVNeg_chunk_0 kp (by omega) (by omega) (by omega)
  else
  if h1 : kp < 64 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 32 checkHalfVNeg_chunk_1 kp (by omega) (by omega) (by omega)
  else
  if h2 : kp < 96 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 64 checkHalfVNeg_chunk_2 kp (by omega) (by omega) (by omega)
  else
  if h3 : kp < 128 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 96 checkHalfVNeg_chunk_3 kp (by omega) (by omega) (by omega)
  else
  if h4 : kp < 160 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 128 checkHalfVNeg_chunk_4 kp (by omega) (by omega) (by omega)
  else
  if h5 : kp < 192 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 160 checkHalfVNeg_chunk_5 kp (by omega) (by omega) (by omega)
  else
  if h6 : kp < 224 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 192 checkHalfVNeg_chunk_6 kp (by omega) (by omega) (by omega)
  else
  if h7 : kp < 256 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 224 checkHalfVNeg_chunk_7 kp (by omega) (by omega) (by omega)
  else
  if h8 : kp < 288 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 256 checkHalfVNeg_chunk_8 kp (by omega) (by omega) (by omega)
  else
  if h9 : kp < 320 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 288 checkHalfVNeg_chunk_9 kp (by omega) (by omega) (by omega)
  else
  if h10 : kp < 352 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 320 checkHalfVNeg_chunk_10 kp (by omega) (by omega) (by omega)
  else
  if h11 : kp < 384 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 352 checkHalfVNeg_chunk_11 kp (by omega) (by omega) (by omega)
  else
  if h12 : kp < 416 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 384 checkHalfVNeg_chunk_12 kp (by omega) (by omega) (by omega)
  else
  if h13 : kp < 448 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 416 checkHalfVNeg_chunk_13 kp (by omega) (by omega) (by omega)
  else
  if h14 : kp < 480 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 448 checkHalfVNeg_chunk_14 kp (by omega) (by omega) (by omega)
  else
  if h15 : kp < 512 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 480 checkHalfVNeg_chunk_15 kp (by omega) (by omega) (by omega)
  else
  if h16 : kp < 544 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 512 checkHalfVNeg_chunk_16 kp (by omega) (by omega) (by omega)
  else
  if h17 : kp < 576 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 544 checkHalfVNeg_chunk_17 kp (by omega) (by omega) (by omega)
  else
  if h18 : kp < 608 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 576 checkHalfVNeg_chunk_18 kp (by omega) (by omega) (by omega)
  else
  if h19 : kp < 640 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 608 checkHalfVNeg_chunk_19 kp (by omega) (by omega) (by omega)
  else
  if h20 : kp < 672 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 640 checkHalfVNeg_chunk_20 kp (by omega) (by omega) (by omega)
  else
  if h21 : kp < 704 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 672 checkHalfVNeg_chunk_21 kp (by omega) (by omega) (by omega)
  else
  if h22 : kp < 736 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 704 checkHalfVNeg_chunk_22 kp (by omega) (by omega) (by omega)
  else
  if h23 : kp < 768 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 736 checkHalfVNeg_chunk_23 kp (by omega) (by omega) (by omega)
  else
  if h24 : kp < 800 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 768 checkHalfVNeg_chunk_24 kp (by omega) (by omega) (by omega)
  else
  if h25 : kp < 832 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 800 checkHalfVNeg_chunk_25 kp (by omega) (by omega) (by omega)
  else
  if h26 : kp < 864 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 832 checkHalfVNeg_chunk_26 kp (by omega) (by omega) (by omega)
  else
  if h27 : kp < 896 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 864 checkHalfVNeg_chunk_27 kp (by omega) (by omega) (by omega)
  else
  if h28 : kp < 928 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 896 checkHalfVNeg_chunk_28 kp (by omega) (by omega) (by omega)
  else
  if h29 : kp < 960 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 928 checkHalfVNeg_chunk_29 kp (by omega) (by omega) (by omega)
  else
  if h30 : kp < 992 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 960 checkHalfVNeg_chunk_30 kp (by omega) (by omega) (by omega)
  else
  if h31 : kp < 1024 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 992 checkHalfVNeg_chunk_31 kp (by omega) (by omega) (by omega)
  else
  if h32 : kp < 1056 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 1024 checkHalfVNeg_chunk_32 kp (by omega) (by omega) (by omega)
  else
  if h33 : kp < 1088 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 1056 checkHalfVNeg_chunk_33 kp (by omega) (by omega) (by omega)
  else
  if h34 : kp < 1120 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 1088 checkHalfVNeg_chunk_34 kp (by omega) (by omega) (by omega)
  else
  if h35 : kp < 1152 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 1120 checkHalfVNeg_chunk_35 kp (by omega) (by omega) (by omega)
  else
  if h36 : kp < 1184 then
    exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 1152 checkHalfVNeg_chunk_36 kp (by omega) (by omega) (by omega)
  else
  exact allBinNat_sound 1205 (fun kp => decide (fastHalfNeg400 certValGridT kp ≤ 7797896)) 5 1184 checkHalfVNeg_chunk_37 kp (by omega) (by omega) (by omega)

theorem certValArray_halfVNeg_pure : ∀ k : ℤ, gridHalfNegSum 400 certValArrayT k ≤ 7797896 := by
  intro k
  by_cases hIn : -2 ≤ k ∧ k ≤ 1202
  · unfold certValArrayT
    rw [← fastHalfNeg400_eq certValGridT_hasDepth2 hIn.1 hIn.2]
    exact decide_eq_true_eq.mp (checkHalfVNeg_kp_true (k + 2).toNat (by omega))
  · have hZero : gridHalfNegSum 400 certValArrayT k = 0 := by
      unfold gridHalfNegSum gridCellZ
      apply Finset.sum_eq_zero; intro u hu
      have huLt : u < 400 := Finset.mem_range.mp hu
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hZero]; omega

end NoThreeInLine.Continuum
