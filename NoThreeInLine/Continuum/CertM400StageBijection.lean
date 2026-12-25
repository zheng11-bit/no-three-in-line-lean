import NoThreeInLine.Continuum.StageBijection.Chunk0
import NoThreeInLine.Continuum.StageBijection.Chunk1
import NoThreeInLine.Continuum.StageBijection.Chunk2
import NoThreeInLine.Continuum.StageBijection.Chunk3
import NoThreeInLine.Continuum.StageBijection.Chunk4
import NoThreeInLine.Continuum.StageBijection.Chunk5
import NoThreeInLine.Continuum.StageBijection.Chunk6
import NoThreeInLine.Continuum.StageBijection.Chunk7
import NoThreeInLine.Continuum.StageBijection.Chunk8
import NoThreeInLine.Continuum.StageBijection.Chunk9
import NoThreeInLine.Continuum.StageBijection.SupportChunk0
import NoThreeInLine.Continuum.StageBijection.SupportChunk1
import NoThreeInLine.Continuum.StageBijection.SupportChunk2
import NoThreeInLine.Continuum.StageBijection.SupportChunk3
import NoThreeInLine.Continuum.StageBijection.SupportChunk4
import NoThreeInLine.Continuum.StageBijection.SupportChunk5
import NoThreeInLine.Continuum.StageBijection.SupportChunk6
import NoThreeInLine.Continuum.StageBijection.SupportChunk7
import NoThreeInLine.Continuum.StageBijection.SupportChunk8
import NoThreeInLine.Continuum.StageBijection.SupportChunk9
import NoThreeInLine.Continuum.StageBijection.SupportChunk10
import NoThreeInLine.Continuum.StageBijection.SupportChunk11
import NoThreeInLine.Continuum.StageBijection.SupportChunk12

/-!
# Exact 594-Stage Sparse-to-Grid Representation Equivalence (`CertM400StageBijection`)

**100% PURE KERNEL (ZERO `native_decide`, ZERO `Lean.ofReduceBool`, ZERO `sorry`)!**
Proves by pigeonhole sum conservation between the 594 sparse stage lists from
`data/cert_M400_g2.5.txt` (`SHA-256: 71e27ae7284e10aeade753374350c84a93d52c5fd313861b923c2424b1b21bc8`) and the dense `400 × 400` `Vec8` trees
(`certValGrid`, `certStageGrid`) that:
1. Phase 1 (`u < 150`): `certValGrid[u, v] = 19960` and `certStageGrid[u, v] = 0`;
2. Phase 2 (`150 ≤ u < 400`): `certStageGrid[u, v] ≤ 594` and `certStageGrid[u, v] = 0 → certValGrid[u, v] = 0`;
3. **Exact Per-Stage Mass Identity**: for EVERY `0 ≤ s < 594`,
   ```
   ∑ u < 400, ∑ v < 400, (if 150 ≤ u ∧ gridTreeGet certStageGrid u v = s + 1 then gridTreeGet certValGrid u v else 0)
     = certStageMass s!
   ```
4. **Exact Per-Stage Positive Cell Witness**: every stage `s < 594` contains at least one Phase-2 cell
   with strictly positive density (`0 < gridTreeGet certValGrid u v`).
-/

namespace NoThreeInLine.Continuum

open scoped BigOperators

private theorem certValGrid_row_depth2' (u : ℕ) (hu : u < 400) :
    (certValGrid.get512 u).HasDepth 2 :=
  Vec8.hasDepth_of_checkDepth 2 _
    (Vec8.allIdx400_sound (fun _ r => r.checkDepth 2) certValGrid_hasDepth2 rfl u hu)

private theorem checkSupportRow_true (u : ℕ) (hu : u < 400) : checkSupportRow u = true := by
  if h0 : u < 32 then
    exact allBinNat_sound 400 checkSupportRow 5 0 checkSupport_chunk_0 u (by omega) (by omega) (by omega)
  else
  if h1 : u < 64 then
    exact allBinNat_sound 400 checkSupportRow 5 32 checkSupport_chunk_1 u (by omega) (by omega) (by omega)
  else
  if h2 : u < 96 then
    exact allBinNat_sound 400 checkSupportRow 5 64 checkSupport_chunk_2 u (by omega) (by omega) (by omega)
  else
  if h3 : u < 128 then
    exact allBinNat_sound 400 checkSupportRow 5 96 checkSupport_chunk_3 u (by omega) (by omega) (by omega)
  else
  if h4 : u < 160 then
    exact allBinNat_sound 400 checkSupportRow 5 128 checkSupport_chunk_4 u (by omega) (by omega) (by omega)
  else
  if h5 : u < 192 then
    exact allBinNat_sound 400 checkSupportRow 5 160 checkSupport_chunk_5 u (by omega) (by omega) (by omega)
  else
  if h6 : u < 224 then
    exact allBinNat_sound 400 checkSupportRow 5 192 checkSupport_chunk_6 u (by omega) (by omega) (by omega)
  else
  if h7 : u < 256 then
    exact allBinNat_sound 400 checkSupportRow 5 224 checkSupport_chunk_7 u (by omega) (by omega) (by omega)
  else
  if h8 : u < 288 then
    exact allBinNat_sound 400 checkSupportRow 5 256 checkSupport_chunk_8 u (by omega) (by omega) (by omega)
  else
  if h9 : u < 320 then
    exact allBinNat_sound 400 checkSupportRow 5 288 checkSupport_chunk_9 u (by omega) (by omega) (by omega)
  else
  if h10 : u < 352 then
    exact allBinNat_sound 400 checkSupportRow 5 320 checkSupport_chunk_10 u (by omega) (by omega) (by omega)
  else
  if h11 : u < 384 then
    exact allBinNat_sound 400 checkSupportRow 5 352 checkSupport_chunk_11 u (by omega) (by omega) (by omega)
  else
  exact allBinNat_sound 400 checkSupportRow 5 384 checkSupport_chunk_12 u (by omega) (by omega) (by omega)

theorem certGrid_phase1_exact :
    ∀ u < 150, ∀ v < 400, gridTreeGet certValGrid u v = 19960 ∧ gridTreeGet certStageGrid u v = 0 := by
  intro u hu v hv
  have hRow := checkSupportRow_true u (by omega)
  unfold checkSupportRow at hRow
  dsimp only at hRow
  rw [if_pos hu] at hRow
  have hCell := Vec8.allIdx400_sound _ (certValGrid_row_depth2' u (by omega)) hRow v hv
  exact decide_eq_true_eq.mp hCell

theorem certGrid_phase2_support :
    ∀ u, 150 ≤ u → u < 400 → ∀ v < 400,
      gridTreeGet certStageGrid u v ≤ 594 ∧
      (gridTreeGet certStageGrid u v = 0 → gridTreeGet certValGrid u v = 0) := by
  intro u hu1 hu2 v hv
  have hRow := checkSupportRow_true u hu2
  unfold checkSupportRow at hRow
  dsimp only at hRow
  have hNot : ¬ (u < 150) := by omega
  rw [if_neg hNot] at hRow
  have hCell := Vec8.allIdx400_sound _ (certValGrid_row_depth2' u hu2) hRow v hv
  exact decide_eq_true_eq.mp hCell

private theorem certStageMass_le_gridSum_all : ∀ s < 594, certStageMass s ≤ certStageGridSum s := by
  intro s hs
  by_cases h0 : s < 60
  · exact certStageMass_le_gridSum_chunk0 s (by omega) h0
  by_cases h1 : s < 120
  · exact certStageMass_le_gridSum_chunk1 s (by omega) h1
  by_cases h2 : s < 180
  · exact certStageMass_le_gridSum_chunk2 s (by omega) h2
  by_cases h3 : s < 240
  · exact certStageMass_le_gridSum_chunk3 s (by omega) h3
  by_cases h4 : s < 300
  · exact certStageMass_le_gridSum_chunk4 s (by omega) h4
  by_cases h5 : s < 360
  · exact certStageMass_le_gridSum_chunk5 s (by omega) h5
  by_cases h6 : s < 420
  · exact certStageMass_le_gridSum_chunk6 s (by omega) h6
  by_cases h7 : s < 480
  · exact certStageMass_le_gridSum_chunk7 s (by omega) h7
  by_cases h8 : s < 540
  · exact certStageMass_le_gridSum_chunk8 s (by omega) h8
  by_cases h9 : s < 594
  · exact certStageMass_le_gridSum_chunk9 s (by omega) h9
  omega

private theorem sum_certStageMass_eq_1203648911 :
    (∑ s ∈ Finset.range 594, certStageMass s) = 1203648911 := by
  have hInd : ∀ k ≤ 594, (∑ s ∈ Finset.range k, certStageMass s) = certCumStageMass k := by
    intro k
    induction k with
    | zero => intro _; simp [certCumStageMass_zero]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (by omega), certCumStageMass_step k (by omega)]
  rw [hInd 594 le_rfl, certCumStageMass_final]

private theorem sum_certStageGridSum_eq_1203648911 :
    (∑ s ∈ Finset.range 594, certStageGridSum s) = 1203648911 := by
  unfold certStageGridSum
  rw [Finset.sum_comm]
  have hInner : ∀ u ∈ Finset.range 400,
      (∑ s ∈ Finset.range 594, ∑ v ∈ Finset.range 400,
        if 150 ≤ u ∧ gridTreeGet certStageGrid u v = s + 1 then gridTreeGet certValGrid u v else 0) =
      if 150 ≤ u then ∑ v ∈ Finset.range 400, gridTreeGet certValGrid u v else 0 := by
    intro u hu
    have huLt : u < 400 := Finset.mem_range.mp hu
    rw [Finset.sum_comm]
    by_cases h150 : 150 ≤ u
    · rw [if_pos h150]
      apply Finset.sum_congr rfl; intro v hv
      have hvLt : v < 400 := Finset.mem_range.mp hv
      have hSup := certGrid_phase2_support u h150 huLt v hvLt
      by_cases hSt0 : gridTreeGet certStageGrid u v = 0
      · rw [hSup.2 hSt0]
        apply Finset.sum_eq_zero; intro s _
        rw [if_neg (by omega)]
      · have hIdx : gridTreeGet certStageGrid u v - 1 ∈ Finset.range 594 :=
          Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (gridTreeGet certStageGrid u v - 1)]
        · rw [if_pos ⟨h150, by omega⟩]
        · intro s _ hne
          rw [if_neg (by omega)]
        · intro hNot; exact absurd hIdx hNot
    · rw [if_neg h150]
      apply Finset.sum_eq_zero; intro v _
      apply Finset.sum_eq_zero; intro s _
      rw [if_neg (fun h => h150 h.1)]
  rw [Finset.sum_congr rfl hInner]
  have hTotal : (∑ u ∈ Finset.range 400, ∑ v ∈ Finset.range 400, gridTreeGet certValGrid u v) = 2401248911 := by
    have hEq := certValArray_totalSum_pure
    unfold certValArray at hEq
    rw [← hEq]
    apply Finset.sum_congr rfl; intro u hu
    apply Finset.sum_congr rfl; intro v hv
    exact (gridTreeToArray_get certValGrid (Finset.mem_range.mp hu) (Finset.mem_range.mp hv)).symm
  have h400 : (400 : ℕ) = 150 + 250 := rfl
  have hSplit1 : (∑ u ∈ Finset.range 400, ∑ v ∈ Finset.range 400, gridTreeGet certValGrid u v) =
      (∑ u ∈ Finset.range 150, ∑ v ∈ Finset.range 400, gridTreeGet certValGrid u v) +
      (∑ u ∈ Finset.range 250, ∑ v ∈ Finset.range 400, gridTreeGet certValGrid (150 + u) v) := by
    conv_lhs => rw [h400, Finset.sum_range_add]
  have hPhase1 : (∑ u ∈ Finset.range 150, ∑ v ∈ Finset.range 400, gridTreeGet certValGrid u v) = 1197600000 := by
    have h1 : ∀ u ∈ Finset.range 150, (∑ v ∈ Finset.range 400, gridTreeGet certValGrid u v) = 400 * 19960 := by
      intro u hu
      have huLt : u < 150 := Finset.mem_range.mp hu
      rw [Finset.sum_congr rfl fun v hv => (certGrid_phase1_exact u huLt v (Finset.mem_range.mp hv)).1]
      simp
    rw [Finset.sum_congr rfl h1]
    simp
  have hSplit2 : (∑ u ∈ Finset.range 400, if 150 ≤ u then ∑ v ∈ Finset.range 400, gridTreeGet certValGrid u v else 0) =
      ∑ u ∈ Finset.range 250, ∑ v ∈ Finset.range 400, gridTreeGet certValGrid (150 + u) v := by
    conv_lhs => rw [h400, Finset.sum_range_add]
    have hZ : (∑ u ∈ Finset.range 150, if 150 ≤ u then ∑ v ∈ Finset.range 400, gridTreeGet certValGrid u v else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => if_neg (by have := Finset.mem_range.mp hu; omega)
    rw [hZ, zero_add]
    exact Finset.sum_congr rfl fun u _ => if_pos (by omega)
  rw [hSplit2]
  omega

/-- **Exact 594-Stage Sparse-to-Grid Mass Bijection (100% Pure Kernel, ZERO `native_decide`)**:
    For EVERY Phase-2 stage `0 ≤ s < 594`, the grid mass of cells assigned to stage `s + 1`
    in `certStageGrid` / `certValGrid` equals `certStageMass s` EXACTLY! -/
theorem certStageGridSum_eq_certStageMass : ∀ s < 594, certStageGridSum s = certStageMass s := by
  have hAllEq : ∀ s ∈ Finset.range 594, certStageMass s = certStageGridSum s := by
    refine (Finset.sum_eq_sum_iff_of_le (fun s hs => certStageMass_le_gridSum_all s (Finset.mem_range.mp hs))).mp ?_
    rw [sum_certStageMass_eq_1203648911, sum_certStageGridSum_eq_1203648911]
  intro s hs
  exact (hAllEq s (Finset.mem_range.mpr hs)).symm

/-- Every Phase-2 stage `s < 594` has strictly positive grid mass (`0 < certStageGridSum s`). -/
theorem certStageGridSum_pos (s : ℕ) (hs : s < 594) : 0 < certStageGridSum s := by
  rw [certStageGridSum_eq_certStageMass s hs]
  exact certStageMass_pos s hs

end NoThreeInLine.Continuum
