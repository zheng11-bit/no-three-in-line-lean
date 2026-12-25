import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteExtPreExt
import NoThreeInLine.Closure.ConcreteConSeqWindow

/-!
# Static Geometry, Non-Live Vanishing & `k₀ = 0` Pinning Bounds (`ConcreteConSeqStaticPin`)

Provides the complete deterministic and static-geometric foundation for **Phase 4** (`ConcreteStkSeqDischarge`
and `ConcreteConSeqDischarge`) with **ZERO `sorry`, ZERO `native_decide`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`**:

1. **Non-Live & Phase-1-Inconsistent Cell Vanishing**:
   - `band3RegionResPts_empty_of_phase1_inconsistent`, `conRes_eq_zero_of_phase1_inconsistent`,
     `stkRes_eq_zero_of_phase1_inconsistent`: if any free/non-root region cell violates
     `phase1Slice = some j₁ → coarseCell.2.1 < 150`, BOTH `rawCount = 0` and `vRef = 0`!
   - `concreteRhoCell_eq_zero_of_not_live`, `pathWeight_pos_placed_inter_cellPts_empty_of_not_live`,
     `conRes_eq_zero_of_nonlive_placed`, `stkRes_eq_zero_of_nonlive_placed`: if any placed slot
     lies in a non-live cell, BOTH `rawCount = 0` and `vRef = 0` on every positive-weight path!
2. **Static Rooted-Chain Pinning Bounds (`StkResIdx` at `k₀ = 0`)**:
   - `card_stkGeoRealizationsRes_le` (`≤ (24 * n² * ln n)^m`),
   - `card_stkGeoRealizationsRes_mid_pin_le` (any `P_pin ⊆ Fin m`, saving `3 / (n * RB2 * 24 * ln n)` per pin,
     plus exact micro-subcell bound `2 * n / (m_micro * RB2) + 1` at depth `1`!),
   - `card_stkGeoRealizationsRes_band1_pin_le` (single Band-1 line `L₀` pinning `f i* ∈ L₀`, saving
     `30 * τ_max / (24 * n)` via `card_cone_pairs_le`!).
3. **Static Two-Endpoint Path Pinning Bounds (`ConResIdx` at `k₀ = 0`)**:
   - `card_geoSeg_pin_rb2_le` (for all `r ≥ 3` and nonempty `P_pin`, saves an extra `1 / RB2` over
     `card_geoSeg_pin_le`!),
   - `card_conResGeo_le`, `card_conResGeo_mid_pin_rb2_le`, and `card_conResGeo_band1_pin_le`
     across all three tiers (`tier0`, `tier1`, `tier2`)!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Phase-1 Consistency & Non-Live Placed-Cell Vanishing -/

/-- Convenience predicate: cell `c` has consistent `phase1Slice` (`some j₁ → coarseY < 150`). -/
def PaperRefinedCell.IsPhase1Consistent {R0 : ℕ} (c : PaperRefinedCell R0) : Prop :=
  ∀ j₁ : Fin 10000, c.phase1Slice = some j₁ → c.coarseCell.2.1 < 150

lemma band3RegionResPts_empty_of_not_phase1Consistent {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) (reg : Band3RegionRes R0 M_dir m_micro D₀)
    (hNot : ¬ (band3RegionResCell reg).IsPhase1Consistent) :
    band3RegionResPts hn R0 M_dir hm D₀ reg = ∅ := by
  by_contra hNE
  have hNonempty : (band3RegionResPts hn R0 M_dir hm D₀ reg).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr hNE
  have hCellNE : (paperRefinedCellPts hn R0 M_dir (band3RegionResCell reg)).Nonempty :=
    hNonempty.mono (band3RegionResPts_subset_cell hn R0 M_dir hm D₀ reg)
  apply hNot
  intro j₁ hj₁
  exact paperRefinedCell_coarseY_lt_150_of_phase1_nonempty hn R0 M_dir hj₁ hCellNE

lemma conResGeo_empty_of_not_phase1Consistent {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M : ℕ)
    (r : ConResIdx n R0 M_dir m_micro D₀ M)
    (i : Fin (2 * r.pathLen + 1)) (hNP : ¬ r.isPinnedSlot i)
    (hNot : ¬ (band3RegionResCell (r.template.region i)).IsPhase1Consistent) :
    conResGeo hn R0 M_dir RB2 R_bdy hm D₀ r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro f hf
  have hMem := (Finset.mem_filter.mp hf).2.2.2.1 i hNP
  rw [band3RegionResPts_empty_of_not_phase1Consistent hn R0 M_dir hm D₀ _ hNot] at hMem
  exact Finset.notMem_empty _ hMem

lemma stkGeoRealizationsRes_empty_of_not_phase1Consistent {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk)
    (i : Fin (2 * (r.len.1 + 1) + 1)) (hi0 : i.1 ≠ 0)
    (hNot : ¬ (band3RegionResCell (r.template.region i)).IsPhase1Consistent) :
    stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro f hf
  have hMem := (Finset.mem_filter.mp hf).2.2.2.1 i hi0
  rw [band3RegionResPts_empty_of_not_phase1Consistent hn R0 M_dir hm D₀ _ hNot] at hMem
  exact Finset.notMem_empty _ hMem

lemma conRes_eq_zero_of_not_phase1Consistent {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M : ℕ)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (i : Fin (2 * r.pathLen + 1)) (hNP : ¬ r.isPinnedSlot i)
    (hNot : ¬ (band3RegionResCell (r.template.region i)).IsPhase1Consistent)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) (k : ℕ) :
    conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r st = 0 ∧
    conResVRef hn M_dir RB2 R_bdy hm D₀ r k = 0 := by
  have hEmp := conResGeo_empty_of_not_phase1Consistent hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ M r i hNP hNot
  constructor
  · unfold conResRawCount band3PathCountRes
    change ∑ f ∈ conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r, _ = 0
    rw [hEmp, Finset.sum_empty]
  · unfold conResVRef; rw [hEmp, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul]

lemma stkRes_eq_zero_of_not_phase1Consistent {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (i : Fin (2 * (r.len.1 + 1) + 1)) (hi0 : i.1 ≠ 0)
    (hNot : ¬ (band3RegionResCell (r.template.region i)).IsPhase1Consistent)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) (k : ℕ) :
    stkResRawCount hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r st = 0 ∧
    stkResVRef hn M_dir RB2 hm D₀ M_stk r k = 0 := by
  have hEmp := stkGeoRealizationsRes_empty_of_not_phase1Consistent hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r i hi0 hNot
  constructor
  · unfold stkResRawCount; rw [hEmp, Finset.sum_empty]
  · unfold stkResVRef; rw [hEmp, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul]

/-- Any non-live consistent cell `c` has zero continuum density `concreteRhoCell n k c = 0` for all `k`! -/
theorem concreteRhoCell_eq_zero_of_not_live {n R0 : ℕ} {c : PaperRefinedCell R0}
    (hCons : c.IsPhase1Consistent) (hNotLive : ¬ paperRefinedCellIsLive R0 c) (k : ℕ) :
    concreteRhoCell n k c = 0 := by
  unfold concreteRhoCell unifiedStepCellDensityGen
  rw [Finset.sum_eq_zero, mul_zero]
  intro j _
  unfold unifiedStageCellVelGen
  by_cases h1 : (certStageOfStep n j).1 < 10000
  · rw [dif_pos h1]
    split_ifs with h2
    · exfalso; apply hNotLive; unfold paperRefinedCellIsLive; rw [h2]; trivial
    · rfl
  · rw [dif_neg h1]; dsimp only
    split_ifs with h3
    · exfalso
      cases hSl : c.phase1Slice with
      | some j₁ => exact absurd (hCons j₁ hSl) (by have := h3.1; omega)
      | none =>
        apply hNotLive; unfold paperRefinedCellIsLive; rw [hSl]
        have hStLt := (certStageOfStep n j).2
        have hStEq := h3.2
        exact ⟨h3.1, by omega, by omega⟩
    · rfl

/-- On any positive-weight trajectory of `concretePaperSpecFull`, every non-live cell `c` NEVER
    receives any placed point at any step `k ≤ N`! -/
theorem pathWeight_pos_placed_inter_cellPts_empty_of_not_live
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hPos : 0 < pathWeight (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N ω)
    {c : PaperRefinedCell R0} (hNotLive : ¬ paperRefinedCellIsLive R0 c) :
    ∀ k : Fin (N + 1), (ω k).placed ∩ paperRefinedCellPts hn R0 M_dir c = ∅ := by
  have hInit : ω 0 = initFullState n (PaperBand1LineIdx n R0) := by
    by_contra hNe; unfold pathWeight at hPos; rw [if_neg hNe, zero_mul] at hPos; exact lt_irrefl 0 hPos
  have hStepPos : ∀ j : Fin N,
      0 < fullThreeBandTrans (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) j.1 (ω j.castSucc) (ω j.succ) := by
    intro j
    by_contra hLe; push Not at hLe
    have h0 : fullThreeBandTrans (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) j.1 (ω j.castSucc) (ω j.succ) = 0 :=
      le_antisymm hLe ((fullThreeBandKernel _).nonneg j.1 _ _)
    have hProd0 : (∏ i : Fin N, (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)).trans
        i.1 (ω i.castSucc) (ω i.succ)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
    unfold pathWeight at hPos; rw [hProd0, mul_zero] at hPos; exact lt_irrefl 0 hPos
  intro k
  induction hk : k.1 generalizing k with
  | zero =>
    have hk0 : k = 0 := Fin.ext hk
    rw [hk0, hInit]; simp [initFullState]
  | succ m ih =>
    have hmLtN : m < N := by have := k.2; omega
    have hPrev := ih ⟨m, by omega⟩ rfl
    have hNotAct : c ∉ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur m := by
      intro hAct
      rcases mem_unifiedStageActiveCells_iff_stage hAct with ⟨hLive, _⟩
      exact hNotLive hLive
    have hEqStep := fullThreeBandTrans_placed_inter_cellPts_eq_of_not_active hn R0 M_dir RB2 C0 uMax eta1 m
      (ω ⟨m, by omega⟩) (ω ⟨m + 1, by omega⟩) (hStepPos ⟨m, hmLtN⟩) hNotAct
    have hkEq : k = ⟨m + 1, by omega⟩ := Fin.ext hk
    rw [hkEq, hEqStep, hPrev]

theorem conRes_eq_zero_of_nonlive_placed {n N : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M : ℕ)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (i : Fin (2 * r.pathLen + 1)) (hiPl : i ∈ r.template.placedSlots)
    (hNotLive : ¬ paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hPos : 0 < pathWeight (fullThreeBandKernel (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N ω)
    (k : Fin (N + 1)) :
    conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r (ω k) = 0 ∧
    conResVRef hn M_dir RB2 R_bdy hm D₀ r k.1 = 0 := by
  have hNP : ¬ r.isPinnedSlot i := by
    have hIn : i ∈ r.freePlacedSlots := r.freePlacedSlots_eq_placedSlots ▸ hiPl
    exact (Finset.mem_filter.mp hIn).2
  by_cases hCons : (band3RegionResCell (r.template.region i)).IsPhase1Consistent
  · constructor
    · unfold conResRawCount band3PathCountRes
      refine Finset.sum_eq_zero fun f hf => ?_
      rw [if_neg]; intro hV
      have hPlF : f i ∈ (ω k).placed := hV.1 i hNP (Finset.mem_filter.mp hiPl).2
      have hCellF : f i ∈ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir (band3RegionResCell (r.template.region i)) :=
        band3RegionResPts_subset_cell hn _ M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 i hNP)
      have hMem : f i ∈ (ω k).placed ∩ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir
          (band3RegionResCell (r.template.region i)) := Finset.mem_inter.mpr ⟨hPlF, hCellF⟩
      rw [pathWeight_pos_placed_inter_cellPts_empty_of_not_live hn _ M_dir RB2 _ _ _ ω hPos hNotLive k] at hMem
      exact Finset.notMem_empty _ hMem
    · unfold conResVRef
      rw [Finset.prod_eq_zero hiPl (by rw [concreteRhoCell_eq_zero_of_not_live hCons hNotLive k.1, zero_div]),
          mul_zero, zero_mul]
  · exact conRes_eq_zero_of_not_phase1Consistent hn M_dir RB2 R_bdy hm D₀ M r i hNP hCons (ω k) k.1

theorem stkRes_eq_zero_of_nonlive_placed {n N : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (i : Fin (2 * (r.len.1 + 1) + 1)) (hiPl : i ∈ r.template.nonRootPlacedSlots)
    (hNotLive : ¬ paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hPos : 0 < pathWeight (fullThreeBandKernel (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N ω)
    (k : Fin (N + 1)) :
    stkResRawCount hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r (ω k) = 0 ∧
    stkResVRef hn M_dir RB2 hm D₀ M_stk r k.1 = 0 := by
  have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hiPl).2
  have hiT : r.template.isPlaced i = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hiPl).1).2
  by_cases hCons : (band3RegionResCell (r.template.region i)).IsPhase1Consistent
  · constructor
    · unfold stkResRawCount
      refine Finset.sum_eq_zero fun f hf => ?_
      rw [if_neg]; intro hV
      have hPlF : f i ∈ (ω k).placed := hV.1 i hi0 hiT
      have hCellF : f i ∈ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir (band3RegionResCell (r.template.region i)) :=
        band3RegionResPts_subset_cell hn _ M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 i hi0)
      have hMem : f i ∈ (ω k).placed ∩ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir
          (band3RegionResCell (r.template.region i)) := Finset.mem_inter.mpr ⟨hPlF, hCellF⟩
      rw [pathWeight_pos_placed_inter_cellPts_empty_of_not_live hn _ M_dir RB2 _ _ _ ω hPos hNotLive k] at hMem
      exact Finset.notMem_empty _ hMem
    · unfold stkResVRef
      rw [Finset.prod_eq_zero hiPl (by rw [concreteRhoCell_eq_zero_of_not_live hCons hNotLive k.1, zero_div]),
          mul_zero, zero_mul]
  · exact stkRes_eq_zero_of_not_phase1Consistent hn M_dir RB2 hm D₀ M_stk r i hi0 hCons (ω k) k.1

/-! ### 2. Static Rooted-Chain Pinning Bounds (`StkResIdx` at `k₀ = 0`) -/

/-- Underlying Finset of `band3CollinearPairs RB2 v Finset.univ Finset.univ`. -/
private noncomputable def band3CollinearPairFinset {n : ℕ} (RB2 : ℕ) (v : Fin n × Fin n) :
    Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  ((Finset.univ : Finset (Fin n × Fin n)) ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter fun wz =>
    v ≠ wz.1 ∧ v ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧
    Collinear (Process.toZ v) (Process.toZ wz.1) (Process.toZ wz.2) ∧
    RB2 < rInfVec (primVec ((wz.1.1 : ℤ) - (v.1 : ℤ), (wz.1.2 : ℤ) - (v.2 : ℤ)))

private lemma card_band3CollinearPairFinset_le {n RB2 : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2)
    (v : Fin n × Fin n) :
    ((band3CollinearPairFinset RB2 v).card : ℝ) ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) :=
  band3CollinearPairs_le_24_sq_log hn3 hRB2 v Finset.univ Finset.univ

/-- Pure geometric rooted simple-path family of length `m` from fixed root `v` (no cell restriction). -/
noncomputable def geoRootedFamily {n : ℕ} (R0 RB2 m : ℕ) (v : Fin n × Fin n) :
    Finset (Fin (2 * m + 1) → Fin n × Fin n) :=
  Finset.univ.filter fun f =>
    Function.Injective f ∧
    f (spineSlot (0 : Fin (m + 1))) = v ∧
    (∀ i j : Fin (2 * m + 1), i ≠ j → R0 < bdyLineHeight (f i, f j)) ∧
    (∀ j : Fin m,
      Collinear (Process.toZ (f (spineSlot j.castSucc))) (Process.toZ (f (midSlot j)))
        (Process.toZ (f (spineSlot j.succ))) ∧
      RB2 < bdyLineHeight (f (spineSlot j.castSucc), f (spineSlot j.succ)))

lemma stkGeoRealizationsRes_subset_geoRootedFamily {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) :
    stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r ⊆
      geoRootedFamily R0 RB2 (r.len.1 + 1) r.root := by
  intro f hf
  rcases (Finset.mem_filter.mp hf).2 with ⟨hInj, hRoot, _, hB1, hTrip, _⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, hInj, hRoot, hB1, hTrip⟩

/-- **STATIC ROOTED-CHAIN MIDPOINT PINNING (`card_geoRooted_mid_pin_le`)**:
    For ANY `m ≥ 0`, `3 ≤ n`, `1 ≤ RB2`, `RB2 ≤ n`, root `v`, pinned midpoint set `P_pin ⊆ Fin m`,
    and `ψ_mid`, the number of rooted `m`-triple Band-3 chains agreeing with `ψ_mid` on `P_pin` is
    at most `(3 * n / RB2)^(|P_pin|) * (24 * n² * ln n)^(m - |P_pin|)`! -/
theorem card_geoRooted_mid_pin_le {n R0 RB2 : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2Le : RB2 ≤ n) :
    ∀ (m : ℕ) (v : Fin n × Fin n) (P_pin : Finset (Fin m)) (ψ_mid : Fin m → Fin n × Fin n),
      (((geoRootedFamily R0 RB2 m v).filter fun f =>
          ∀ j ∈ P_pin, f (midSlot j) = ψ_mid j).card : ℝ) ≤
        ((3 * (n : ℝ) / (RB2 : ℝ)) ^ P_pin.card) *
          ((24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (m - P_pin.card)) := by
  have hn1 : 1 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  intro m
  induction m with
  | zero =>
    intro v P_pin ψ_mid
    have hP0 : P_pin = ∅ := by ext j; exact Fin.elim0 j
    rw [hP0, Finset.card_empty, Nat.sub_zero, pow_zero, pow_zero, mul_one]
    have hSub : ((geoRootedFamily R0 RB2 0 v).filter fun _ => True).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro f₁ hf₁ f₂ hf₂
      funext i
      have hi : i = spineSlot (0 : Fin 1) := Fin.ext (by have := i.2; dsimp [spineSlot]; omega)
      rw [hi]
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2.2.1
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2.2.1
      exact h1.trans h2.symm
    exact_mod_cast le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Subset.refl _)) |>.trans
      (by
        refine Finset.card_le_card (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, trivial⟩))) hSub
  | succ m' ih =>
    intro v P_pin ψ_mid
    set F := (geoRootedFamily R0 RB2 (m' + 1) v).filter fun f => ∀ j ∈ P_pin, f (midSlot j) = ψ_mid j
    let P_tail : Finset (Fin m') := Finset.univ.filter fun j => j.succ ∈ P_pin
    let ψ_tail : Fin m' → Fin n × Fin n := fun j => ψ_mid j.succ
    -- Tail projection from any fixed `(u₀, z₁)`:
    have hTailFib : ∀ (u₀ z₁ : Fin n × Fin n),
        ((F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = u₀ ∧
            f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = z₁).card : ℝ) ≤
          ((3 * (n : ℝ) / (RB2 : ℝ)) ^ P_tail.card) *
            ((24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (m' - P_tail.card)) := fun u₀ z₁ => by
      let tailOf : (Fin (2 * (m' + 1) + 1) → Fin n × Fin n) → (Fin (2 * m' + 1) → Fin n × Fin n) :=
        fun f i => f ⟨i.1 + 2, by have := i.2; omega⟩
      have hInj : Set.InjOn tailOf ((F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = u₀ ∧
          f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = z₁) : Set _) := by
        intro f₁ hf₁ f₂ hf₂ hEq
        have hF1 := Finset.mem_filter.mp hf₁
        have hF2 := Finset.mem_filter.mp hf₂
        have hR1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hF1.1).1).2.2.1
        have hR2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hF2.1).1).2.2.1
        funext i
        by_cases h0 : i.1 = 0
        · have hi : i = spineSlot (0 : Fin (m' + 2)) := Fin.ext (by simp only [spineSlot, Fin.val_zero, Fin.val_mk]; omega)
          rw [hi, hR1, hR2]
        · by_cases h1 : i.1 = 1
          · have hi : i = midSlot (0 : Fin (m' + 1)) := Fin.ext (by simp only [midSlot, Fin.val_zero, Fin.val_mk]; omega)
            rw [hi, hF1.2.1, hF2.2.1]
          · have hIdx : (⟨(⟨i.1 - 2, by have := i.2; omega⟩ : Fin (2 * m' + 1)).1 + 2, by have := i.2; omega⟩ : Fin (2 * (m' + 1) + 1)) = i :=
              Fin.ext (by dsimp; omega)
            have hT := congrFun hEq ⟨i.1 - 2, by have := i.2; omega⟩
            dsimp only [tailOf] at hT
            rwa [hIdx] at hT
      have hSub : (F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = u₀ ∧
            f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = z₁).image tailOf ⊆
          (geoRootedFamily R0 RB2 m' z₁).filter fun g => ∀ j ∈ P_tail, g (midSlot j) = ψ_tail j := by
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfF, _, hfz₁⟩
        rcases Finset.mem_filter.mp hfF with ⟨hfG, hfPin⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInjF, _, hB1F, hTripF⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, ?_⟩
        · intro i₁ i₂ hEq
          have h := congrArg Fin.val (hInjF hEq); dsimp at h; exact Fin.ext (by omega)
        · exact hfz₁
        · intro i₁ i₂ hne
          exact hB1F ⟨i₁.1 + 2, by omega⟩ ⟨i₂.1 + 2, by omega⟩ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
        · intro j
          have hS := hTripF j.succ
          have h1 : (⟨(spineSlot j.castSucc).1 + 2, by omega⟩ : Fin (2 * (m' + 1) + 1)) = spineSlot j.succ.castSucc :=
            Fin.ext (by dsimp [spineSlot]; omega)
          have h2 : (⟨(midSlot j).1 + 2, by omega⟩ : Fin (2 * (m' + 1) + 1)) = midSlot j.succ :=
            Fin.ext (by dsimp [midSlot]; omega)
          have h3 : (⟨(spineSlot j.succ).1 + 2, by omega⟩ : Fin (2 * (m' + 1) + 1)) = spineSlot j.succ.succ :=
            Fin.ext (by dsimp [spineSlot]; omega)
          dsimp only [tailOf]; rw [h1, h2, h3]; exact hS
        · intro j hj
          have h2 : (⟨(midSlot j).1 + 2, by omega⟩ : Fin (2 * (m' + 1) + 1)) = midSlot j.succ :=
            Fin.ext (by dsimp [midSlot]; omega)
          dsimp only [tailOf, ψ_tail]; rw [h2]; exact hfPin j.succ (Finset.mem_filter.mp hj).2
      have hCard : (F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = u₀ ∧
            f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = z₁).card ≤
          ((geoRootedFamily R0 RB2 m' z₁).filter fun g => ∀ j ∈ P_tail, g (midSlot j) = ψ_tail j).card := by
        rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
      exact le_trans (by exact_mod_cast hCard) (ih z₁ P_tail ψ_tail)
    -- Split on whether `0 ∈ P_pin`:
    by_cases hj0 : (0 : Fin (m' + 1)) ∈ P_pin
    · have hCardP : P_pin.card = P_tail.card + 1 := by
        have hEq : P_pin = insert (0 : Fin (m' + 1)) (P_tail.image Fin.succ) := by
          ext j; simp only [Finset.mem_insert, Finset.mem_image, P_tail, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact Fin.cases (fun _ => Or.inl rfl) (fun j' hj => Or.inr ⟨j', hj, rfl⟩) j
          · rintro (rfl | ⟨j', hj', rfl⟩); exact hj0; exact hj'
        rw [hEq, Finset.card_insert_of_notMem (by
          intro hIn; rcases Finset.mem_image.mp hIn with ⟨j', _, h0⟩; exact Fin.succ_ne_zero j' h0),
          Finset.card_image_of_injective _ (Fin.succ_injective _)]
      have hSubExp : m' + 1 - P_pin.card = m' - P_tail.card := by omega
      by_cases hEmp : F = ∅
      · rw [hEmp, Finset.card_empty, Nat.cast_zero]; positivity
      · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
        have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
        have hf00 : f₀ (midSlot (0 : Fin (m' + 1))) = ψ_mid 0 := (Finset.mem_filter.mp hf₀).2 0 hj0
        have hNe0 : v ≠ ψ_mid 0 := fun h => by
          have hE : f₀ (spineSlot (0 : Fin (m' + 2))) = f₀ (midSlot (0 : Fin (m' + 1))) := hG0.2.1.trans (h.trans hf00.symm)
          have := congrArg Fin.val (hG0.1 hE); simp only [spineSlot, midSlot, Fin.val_zero, Fin.val_mk] at this; omega
        have hZ1Ne : f₀ (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) ≠ v := fun h => by
          have hE : f₀ (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = f₀ (spineSlot (0 : Fin (m' + 2))) := h.trans hG0.2.1.symm
          have := congrArg Fin.val (hG0.1 hE); simp only [spineSlot, Fin.val_zero, Fin.val_mk, Fin.val_last] at this; omega
        have hHS0 : RB2 < rInfVec (primVec (((ψ_mid 0).1 : ℤ) - (v.1 : ℤ), ((ψ_mid 0).2 : ℤ) - (v.2 : ℤ))) := by
          have hT0 := hG0.2.2.2 0
          have hC := hT0.1; have hR := hT0.2
          have hSp0 : (0 : Fin (m' + 1)).castSucc = 0 := rfl
          have hSp1 : (0 : Fin (m' + 1)).succ = ⟨1, by omega⟩ := rfl
          rw [hSp0, hG0.2.1, hf00, hSp1] at hC
          rw [hSp0, hG0.2.1, hSp1] at hR
          have hEq := primVec_collinear_rInfVec_eq hNe0.symm hZ1Ne hC
          rw [hEq]; exact hR
        have hZ1Card : ((primLinePts v (ψ_mid 0)).card : ℝ) ≤ 3 * (n : ℝ) / (RB2 : ℝ) := by
          have hLine := card_primLinePts_le_of_rInf_gt hRB2 hNe0 hHS0
          have h1Le : (1 : ℝ) ≤ (n : ℝ) / (RB2 : ℝ) := (one_le_div hRB2Pos).mpr (by exact_mod_cast hRB2Le)
          linarith [show 2 * (n : ℝ) / (RB2 : ℝ) + (n : ℝ) / (RB2 : ℝ) = 3 * (n : ℝ) / (RB2 : ℝ) by ring]
        have hPart : (F.card : ℝ) ≤ ∑ z₁ ∈ primLinePts v (ψ_mid 0),
            ((F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = ψ_mid 0 ∧
              f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = z₁).card : ℝ) := by
          have hSub : F ⊆ (primLinePts v (ψ_mid 0)).biUnion (fun z₁ =>
              F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = ψ_mid 0 ∧
                f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = z₁) := by
            intro f hf
            have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
            have hf0 := (Finset.mem_filter.mp hf).2 0 hj0
            have hC := (hGf.2.2.2 0).1
            have hSp0 : (0 : Fin (m' + 1)).castSucc = 0 := rfl
            have hSp1 : (0 : Fin (m' + 1)).succ = ⟨1, by omega⟩ := rfl
            rw [hSp0, hGf.2.1, hf0, hSp1] at hC
            exact Finset.mem_biUnion.mpr ⟨f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩, Finset.mem_filter.mpr ⟨hf, hf0, rfl⟩⟩
          exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
        calc (F.card : ℝ)
            ≤ ∑ _z₁ ∈ primLinePts v (ψ_mid 0),
                (((3 * (n : ℝ) / (RB2 : ℝ)) ^ P_tail.card) *
                  ((24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (m' - P_tail.card))) :=
              le_trans hPart (Finset.sum_le_sum fun z₁ _ => hTailFib (ψ_mid 0) z₁)
          _ = ((primLinePts v (ψ_mid 0)).card : ℝ) *
                (((3 * (n : ℝ) / (RB2 : ℝ)) ^ P_tail.card) *
                  ((24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (m' - P_tail.card))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (3 * (n : ℝ) / (RB2 : ℝ)) *
                (((3 * (n : ℝ) / (RB2 : ℝ)) ^ P_tail.card) *
                  ((24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (m' - P_tail.card))) :=
              mul_le_mul_of_nonneg_right hZ1Card (by positivity)
          _ = ((3 * (n : ℝ) / (RB2 : ℝ)) ^ P_pin.card) *
                ((24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (m' + 1 - P_pin.card)) := by
              rw [hSubExp, hCardP, pow_succ]; ring
    · -- `0 ∉ P_pin`: `(u₀, z₁) ∈ band3CollinearPairs RB2 v univ univ` (`≤ 24 * n² * ln n`)!
      have hCardP : P_pin.card = P_tail.card := by
        have hEq : P_pin = P_tail.image Fin.succ := by
          ext j; simp only [Finset.mem_image, P_tail, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact Fin.cases (fun hj => False.elim (hj0 hj)) (fun j' hj => ⟨j', hj, rfl⟩) j
          · rintro ⟨j', hj', rfl⟩; exact hj'
        rw [hEq, Finset.card_image_of_injective _ (Fin.succ_injective _)]
      have hTailLe : P_tail.card ≤ m' := le_trans (Finset.card_le_univ _) (by simp)
      have hSubExp : m' + 1 - P_pin.card = (m' - P_tail.card) + 1 := by omega
      let Pairs := band3CollinearPairFinset RB2 v
      have hPairsCard : (Pairs.card : ℝ) ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) :=
        card_band3CollinearPairFinset_le hn3 hRB2 v
      have hPart : (F.card : ℝ) ≤ ∑ p ∈ Pairs,
          ((F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = p.1 ∧
            f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = p.2).card : ℝ) := by
        have hSub : F ⊆ Pairs.biUnion (fun p =>
            F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = p.1 ∧
              f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = p.2) := by
          intro f hf
          have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          have hT0 := hGf.2.2.2 0
          have hSp0 : (0 : Fin (m' + 1)).castSucc = 0 := rfl
          have hSp1 : (0 : Fin (m' + 1)).succ = ⟨1, by omega⟩ := rfl
          rw [hSp0, hGf.2.1, hSp1] at hT0
          have h10 : f (midSlot (0 : Fin (m' + 1))) ≠ v := fun h => by
            have := congrArg Fin.val (hGf.1 (h.trans hGf.2.1.symm)); simp only [midSlot, spineSlot, Fin.val_zero, Fin.val_mk] at this; omega
          have h20 : f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) ≠ v := fun h => by
            have := congrArg Fin.val (hGf.1 (h.trans hGf.2.1.symm)); simp only [spineSlot, Fin.val_zero, Fin.val_mk, Fin.val_last] at this; omega
          have h12 : f (midSlot (0 : Fin (m' + 1))) ≠ f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) := fun h => by
            have := congrArg Fin.val (hGf.1 h); simp only [midSlot, spineSlot, Fin.val_zero, Fin.val_mk] at this; omega
          refine Finset.mem_biUnion.mpr ⟨(f (midSlot (0 : Fin (m' + 1))), f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2)))),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              h10.symm, h20.symm, h12, hT0.1, ?_⟩,
            Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩
          have hEq := primVec_collinear_rInfVec_eq h10 h20 hT0.1
          rw [hEq]; exact hT0.2
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      calc (F.card : ℝ)
          ≤ ∑ _p ∈ Pairs,
              (((3 * (n : ℝ) / (RB2 : ℝ)) ^ P_tail.card) *
                ((24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (m' - P_tail.card))) :=
            le_trans hPart (Finset.sum_le_sum fun p _ => hTailFib p.1 p.2)
        _ = (Pairs.card : ℝ) *
              (((3 * (n : ℝ) / (RB2 : ℝ)) ^ P_tail.card) *
                ((24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (m' - P_tail.card))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) *
              (((3 * (n : ℝ) / (RB2 : ℝ)) ^ P_tail.card) *
                ((24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (m' - P_tail.card))) :=
            mul_le_mul_of_nonneg_right hPairsCard (by positivity)
        _ = ((3 * (n : ℝ) / (RB2 : ℝ)) ^ P_pin.card) *
              ((24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (m' + 1 - P_pin.card)) := by
            rw [hSubExp, hCardP, pow_succ]; ring

/-- Unpinned corollary: `|(stkGeoRealizationsRes r)| ≤ (24 * n² * ln n)^r.pathLen`! -/
theorem card_stkGeoRealizationsRes_le {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    (hRB2 : 1 ≤ RB2) (hRB2Le : RB2 ≤ n) {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) :
    ((stkGeoRealizationsRes (by omega : 0 < n) R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) ≤
      (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.pathLen := by
  have h1 := card_geoRooted_mid_pin_le (R0 := R0) hn3 hRB2 hRB2Le (r.len.1 + 1) r.root ∅ (fun _ => r.root)
  have hSub : stkGeoRealizationsRes (by omega : 0 < n) R0 M_dir RB2 hm D₀ M_stk r ⊆
      (geoRootedFamily R0 RB2 (r.len.1 + 1) r.root).filter fun f =>
        ∀ j ∈ (∅ : Finset (Fin (r.len.1 + 1))), f (midSlot j) = r.root := by
    intro f hf
    exact Finset.mem_filter.mpr ⟨stkGeoRealizationsRes_subset_geoRootedFamily _ _ _ _ hm _ _ r hf,
      fun _ hj => (Finset.notMem_empty _ hj).elim⟩
  simpa [StkResIdx.pathLen] using le_trans (by exact_mod_cast Finset.card_le_card hSub) h1

/-- Exact depth-1 midpoint-pinning bound on `StkResIdx` (retaining `1 / (m_micro * RB2)` on micro-subcells!):
    for `r.len.1 = 0` and fixed midpoint `x₀`, `|{f ∈ stkGeo r | f (midSlot 0) = x₀}| ≤ 2 n / (m_micro * RB2) + 1`
    when slot 2 is a micro-subcell, and `≤ 2 n / RB2 + 1` otherwise! -/
theorem card_stkGeoRealizationsRes_depth1_mid_pin_le {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (hRB2 : 0 < RB2) {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) (hLen0 : r.len.1 = 0) (x₀ : Fin n × Fin n) :
    (((stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
        f (midSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1))) = x₀).card : ℝ) ≤
      if (r.template.region ⟨2, by omega⟩).1.isRight then
        2 * (n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ)) + 1
      else 2 * (n : ℝ) / (RB2 : ℝ) + 1 := by
  set F := (stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
    f (midSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1))) = x₀
  by_cases hEmp : F = ∅
  · rw [hEmp, Finset.card_empty, Nat.cast_zero]; split_ifs <;> positivity
  · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
    have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
    have hf00 : f₀ (midSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1))) = x₀ := (Finset.mem_filter.mp hf₀).2
    have hNe : r.root ≠ x₀ := fun h => by
      have hE := hG0.2.1.trans (h.trans hf00.symm)
      have := congrArg Fin.val (hG0.1 hE); simp only [spineSlot, midSlot, Fin.val_zero, Fin.val_mk] at this; omega
    have hZNe : f₀ ⟨2, by omega⟩ ≠ r.root := fun h => by
      have hE := h.trans hG0.2.1.symm
      have := congrArg Fin.val (hG0.1 hE); simp only [spineSlot, Fin.val_zero, Fin.val_mk, Fin.val_last] at this; omega
    have hHS : RB2 < rInfVec (primVec ((x₀.1 : ℤ) - (r.root.1 : ℤ), (x₀.2 : ℤ) - (r.root.2 : ℤ))) := by
      have hT0 := hG0.2.2.2.2.1 ⟨0, by omega⟩
      have h0 : spineSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)).castSucc = spineSlot (0 : Fin (r.len.1 + 2)) := rfl
      have h2 : spineSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)).succ = ⟨2, by omega⟩ := Fin.ext rfl
      rw [h0, hG0.2.1, h2] at hT0
      rw [hf00] at hT0
      rw [primVec_collinear_rInfVec_eq hNe.symm hZNe hT0.1]
      exact hT0.2
    have hInj : Set.InjOn (fun f : Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n => f ⟨2, by omega⟩) (F : Set _) := by
      intro f₁ hf₁ f₂ hf₂ hEq
      have hR1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2.2.1
      have hR2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2.2.1
      have hM1 := (Finset.mem_filter.mp hf₁).2
      have hM2 := (Finset.mem_filter.mp hf₂).2
      funext i
      have hi : i.1 < 3 := by have := i.2; omega
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h0 | h1 | h2
      · have hiE : i = spineSlot (0 : Fin (r.len.1 + 2)) := Fin.ext h0; rw [hiE, hR1, hR2]
      · have hiE : i = midSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)) := Fin.ext h1; rw [hiE, hM1, hM2]
      · have hiE : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hiE]; exact hEq
    have hSub : F.image (fun f => f ⟨2, by omega⟩) ⊆
        primLinePts r.root x₀ ∩ band3RegionResPts hn R0 M_dir hm D₀ (r.template.region ⟨2, by omega⟩) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨f, hf, rfl⟩
      have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      have hMf := (Finset.mem_filter.mp hf).2
      have hT0 := (hGf.2.2.2.2.1 ⟨0, by omega⟩).1
      have h0 : spineSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)).castSucc = spineSlot (0 : Fin (r.len.1 + 2)) := rfl
      have h2 : spineSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)).succ = ⟨2, by omega⟩ := Fin.ext rfl
      rw [h0, hGf.2.1, hMf, h2] at hT0
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT0⟩,
        hGf.2.2.1 ⟨2, by omega⟩ (by simp)⟩
    have hC : F.card ≤ (primLinePts r.root x₀ ∩ band3RegionResPts hn R0 M_dir hm D₀ (r.template.region ⟨2, by omega⟩)).card := by
      rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
    exact le_trans (by exact_mod_cast hC)
      (card_primLinePts_inter_band3RegionResPts_le hn hm hRB2 hNe hHS _)

/-- Helper: any Band-1 line `l : PaperBand1LineIdx n R0` has `r_∞(l) ≤ R0`, so for any two points
    `p₁ ≠ p₂` on `l`, `bdyLineHeight (p₁, p₂) ≤ R0`, hence any point `a` with `R0 < bdyLineHeight (a, w)`
    for some `w ∈ l` is NOT on `l` (`¬ Collinear p₁ p₂ a`)! -/
lemma not_collinear_band1Line_of_rInf_gt {n R0 : ℕ}
    (l : PaperBand1LineIdx n R0) {p₁ p₂ a w : Fin n × Fin n}
    (hp : p₁ ≠ p₂)
    (hp1 : p₁ ∈ latticeLinePts l.dir l.toLatticeIntercept)
    (hp2 : p₂ ∈ latticeLinePts l.dir l.toLatticeIntercept)
    (hw : w ∈ latticeLinePts l.dir l.toLatticeIntercept)
    (hGt : R0 < bdyLineHeight (a, w)) :
    ¬ Collinear (Process.toZ p₁) (Process.toZ p₂) (Process.toZ a) := by
  intro hCol
  -- Since `p₁, p₂, w` all lie on `l` (`det2 l.dir (x - p₁) = 0`), `a` also lies on `l`!
  have hd1 := (Finset.mem_filter.mp hp1).2
  have hd2 := (Finset.mem_filter.mp hp2).2
  have hdw := (Finset.mem_filter.mp hw).2
  have hDirEq : ∀ x y : Fin n × Fin n, x ≠ y →
      x ∈ latticeLinePts l.dir l.toLatticeIntercept → y ∈ latticeLinePts l.dir l.toLatticeIntercept →
      bdyLineHeight (x, y) = rInfVec l.dir := fun x y hxy hx hy => by
    have hdx := (Finset.mem_filter.mp hx).2
    have hdy := (Finset.mem_filter.mp hy).2
    have hDet0 : det2 l.dir (((y.1 : ℤ) - (x.1 : ℤ)), ((y.2 : ℤ) - (x.2 : ℤ))) = 0 := by
      unfold det2; dsimp only at hdx hdy ⊢; linarith
    have hDirNe : l.dir ≠ (0, 0) := l.dir_ne_zero
    have hVecNe : (((y.1 : ℤ) - (x.1 : ℤ)), ((y.2 : ℤ) - (x.2 : ℤ))) ≠ (0, 0) := by
      intro h0; apply hxy
      exact Prod.ext (Fin.ext (by have := congrArg Prod.fst h0; omega))
        (Fin.ext (by have := congrArg Prod.snd h0; omega))
    have hPrimDir : primVec l.dir = l.dir := by
      have hG : gcdVec l.dir = 1 := paperBand1Dir_isPrimitiveVec l.dirIdx
      have hM := mul_primVec_eq l.dir
      rw [hG] at hM; simpa using hM
    unfold bdyLineHeight Process.toZ; dsimp only
    rw [← primVec_rInf_eq_of_det2_zero hDirNe hVecNe hDet0, hPrimDir]
  have haw : a ≠ w := by
    intro hEq; subst hEq
    have h0 : bdyLineHeight (a, a) = 0 := by unfold bdyLineHeight Process.toZ primVec rInfVec; simp
    omega
  have haOnL : a ∈ latticeLinePts l.dir l.toLatticeIntercept := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
    unfold Collinear Process.toZ at hCol
    have hDirNe : l.dir.1 ≠ 0 ∨ l.dir.2 ≠ 0 := by
      by_contra h0; push Not at h0
      exact l.dir_ne_zero (Prod.ext h0.1 h0.2)
    have hpDiff : (p₂.1 : ℤ) - (p₁.1 : ℤ) ≠ 0 ∨ (p₂.2 : ℤ) - (p₁.2 : ℤ) ≠ 0 := by
      by_contra h0; push Not at h0; apply hp
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    -- From `hd1, hd2`: `d.1 * (p2.2 - p1.2) = d.2 * (p2.1 - p1.1)`.
    -- From `hCol`: `(p2.1 - p1.1) * (a.2 - p1.2) = (p2.2 - p1.2) * (a.1 - p1.1)`.
    have hD : l.dir.1 * ((p₂.2 : ℤ) - (p₁.2 : ℤ)) = l.dir.2 * ((p₂.1 : ℤ) - (p₁.1 : ℤ)) := by linarith
    rcases hpDiff with hpx | hpy
    · have hMul : ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * (l.dir.1 * (a.2 : ℤ) - l.dir.2 * (a.1 : ℤ) - l.toLatticeIntercept) = 0 := by
        calc ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * (l.dir.1 * (a.2 : ℤ) - l.dir.2 * (a.1 : ℤ) - l.toLatticeIntercept)
            = ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * (l.dir.1 * ((a.2 : ℤ) - (p₁.2 : ℤ)) - l.dir.2 * ((a.1 : ℤ) - (p₁.1 : ℤ))) := by
                rw [← hd1]; ring
          _ = l.dir.1 * (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((a.2 : ℤ) - (p₁.2 : ℤ))) -
                (l.dir.2 * ((p₂.1 : ℤ) - (p₁.1 : ℤ))) * ((a.1 : ℤ) - (p₁.1 : ℤ)) := by ring
          _ = l.dir.1 * (((p₂.2 : ℤ) - (p₁.2 : ℤ)) * ((a.1 : ℤ) - (p₁.1 : ℤ))) -
                (l.dir.1 * ((p₂.2 : ℤ) - (p₁.2 : ℤ))) * ((a.1 : ℤ) - (p₁.1 : ℤ)) := by
                rw [← hD, hCol]
          _ = 0 := by ring
      linarith [(mul_eq_zero.mp hMul).resolve_left hpx]
    · have hMul : ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * (l.dir.1 * (a.2 : ℤ) - l.dir.2 * (a.1 : ℤ) - l.toLatticeIntercept) = 0 := by
        calc ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * (l.dir.1 * (a.2 : ℤ) - l.dir.2 * (a.1 : ℤ) - l.toLatticeIntercept)
            = ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * (l.dir.1 * ((a.2 : ℤ) - (p₁.2 : ℤ)) - l.dir.2 * ((a.1 : ℤ) - (p₁.1 : ℤ))) := by
                rw [← hd1]; ring
          _ = (l.dir.1 * ((p₂.2 : ℤ) - (p₁.2 : ℤ))) * ((a.2 : ℤ) - (p₁.2 : ℤ)) -
                l.dir.2 * (((p₂.2 : ℤ) - (p₁.2 : ℤ)) * ((a.1 : ℤ) - (p₁.1 : ℤ))) := by ring
          _ = (l.dir.2 * ((p₂.1 : ℤ) - (p₁.1 : ℤ))) * ((a.2 : ℤ) - (p₁.2 : ℤ)) -
                l.dir.2 * (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((a.2 : ℤ) - (p₁.2 : ℤ))) := by
                rw [hD, ← hCol]
          _ = 0 := by ring
      linarith [(mul_eq_zero.mp hMul).resolve_left hpy]
  have hH := hDirEq a w haw haOnL hw
  have hLeR0 : rInfVec l.dir ≤ R0 := paperBand1Dir_rInfVec_le l.dirIdx
  omega

/-- Single-triple cone bound onto a Band-1 line `l : PaperBand1LineIdx n R0` from fixed root `a`:
    `|(pairs (u, z) with Collinear a u z, RB2 < r_∞(a, z), R0 < r_∞(a, w), w ∈ {u, z} on l)| ≤ 35 * n * τ_max * ln n`! -/
lemma card_band3Pairs_hitting_band1Line_le {n R0 RB2 : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2)
    (l : PaperBand1LineIdx n R0) (a : Fin n × Fin n) (isSecond : Bool) :
    let L := latticeLinePts l.dir l.toLatticeIntercept
    let Pairs := ((Finset.univ : Finset (Fin n × Fin n)) ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter fun p =>
      p.1 ≠ a ∧ p.2 ≠ a ∧ p.1 ≠ p.2 ∧
      Collinear (Process.toZ a) (Process.toZ p.1) (Process.toZ p.2) ∧
      RB2 < bdyLineHeight (a, p.2) ∧
      R0 < bdyLineHeight (a, if isSecond then p.2 else p.1) ∧
      (if isSecond then p.2 else p.1) ∈ L
    (Pairs.card : ℝ) ≤ 35 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by
  intro L Pairs
  have hn1 : 1 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hTauGe1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := by
    have hDiv1 : 1 ≤ (1 : ℕ).divisors.card := by simp
    exact_mod_cast le_trans hDiv1 (divisors_card_le_tauMax (by omega) (by nlinarith : 1 ≤ 4 * n ^ 2))
  let wOn : (Fin n × Fin n) × (Fin n × Fin n) → Fin n × Fin n := fun p => if isSecond then p.2 else p.1
  let wOff : (Fin n × Fin n) × (Fin n × Fin n) → Fin n × Fin n := fun p => if isSecond then p.1 else p.2
  by_cases hL2 : 2 ≤ L.card
  · obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
    have hEr : 0 < (L.erase p₁).card := by rw [Finset.card_erase_of_mem hp₁]; omega
    obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp hEr
    have hp12 : p₁ ≠ p₂ := (Finset.ne_of_mem_erase hp₂).symm
    have hp₂L : p₂ ∈ L := Finset.mem_of_mem_erase hp₂
    by_cases hEmp : Pairs = ∅
    · rw [hEmp, Finset.card_empty, Nat.cast_zero]; positivity
    · obtain ⟨q₀, hq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
      have hqP := (Finset.mem_filter.mp hq₀).2
      have hNotCol : ¬ Collinear (Process.toZ p₁) (Process.toZ p₂) (Process.toZ a) :=
        not_collinear_band1Line_of_rInf_gt l hp12 hp₁ hp₂L hqP.2.2.2.2.2.2 hqP.2.2.2.2.2.1
      have hLSub : L ⊆ primLinePts p₁ p₂ := by
        intro w hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂L).2
        have hw' := (Finset.mem_filter.mp hw).2
        unfold Collinear Process.toZ; dsimp only
        have hD1 : l.dir.1 * ((p₂.2 : ℤ) - (p₁.2 : ℤ)) = l.dir.2 * ((p₂.1 : ℤ) - (p₁.1 : ℤ)) := by linarith
        have hDw : l.dir.1 * ((w.2 : ℤ) - (p₁.2 : ℤ)) = l.dir.2 * ((w.1 : ℤ) - (p₁.1 : ℤ)) := by linarith
        have hDirNe : l.dir.1 ≠ 0 ∨ l.dir.2 ≠ 0 := by
          by_contra h0; push Not at h0; exact l.dir_ne_zero (Prod.ext h0.1 h0.2)
        rcases hDirNe with hd1 | hd2
        · have hMul : l.dir.1 * (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((w.2 : ℤ) - (p₁.2 : ℤ)) -
              ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * ((w.1 : ℤ) - (p₁.1 : ℤ))) = 0 := by
            calc _ = ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * (l.dir.1 * ((w.2 : ℤ) - (p₁.2 : ℤ))) -
                  (l.dir.1 * ((p₂.2 : ℤ) - (p₁.2 : ℤ))) * ((w.1 : ℤ) - (p₁.1 : ℤ)) := by ring
              _ = ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * (l.dir.2 * ((w.1 : ℤ) - (p₁.1 : ℤ))) -
                  (l.dir.2 * ((p₂.1 : ℤ) - (p₁.1 : ℤ))) * ((w.1 : ℤ) - (p₁.1 : ℤ)) := by rw [hDw, hD1]
              _ = 0 := by ring
          exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hd1)
        · have hMul : l.dir.2 * (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((w.2 : ℤ) - (p₁.2 : ℤ)) -
              ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * ((w.1 : ℤ) - (p₁.1 : ℤ))) = 0 := by
            calc _ = (l.dir.2 * ((p₂.1 : ℤ) - (p₁.1 : ℤ))) * ((w.2 : ℤ) - (p₁.2 : ℤ)) -
                  ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * (l.dir.2 * ((w.1 : ℤ) - (p₁.1 : ℤ))) := by ring
              _ = (l.dir.1 * ((p₂.2 : ℤ) - (p₁.2 : ℤ))) * ((w.2 : ℤ) - (p₁.2 : ℤ)) -
                  ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * (l.dir.1 * ((w.2 : ℤ) - (p₁.2 : ℤ))) := by rw [← hD1, ← hDw]
              _ = 0 := by ring
          exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hd2)
      let S_cone := (primLinePts p₁ p₂).filter fun w₀ =>
        RB2 < rInfVec (primVec ((w₀.1 : ℤ) - (a.1 : ℤ), (w₀.2 : ℤ) - (a.2 : ℤ)))
      have hCardLe : (Pairs.card : ℝ) ≤ ∑ w₀ ∈ S_cone, (((primLinePts a w₀).filter fun w₁ => w₁ ≠ a).card : ℝ) := by
        have hPart : Pairs.card ≤ ∑ w₀ ∈ S_cone, (Pairs.filter fun p => wOn p = w₀).card := by
          have hSub : Pairs ⊆ S_cone.biUnion (fun w₀ => Pairs.filter fun p => wOn p = w₀) := by
            intro p hp
            have hP := (Finset.mem_filter.mp hp).2
            have hW0L : wOn p ∈ primLinePts p₁ p₂ := hLSub hP.2.2.2.2.2.2
            have hHS : RB2 < rInfVec (primVec (((wOn p).1 : ℤ) - (a.1 : ℤ), ((wOn p).2 : ℤ) - (a.2 : ℤ))) := by
              cases isSecond
              · simp only [wOn, Bool.false_eq_true, ↓reduceIte]
                rw [primVec_collinear_rInfVec_eq hP.1 hP.2.1 hP.2.2.2.1]
                exact hP.2.2.2.2.1
              · exact hP.2.2.2.2.1
            exact Finset.mem_biUnion.mpr ⟨wOn p, Finset.mem_filter.mpr ⟨hW0L, hHS⟩, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
          exact le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
        have hFib : ∀ w₀ ∈ S_cone, (Pairs.filter fun p => wOn p = w₀).card ≤
            ((primLinePts a w₀).filter fun w₁ => w₁ ≠ a).card := fun w₀ _ => by
          have hInj : Set.InjOn wOff ((Pairs.filter fun p => wOn p = w₀) : Set _) := by
            intro p₁' hp₁' p₂' hp₂' hEq
            have h1 := (Finset.mem_filter.mp hp₁').2
            have h2 := (Finset.mem_filter.mp hp₂').2
            cases isSecond <;> dsimp only [wOn, wOff] at h1 h2 hEq
            · exact Prod.ext (h1.trans h2.symm) hEq
            · exact Prod.ext hEq (h1.trans h2.symm)
          have hImg : (Pairs.filter fun p => wOn p = w₀).image wOff ⊆ (primLinePts a w₀).filter fun w₁ => w₁ ≠ a := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
            have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hEqW := (Finset.mem_filter.mp hp).2
            cases isSecond
            · dsimp only [wOn, wOff] at hEqW ⊢
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEqW ▸ hP.2.2.2.1⟩, hP.2.1⟩
            · dsimp only [wOn, wOff] at hEqW ⊢
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hEqW ▸ (collinear_symm_123 hP.2.2.2.1).2.1⟩, hP.1⟩
          rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hImg
        exact_mod_cast le_trans hPart (Finset.sum_le_sum hFib)
      have hCone := card_cone_pairs_le hn1 hRB2 hp12 hNotCol
      have hEucGe1 : (1 : ℝ) ≤ rEuclid (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))) := by
        have hDiff : ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) ≠ (0, 0) := fun h0 => hp12
          (Prod.ext (Fin.ext (by have := congrArg Prod.fst h0; omega)) (Fin.ext (by have := congrArg Prod.snd h0; omega)))
        have hPrim := isPrimitiveVec_primVec hDiff
        have hr1 : 1 ≤ rInfVec (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))) := by
          unfold rInfVec; by_contra h0; push Not at h0
          have h1 : (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))).1.natAbs = 0 := by omega
          have h2 : (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))).2.natAbs = 0 := by omega
          unfold IsPrimitiveVec at hPrim; rw [h1, h2] at hPrim; simp at hPrim
        exact le_trans (by exact_mod_cast hr1) (rInfVec_le_rEuclid _)
      have hBr : 1 / (RB2 : ℝ) + (4 * Real.log (n : ℝ) + 6) /
          rEuclid (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))) ≤ 11 * Real.log (n : ℝ) := by
        have h1 : 1 / (RB2 : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hRB2) hRB2Pos.le
        have h2 : (4 * Real.log (n : ℝ) + 6) /
            rEuclid (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))) ≤ 4 * Real.log (n : ℝ) + 6 :=
          div_le_self (by linarith) hEucGe1
        linarith
      calc (Pairs.card : ℝ)
          ≤ 3 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) *
              (1 / (RB2 : ℝ) + (4 * Real.log (n : ℝ) + 6) /
                rEuclid (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)))) := le_trans hCardLe hCone
        _ ≤ 3 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * (11 * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hBr (by positivity)
        _ ≤ 35 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by
              have hPos : 0 ≤ (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by positivity
              nlinarith
  · -- `L.card ≤ 1`: at most 1 choice for `wOn p`, and `≤ 3 * n` choices for `wOff p ∈ primLinePts a w₀`!
    by_cases hEmp : Pairs = ∅
    · rw [hEmp, Finset.card_empty, Nat.cast_zero]; positivity
    · obtain ⟨q₀, hq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
      set w₀ := wOn q₀
      have hw₀L : w₀ ∈ L := (Finset.mem_filter.mp hq₀).2.2.2.2.2.2.2
      have hUniq : ∀ p ∈ Pairs, wOn p = w₀ := fun p hp => by
        have hwL : wOn p ∈ L := (Finset.mem_filter.mp hp).2.2.2.2.2.2.2
        exact Finset.card_le_one.mp (by omega : L.card ≤ 1) (wOn p) hwL w₀ hw₀L
      have hNeA : a ≠ w₀ := by
        have hP := (Finset.mem_filter.mp hq₀).2
        cases isSecond
        · exact hP.1.symm
        · exact hP.2.1.symm
      have hHS : RB2 < rInfVec (primVec ((w₀.1 : ℤ) - (a.1 : ℤ), (w₀.2 : ℤ) - (a.2 : ℤ))) := by
        have hP := (Finset.mem_filter.mp hq₀).2
        cases isSecond
        · simp only [w₀, wOn, Bool.false_eq_true, ↓reduceIte]
          rw [primVec_collinear_rInfVec_eq hP.1 hP.2.1 hP.2.2.2.1]
          exact hP.2.2.2.2.1
        · exact hP.2.2.2.2.1
      have hInj : Set.InjOn wOff (Pairs : Set _) := fun p₁' hp₁' p₂' hp₂' hEq => by
        have h1 := hUniq p₁' hp₁'; have h2 := hUniq p₂' hp₂'
        cases isSecond <;> dsimp only [wOn, wOff] at h1 h2 hEq
        · exact Prod.ext (h1.trans h2.symm) hEq
        · exact Prod.ext hEq (h1.trans h2.symm)
      have hImg : Pairs.image wOff ⊆ primLinePts a w₀ := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
        have hP := (Finset.mem_filter.mp hp).2
        have hEqW := hUniq p hp
        cases isSecond
        · dsimp only [wOn, wOff] at hEqW ⊢
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEqW ▸ hP.2.2.2.1⟩
        · dsimp only [wOn, wOff] at hEqW ⊢
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEqW ▸ (collinear_symm_123 hP.2.2.2.1).2.1⟩
      have hCard : (Pairs.card : ℝ) ≤ 2 * (n : ℝ) / (RB2 : ℝ) + 1 := by
        have hC : Pairs.card ≤ (primLinePts a w₀).card := by
          rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hImg
        exact le_trans (by exact_mod_cast hC) (card_primLinePts_le_of_rInf_gt hRB2 hNeA hHS)
      have h2n : 2 * (n : ℝ) / (RB2 : ℝ) ≤ 2 * (n : ℝ) := by
        rw [div_le_iff₀ hRB2Pos]; have : (1 : ℝ) ≤ (RB2 : ℝ) := (by exact_mod_cast hRB2); nlinarith
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h3n : 3 * (n : ℝ) ≤ 35 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by
        have : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by nlinarith
        nlinarith
      linarith

/-- **STATIC ROOTED-CHAIN BAND-1 LINE PINNING (`card_geoRooted_band1_pin_le`)**:
    Pinning ANY non-root slot `i*` (`i*.1 ≠ 0`) of a rooted `m`-triple chain (`m ≥ 1`) to a
    Band-1 line `l : PaperBand1LineIdx n R0` yields at most
    `35 * n * τ_max(4 n²) * ln n * (24 * n² * ln n)^(m - 1)` realizations! -/
theorem card_geoRooted_band1_pin_le {n R0 RB2 : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2Le : RB2 ≤ n) :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ (v : Fin n × Fin n) (iStar : Fin (2 * m + 1)), iStar.1 ≠ 0 →
        ∀ (l : PaperBand1LineIdx n R0),
          (((geoRootedFamily R0 RB2 m v).filter fun f =>
              f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
            35 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) *
              ((24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (m - 1)) := by
  have hn1 : 1 ≤ n := by omega
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m' ih =>
    intro _ v iStar hi0 l
    set F := (geoRootedFamily R0 RB2 (m' + 1) v).filter fun f => f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept
    by_cases hHit0 : iStar.1 ≤ 2
    · -- `iStar` is in triple `0` (`iStar.1 = 1` or `2`): apply `card_band3Pairs_hitting_band1Line_le`, then unpinned tail!
      let isSec : Bool := decide (iStar.1 = 2)
      let Pairs := ((Finset.univ : Finset (Fin n × Fin n)) ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter fun p =>
        p.1 ≠ v ∧ p.2 ≠ v ∧ p.1 ≠ p.2 ∧
        Collinear (Process.toZ v) (Process.toZ p.1) (Process.toZ p.2) ∧
        RB2 < bdyLineHeight (v, p.2) ∧
        R0 < bdyLineHeight (v, if isSec then p.2 else p.1) ∧
        (if isSec then p.2 else p.1) ∈ latticeLinePts l.dir l.toLatticeIntercept
      have hPairsBd := card_band3Pairs_hitting_band1Line_le hn3 hRB2 l v isSec
      have hPart : (F.card : ℝ) ≤ ∑ p ∈ Pairs,
          ((F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = p.1 ∧
            f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = p.2).card : ℝ) := by
        have hSub : F ⊆ Pairs.biUnion (fun p =>
            F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = p.1 ∧
              f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = p.2) := by
          intro f hf
          have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          have hOnL := (Finset.mem_filter.mp hf).2
          have hT0 := hGf.2.2.2 0
          have hSp0 : (0 : Fin (m' + 1)).castSucc = 0 := rfl
          have hSp1 : (0 : Fin (m' + 1)).succ = ⟨1, by omega⟩ := rfl
          rw [hSp0, hGf.2.1, hSp1] at hT0
          have h10 : f (midSlot (0 : Fin (m' + 1))) ≠ v := fun h => by
            have := congrArg Fin.val (hGf.1 (h.trans hGf.2.1.symm)); simp only [midSlot, spineSlot, Fin.val_zero, Fin.val_mk] at this; omega
          have h20 : f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) ≠ v := fun h => by
            have := congrArg Fin.val (hGf.1 (h.trans hGf.2.1.symm)); simp only [spineSlot, Fin.val_zero, Fin.val_mk, Fin.val_last] at this; omega
          have h12 : f (midSlot (0 : Fin (m' + 1))) ≠ f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) := fun h => by
            have := congrArg Fin.val (hGf.1 h); simp only [midSlot, spineSlot, Fin.val_zero, Fin.val_mk] at this; omega
          have hEqI : (if isSec then f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) else f (midSlot (0 : Fin (m' + 1)))) = f iStar := by
            dsimp only [isSec]; rcases (by omega : iStar.1 = 1 ∨ iStar.1 = 2) with h1 | h2
            · simp [h1]; congr 1; exact Fin.ext (by change 1 = iStar.1; omega)
            · simp [h2]; congr 1; exact Fin.ext (by change 2 = iStar.1; omega)
          have hB1 : R0 < bdyLineHeight (v, f iStar) := by
            rw [← hGf.2.1]
            exact hGf.2.2.1 (spineSlot (0 : Fin (m' + 2))) iStar (fun h => hi0 (by have := congrArg Fin.val h; simp only [spineSlot, Fin.val_zero, Fin.val_mk, Fin.val_last] at this; omega))
          refine Finset.mem_biUnion.mpr ⟨(f (midSlot (0 : Fin (m' + 1))), f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2)))),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              h10, h20, h12, hT0.1, hT0.2, hEqI ▸ hB1, hEqI ▸ hOnL⟩,
            Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hTailFib : ∀ (u₀ z₁ : Fin n × Fin n),
          ((F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = u₀ ∧
            f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = z₁).card : ℝ) ≤
          (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ m' := fun u₀ z₁ => by
        let tailOf : (Fin (2 * (m' + 1) + 1) → Fin n × Fin n) → (Fin (2 * m' + 1) → Fin n × Fin n) :=
          fun f i => f ⟨i.1 + 2, by have := i.2; omega⟩
        have hInj : Set.InjOn tailOf ((F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = u₀ ∧
            f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = z₁) : Set _) := by
          intro f₁ hf₁ f₂ hf₂ hEq
          have hF1 := Finset.mem_filter.mp hf₁; have hF2 := Finset.mem_filter.mp hf₂
          have hR1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hF1.1).1).2.2.1
          have hR2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hF2.1).1).2.2.1
          funext i
          by_cases h0 : i.1 = 0
          · have hi : i = spineSlot (0 : Fin (m' + 2)) := Fin.ext (by simp only [spineSlot, Fin.val_zero, Fin.val_mk]; omega); rw [hi, hR1, hR2]
          · by_cases h1 : i.1 = 1
            · have hi : i = midSlot (0 : Fin (m' + 1)) := Fin.ext (by simp only [midSlot, Fin.val_zero, Fin.val_mk]; omega); rw [hi, hF1.2.1, hF2.2.1]
            · have hIdx : (⟨(⟨i.1 - 2, by have := i.2; omega⟩ : Fin (2 * m' + 1)).1 + 2, by have := i.2; omega⟩ : Fin (2 * (m' + 1) + 1)) = i :=
                Fin.ext (by dsimp; omega)
              have hT := congrFun hEq ⟨i.1 - 2, by have := i.2; omega⟩
              dsimp only [tailOf] at hT; rwa [hIdx] at hT
        have hSub : (F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = u₀ ∧
              f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = z₁).image tailOf ⊆
            (geoRootedFamily R0 RB2 m' z₁).filter fun g => ∀ j ∈ (∅ : Finset (Fin m')), g (midSlot j) = z₁ := by
          intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
          rcases Finset.mem_filter.mp hf with ⟨hfF, _, hfz₁⟩
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2 with ⟨hInjF, _, hB1F, hTripF⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hfz₁, ?_, ?_⟩,
            fun _ hj => (Finset.notMem_empty _ hj).elim⟩
          · intro i₁ i₂ hEq; have := congrArg Fin.val (hInjF hEq); dsimp at this; exact Fin.ext (by omega)
          · intro i₁ i₂ hne; exact hB1F ⟨i₁.1 + 2, by omega⟩ ⟨i₂.1 + 2, by omega⟩
              (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
          · intro j
            have hS := hTripF j.succ
            have h1 : (⟨(spineSlot j.castSucc).1 + 2, by omega⟩ : Fin (2 * (m' + 1) + 1)) = spineSlot j.succ.castSucc :=
              Fin.ext (by dsimp [spineSlot]; omega)
            have h2 : (⟨(midSlot j).1 + 2, by omega⟩ : Fin (2 * (m' + 1) + 1)) = midSlot j.succ :=
              Fin.ext (by dsimp [midSlot]; omega)
            have h3 : (⟨(spineSlot j.succ).1 + 2, by omega⟩ : Fin (2 * (m' + 1) + 1)) = spineSlot j.succ.succ :=
              Fin.ext (by dsimp [spineSlot]; omega)
            dsimp only [tailOf]; rw [h1, h2, h3]; exact hS
        have hC := card_geoRooted_mid_pin_le (R0 := R0) hn3 hRB2 hRB2Le m' z₁ ∅ (fun _ => z₁)
        have hCard : (F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = u₀ ∧
              f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = z₁).card ≤
            ((geoRootedFamily R0 RB2 m' z₁).filter fun g => ∀ j ∈ (∅ : Finset (Fin m')), g (midSlot j) = z₁).card := by
          rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
        simpa using le_trans (by exact_mod_cast hCard) hC
      calc (F.card : ℝ)
          ≤ ∑ _p ∈ Pairs, (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ m' :=
            le_trans hPart (Finset.sum_le_sum fun p _ => hTailFib p.1 p.2)
        _ = (Pairs.card : ℝ) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ m' := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (35 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ)) *
              (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ m' :=
            mul_le_mul_of_nonneg_right hPairsBd (by positivity)
        _ = _ := by simp
    · -- `iStar.1 ≥ 3` (`m' ≥ 1`): peel triple `0` (`≤ 24 * n² * ln n`) and apply IH to `(m', z₁, iStar - 2)`!
      have hm'1 : 1 ≤ m' := by have := iStar.2; omega
      let iTail : Fin (2 * m' + 1) := ⟨iStar.1 - 2, by have := iStar.2; omega⟩
      have hiTail0 : iTail.1 ≠ 0 := by dsimp only [iTail]; omega
      let Pairs := band3CollinearPairFinset RB2 v
      have hPairsBd : (Pairs.card : ℝ) ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) :=
        card_band3CollinearPairFinset_le hn3 hRB2 v
      have hPart : (F.card : ℝ) ≤ ∑ p ∈ Pairs,
          ((F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = p.1 ∧
            f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = p.2).card : ℝ) := by
        have hSub : F ⊆ Pairs.biUnion (fun p =>
            F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = p.1 ∧
              f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = p.2) := by
          intro f hf
          have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          have hT0 := hGf.2.2.2 0
          have hSp0 : (0 : Fin (m' + 1)).castSucc = 0 := rfl
          have hSp1 : (0 : Fin (m' + 1)).succ = ⟨1, by omega⟩ := rfl
          rw [hSp0, hGf.2.1, hSp1] at hT0
          have h10 : f (midSlot (0 : Fin (m' + 1))) ≠ v := fun h => by
            have := congrArg Fin.val (hGf.1 (h.trans hGf.2.1.symm)); simp only [midSlot, spineSlot, Fin.val_zero, Fin.val_mk] at this; omega
          have h20 : f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) ≠ v := fun h => by
            have := congrArg Fin.val (hGf.1 (h.trans hGf.2.1.symm)); simp only [spineSlot, Fin.val_zero, Fin.val_mk, Fin.val_last] at this; omega
          have h12 : f (midSlot (0 : Fin (m' + 1))) ≠ f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) := fun h => by
            have := congrArg Fin.val (hGf.1 h); simp only [midSlot, spineSlot, Fin.val_zero, Fin.val_mk] at this; omega
          refine Finset.mem_biUnion.mpr ⟨(f (midSlot (0 : Fin (m' + 1))), f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2)))),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              h10.symm, h20.symm, h12, hT0.1, ?_⟩,
            Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩
          rw [primVec_collinear_rInfVec_eq h10 h20 hT0.1]; exact hT0.2
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hTailFib : ∀ (u₀ z₁ : Fin n × Fin n),
          ((F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = u₀ ∧
            f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = z₁).card : ℝ) ≤
          35 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) *
            ((24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (m' - 1)) := fun u₀ z₁ => by
        let tailOf : (Fin (2 * (m' + 1) + 1) → Fin n × Fin n) → (Fin (2 * m' + 1) → Fin n × Fin n) :=
          fun f i => f ⟨i.1 + 2, by have := i.2; omega⟩
        have hInj : Set.InjOn tailOf ((F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = u₀ ∧
            f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = z₁) : Set _) := by
          intro f₁ hf₁ f₂ hf₂ hEq
          have hF1 := Finset.mem_filter.mp hf₁; have hF2 := Finset.mem_filter.mp hf₂
          have hR1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hF1.1).1).2.2.1
          have hR2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hF2.1).1).2.2.1
          funext i
          by_cases h0 : i.1 = 0
          · have hi : i = spineSlot (0 : Fin (m' + 2)) := Fin.ext (by simp only [spineSlot, Fin.val_zero, Fin.val_mk]; omega); rw [hi, hR1, hR2]
          · by_cases h1 : i.1 = 1
            · have hi : i = midSlot (0 : Fin (m' + 1)) := Fin.ext (by simp only [midSlot, Fin.val_zero, Fin.val_mk]; omega); rw [hi, hF1.2.1, hF2.2.1]
            · have hIdx : (⟨(⟨i.1 - 2, by have := i.2; omega⟩ : Fin (2 * m' + 1)).1 + 2, by have := i.2; omega⟩ : Fin (2 * (m' + 1) + 1)) = i :=
                Fin.ext (by dsimp; omega)
              have hT := congrFun hEq ⟨i.1 - 2, by have := i.2; omega⟩
              dsimp only [tailOf] at hT; rwa [hIdx] at hT
        have hSub : (F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = u₀ ∧
              f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = z₁).image tailOf ⊆
            (geoRootedFamily R0 RB2 m' z₁).filter fun g => g iTail ∈ latticeLinePts l.dir l.toLatticeIntercept := by
          intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
          rcases Finset.mem_filter.mp hf with ⟨hfF, _, hfz₁⟩
          rcases Finset.mem_filter.mp hfF with ⟨hfG, hfOnL⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInjF, _, hB1F, hTripF⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hfz₁, ?_, ?_⟩, ?_⟩
          · intro i₁ i₂ hEq; have := congrArg Fin.val (hInjF hEq); dsimp at this; exact Fin.ext (by omega)
          · intro i₁ i₂ hne; exact hB1F ⟨i₁.1 + 2, by omega⟩ ⟨i₂.1 + 2, by omega⟩
              (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
          · intro j
            have hS := hTripF j.succ
            have h1 : (⟨(spineSlot j.castSucc).1 + 2, by omega⟩ : Fin (2 * (m' + 1) + 1)) = spineSlot j.succ.castSucc :=
              Fin.ext (by dsimp [spineSlot]; omega)
            have h2 : (⟨(midSlot j).1 + 2, by omega⟩ : Fin (2 * (m' + 1) + 1)) = midSlot j.succ :=
              Fin.ext (by dsimp [midSlot]; omega)
            have h3 : (⟨(spineSlot j.succ).1 + 2, by omega⟩ : Fin (2 * (m' + 1) + 1)) = spineSlot j.succ.succ :=
              Fin.ext (by dsimp [spineSlot]; omega)
            dsimp only [tailOf]; rw [h1, h2, h3]; exact hS
          · have hIdx : (⟨iTail.1 + 2, by omega⟩ : Fin (2 * (m' + 1) + 1)) = iStar := Fin.ext (by dsimp [iTail]; omega)
            dsimp only [tailOf]; rw [hIdx]; exact hfOnL
        have hCard : (F.filter fun f => f (midSlot (0 : Fin (m' + 1))) = u₀ ∧
              f (spineSlot (⟨1, by omega⟩ : Fin (m' + 2))) = z₁).card ≤
            ((geoRootedFamily R0 RB2 m' z₁).filter fun g => g iTail ∈ latticeLinePts l.dir l.toLatticeIntercept).card := by
          rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
        exact le_trans (by exact_mod_cast hCard) (ih hm'1 z₁ iTail hiTail0 l)
      have hPow : (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ m' =
          (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (m' - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm'1]
      calc (F.card : ℝ)
          ≤ ∑ _p ∈ Pairs, (35 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) *
              ((24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (m' - 1))) :=
            le_trans hPart (Finset.sum_le_sum fun p _ => hTailFib p.1 p.2)
        _ = (Pairs.card : ℝ) * (35 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) *
              ((24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (m' - 1))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) * (35 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) *
              ((24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (m' - 1))) :=
            mul_le_mul_of_nonneg_right hPairsBd (by positivity)
        _ = 35 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) *
              ((24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (m' + 1 - 1)) := by
            simp only [Nat.add_sub_cancel]; rw [hPow]; ring

/-! ### 3. Static Two-Endpoint Path Pinning Bounds (`ConResIdx` at `k₀ = 0`) -/

/-- Path-reversal involution on `Fin (2 * r - 1) → Fin n × Fin n` mapping `geoSegFamily RB2 r a b`
    bijectively to `geoSegFamily RB2 r b a`! -/
private def geoSegRev {n r : ℕ} (f : Fin (2 * r - 1) → Fin n × Fin n) : Fin (2 * r - 1) → Fin n × Fin n :=
  fun i => f ⟨2 * r - 2 - i.1, by have := i.2; omega⟩

private lemma geoSegRev_invol {n r : ℕ} (f : Fin (2 * r - 1) → Fin n × Fin n) :
    geoSegRev (geoSegRev f) = f := by
  funext i; dsimp only [geoSegRev]; congr 1; exact Fin.ext (by dsimp; have := i.2; omega)

private lemma bridgeExt_geoSegRev {n r : ℕ} (hr : 1 ≤ r) (a b : Fin n × Fin n)
    (f : Fin (2 * r - 1) → Fin n × Fin n) (k : Fin (2 * r + 1)) :
    bridgeExt b a (geoSegRev f) k = bridgeExt a b f ⟨2 * r - k.1, by omega⟩ := by
  unfold bridgeExt geoSegRev
  have hk : k.1 ≤ 2 * r := by have := k.2; omega
  by_cases h0 : k.1 = 0
  · simp [h0, show 2 * r ≠ 0 by omega]
  · by_cases hL : k.1 = 2 * r
    · simp [hL, show 2 * r ≠ 0 by omega]
    · simp only [h0, hL, ↓reduceDIte, show 2 * r - k.1 ≠ 0 by omega, show 2 * r - k.1 ≠ 2 * r by omega]
      congr 1; exact Fin.ext (by dsimp; omega)

private lemma geoSegRev_mem {n RB2 r : ℕ} (hr : 1 ≤ r) {a b : Fin n × Fin n}
    {f : Fin (2 * r - 1) → Fin n × Fin n} (hf : f ∈ geoSegFamily RB2 r a b) :
    geoSegRev f ∈ geoSegFamily RB2 r b a := by
  rcases (Finset.mem_filter.mp hf).2 with ⟨hInj, hNe, hTrip, hDist⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ hEq
    have h := congrArg Fin.val (hInj hEq); dsimp at h; exact Fin.ext (by have := i₁.2; have := i₂.2; omega)
  · intro i; exact ⟨(hNe _).2, (hNe _).1⟩
  · intro j
    let j' : Fin r := ⟨r - 1 - j.1, by have := j.2; omega⟩
    have hS := hTrip j'
    rw [bridgeExt_geoSegRev hr a b f, bridgeExt_geoSegRev hr a b f, bridgeExt_geoSegRev hr a b f]
    have h0 : (⟨2 * r - 2 * j.1, by omega⟩ : Fin (2 * r + 1)) = ⟨2 * j'.1 + 2, by omega⟩ := Fin.ext (by dsimp [j']; omega)
    have h1 : (⟨2 * r - (2 * j.1 + 1), by omega⟩ : Fin (2 * r + 1)) = ⟨2 * j'.1 + 1, by omega⟩ := Fin.ext (by dsimp [j']; omega)
    have h2 : (⟨2 * r - (2 * j.1 + 2), by omega⟩ : Fin (2 * r + 1)) = ⟨2 * j'.1, by omega⟩ := Fin.ext (by dsimp [j']; omega)
    rw [h0, h1, h2]
    refine ⟨(collinear_symm_123 hS.1).2.2.1, ?_⟩
    -- `rInfVec (primVec (u - v)) = rInfVec (primVec (v - u))`!
    have hNeg : ∀ p q : Fin n × Fin n,
        rInfVec (primVec ((p.1 : ℤ) - (q.1 : ℤ), (p.2 : ℤ) - (q.2 : ℤ))) =
        rInfVec (primVec ((q.1 : ℤ) - (p.1 : ℤ), (q.2 : ℤ) - (p.2 : ℤ))) := fun p q => by
      by_cases hpq : p = q
      · subst hpq; simp
      · have h1' : ((p.1 : ℤ) - (q.1 : ℤ), (p.2 : ℤ) - (q.2 : ℤ)) ≠ (0, 0) := fun h => hpq
          (Prod.ext (Fin.ext (by have := congrArg Prod.fst h; omega)) (Fin.ext (by have := congrArg Prod.snd h; omega)))
        have h2' : ((q.1 : ℤ) - (p.1 : ℤ), (q.2 : ℤ) - (p.2 : ℤ)) ≠ (0, 0) := fun h => hpq
          (Prod.ext (Fin.ext (by have := congrArg Prod.fst h; omega)) (Fin.ext (by have := congrArg Prod.snd h; omega)))
        exact primVec_rInf_eq_of_det2_zero h1' h2' (by unfold det2; dsimp only; ring)
    rw [hNeg]; exact hS.2
  · intro j₁ j₂ hne
    let j₁' : Fin r := ⟨r - 1 - j₁.1, by have := j₁.2; omega⟩
    let j₂' : Fin r := ⟨r - 1 - j₂.1, by have := j₂.2; omega⟩
    have hne' : j₁' ≠ j₂' := fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [j₁', j₂'] at this; have := j₁.2; have := j₂.2; omega))
    have hS := hDist j₁' j₂' hne'
    simp only [bridgeExt_geoSegRev hr a b f]
    have ha0 : (⟨2 * r - 2 * j₁.1, by omega⟩ : Fin (2 * r + 1)) = ⟨2 * j₁'.1 + 2, by omega⟩ := Fin.ext (by dsimp [j₁']; omega)
    have ha2 : (⟨2 * r - (2 * j₁.1 + 2), by omega⟩ : Fin (2 * r + 1)) = ⟨2 * j₁'.1, by omega⟩ := Fin.ext (by dsimp [j₁']; omega)
    have hb0 : (⟨2 * r - 2 * j₂.1, by omega⟩ : Fin (2 * r + 1)) = ⟨2 * j₂'.1 + 2, by omega⟩ := Fin.ext (by dsimp [j₂']; omega)
    have hb2 : (⟨2 * r - (2 * j₂.1 + 2), by omega⟩ : Fin (2 * r + 1)) = ⟨2 * j₂'.1, by omega⟩ := Fin.ext (by dsimp [j₂']; omega)
    rw [ha0, ha2, hb0, hb2]
    rcases hS with hL | hR
    · exact Or.inr fun h => hL (collinear_symm_123 h).1
    · exact Or.inl fun h => hR (collinear_symm_123 h).1

/-- **SHARP `1 / RB2` STATIC SEGMENT MIDPOINT PINNING (`card_geoSeg_pin_rb2_le`)**:
    For EVERY `n ≥ 8`, `1 ≤ RB2 ≤ n`, `r ≥ 3`, `a ≠ b`, and NONEMPTY `P_pin ⊆ Fin r`,
    retains the full `1 / RB2` factor over `card_geoSeg_pin_le`:
    `|(geoSegFamily RB2 r a b).filter (agree on P_pin)| ≤ 16000 * 24^(r - 2) * τ_max * (ln n)^r * n^(2 r - 2 - |P_pin|) / RB2`! -/
theorem card_geoSeg_pin_rb2_le {n RB2 : ℕ} (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2Le : RB2 ≤ n) :
    ∀ r : ℕ, 3 ≤ r →
      ∀ (a b : Fin n × Fin n), a ≠ b →
        ∀ (P_pin : Finset (Fin r)), P_pin.Nonempty →
          ∀ (ψ_mid : Fin r → Fin n × Fin n),
            (((geoSegFamily RB2 r a b).filter fun f =>
                ∀ j ∈ P_pin, f ⟨2 * j.1, by have := j.2; omega⟩ = ψ_mid j).card : ℝ) ≤
              16000 * (24 : ℝ) ^ (r - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                (Real.log (n : ℝ)) ^ r * ((n : ℝ) ^ (2 * r - 2 - P_pin.card)) / (RB2 : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE2 : Real.exp 2 ≤ (n : ℝ) := by
      have hE1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hSq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hSq]; have : (8 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn8); nlinarith [Real.exp_pos (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hE2
  have hTauGe1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := by
    have hDiv1 : 1 ≤ (1 : ℕ).divisors.card := by simp
    exact_mod_cast le_trans hDiv1 (divisors_card_le_tauMax (by omega) (by nlinarith : 1 ≤ 4 * n ^ 2))
  -- Reusable Case 1 helper: `0 ∈ P_pin` for ANY `r ≥ 3`!
  have hCase0 : ∀ (r : ℕ) (hr : 3 ≤ r) (a b : Fin n × Fin n) (_hab : a ≠ b)
      (P_pin : Finset (Fin r)) (h0 : (⟨0, by omega⟩ : Fin r) ∈ P_pin) (ψ_mid : Fin r → Fin n × Fin n),
      (((geoSegFamily RB2 r a b).filter fun f =>
          ∀ j ∈ P_pin, f ⟨2 * j.1, by have := j.2; omega⟩ = ψ_mid j).card : ℝ) ≤
        16000 * (24 : ℝ) ^ (r - 2) * (tauMax (4 * n ^ 2) : ℝ) *
          (Real.log (n : ℝ)) ^ r * ((n : ℝ) ^ (2 * r - 2 - P_pin.card)) / (RB2 : ℝ) := by
    intro r hr a b hab P_pin h0 ψ_mid
    set F := (geoSegFamily RB2 r a b).filter fun f => ∀ j ∈ P_pin, f ⟨2 * j.1, by have := j.2; omega⟩ = ψ_mid j
    by_cases hEmp : F = ∅
    · rw [hEmp, Finset.card_empty, Nat.cast_zero]; positivity
    · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
      set r1 := r - 1
      have hr1Eq : r = r1 + 1 := by omega
      have hr1Ge2 : 2 ≤ r1 := by omega
      let P_tail : Finset (Fin r1) := Finset.univ.filter fun j => (⟨j.1 + 1, by omega⟩ : Fin r) ∈ P_pin
      let ψ_tail : Fin r1 → Fin n × Fin n := fun j => ψ_mid ⟨j.1 + 1, by omega⟩
      have hCardP : P_pin.card = P_tail.card + 1 := by
        have hEq : P_pin = insert ⟨0, by omega⟩ (P_tail.image (fun j : Fin r1 => (⟨j.1 + 1, by omega⟩ : Fin r))) := by
          ext j; simp only [Finset.mem_insert, Finset.mem_image, P_tail, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hj
            by_cases h0j : j.1 = 0
            · exact Or.inl (Fin.ext h0j)
            · exact Or.inr ⟨⟨j.1 - 1, by have := j.2; omega⟩, by simpa [show j.1 - 1 + 1 = j.1 by omega] using hj,
                Fin.ext (by dsimp; omega)⟩
          · rintro (rfl | ⟨j', hj', rfl⟩); exact h0; exact hj'
        rw [hEq, Finset.card_insert_of_notMem (by
          intro hIn; rcases Finset.mem_image.mp hIn with ⟨j', _, hEq0⟩; have := congrArg Fin.val hEq0; dsimp at this; omega),
          Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
      have hf00 : f₀ ⟨0, by omega⟩ = ψ_mid ⟨0, by omega⟩ := (Finset.mem_filter.mp hf₀).2 ⟨0, by omega⟩ h0
      have hNe0 : a ≠ ψ_mid ⟨0, by omega⟩ := (hf00 ▸ (hG0.2.1 ⟨0, by omega⟩).1).symm
      have hHS0 : RB2 < rInfVec (primVec (((ψ_mid ⟨0, by omega⟩).1 : ℤ) - (a.1 : ℤ), ((ψ_mid ⟨0, by omega⟩).2 : ℤ) - (a.2 : ℤ))) := by
        have hT := hG0.2.2.1 ⟨0, by omega⟩
        simp only [bridgeExt, Fin.val_mk, mul_zero, zero_add, Nat.sub_self, show (2 : ℕ) - 1 = 1 by decide,
          ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * r by omega,
          show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 2 * r by omega] at hT
        rw [hf00] at hT
        rw [primVec_collinear_rInfVec_eq hNe0.symm (hG0.2.1 ⟨1, by omega⟩).1 hT.1]
        exact hT.2
      let Z1 := (primLinePts a (ψ_mid ⟨0, by omega⟩)).filter fun z₁ => z₁ ≠ b
      have hZ1Card : (Z1.card : ℝ) ≤ 3 * (n : ℝ) / (RB2 : ℝ) := by
        have h1 : (Z1.card : ℝ) ≤ ((primLinePts a (ψ_mid ⟨0, by omega⟩)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
        have hLine := card_primLinePts_le_of_rInf_gt hRB2 hNe0 hHS0
        have h1Le : (1 : ℝ) ≤ (n : ℝ) / (RB2 : ℝ) := (one_le_div hRB2Pos).mpr (by exact_mod_cast hRB2Le)
        linarith [show 2 * (n : ℝ) / (RB2 : ℝ) + (n : ℝ) / (RB2 : ℝ) = 3 * (n : ℝ) / (RB2 : ℝ) by ring]
      have hPart : (F.card : ℝ) ≤ ∑ z₁ ∈ Z1,
          ((F.filter fun f => f ⟨0, by omega⟩ = ψ_mid ⟨0, by omega⟩ ∧ f ⟨1, by omega⟩ = z₁).card : ℝ) := by
        have hSub : F ⊆ Z1.biUnion (fun z₁ => F.filter fun f => f ⟨0, by omega⟩ = ψ_mid ⟨0, by omega⟩ ∧ f ⟨1, by omega⟩ = z₁) := by
          intro f hf
          have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          have hf0' : f ⟨0, by omega⟩ = ψ_mid ⟨0, by omega⟩ := (Finset.mem_filter.mp hf).2 ⟨0, by omega⟩ h0
          have hC := (hGf.2.2.1 ⟨0, by omega⟩).1
          simp only [bridgeExt, Fin.val_mk, mul_zero, zero_add, Nat.sub_self, show (2 : ℕ) - 1 = 1 by decide,
            ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * r by omega,
            show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 2 * r by omega] at hC
          rw [hf0'] at hC
          exact Finset.mem_biUnion.mpr ⟨f ⟨1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩, (hGf.2.1 ⟨1, by omega⟩).2⟩,
            Finset.mem_filter.mpr ⟨hf, hf0', rfl⟩⟩
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hTailFib : ∀ z₁ ∈ Z1,
          ((F.filter fun f => f ⟨0, by omega⟩ = ψ_mid ⟨0, by omega⟩ ∧ f ⟨1, by omega⟩ = z₁).card : ℝ) ≤
            16000 * (24 : ℝ) ^ (r1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
              (Real.log (n : ℝ)) ^ r1 * ((n : ℝ) ^ (2 * r1 - 2 - P_tail.card)) := fun z₁ hz₁ => by
        have hz₁b : z₁ ≠ b := (Finset.mem_filter.mp hz₁).2
        let tailOf : (Fin (2 * r - 1) → Fin n × Fin n) → (Fin (2 * r1 - 1) → Fin n × Fin n) :=
          fun f i => f ⟨i.1 + 2, by have := i.2; omega⟩
        have hInj : Set.InjOn tailOf ((F.filter fun f => f ⟨0, by omega⟩ = ψ_mid ⟨0, by omega⟩ ∧ f ⟨1, by omega⟩ = z₁) : Set _) := by
          intro f₁ hf₁ f₂ hf₂ hEq
          have hF1 := (Finset.mem_filter.mp hf₁).2; have hF2 := (Finset.mem_filter.mp hf₂).2
          funext i
          by_cases h0i : i.1 = 0
          · have : i = ⟨0, by omega⟩ := Fin.ext h0i; rw [this, hF1.1, hF2.1]
          · by_cases h1i : i.1 = 1
            · have : i = ⟨1, by omega⟩ := Fin.ext h1i; rw [this, hF1.2, hF2.2]
            · have hIdx : (⟨(⟨i.1 - 2, by have := i.2; omega⟩ : Fin (2 * r1 - 1)).1 + 2, by have := i.2; omega⟩ : Fin (2 * r - 1)) = i :=
                Fin.ext (by dsimp; omega)
              have hT := congrFun hEq ⟨i.1 - 2, by have := i.2; omega⟩
              dsimp only [tailOf] at hT; rwa [hIdx] at hT
        have hSub : (F.filter fun f => f ⟨0, by omega⟩ = ψ_mid ⟨0, by omega⟩ ∧ f ⟨1, by omega⟩ = z₁).image tailOf ⊆
            (geoSegFamily RB2 r1 z₁ b).filter fun g => ∀ j ∈ P_tail, g ⟨2 * j.1, by have := j.2; omega⟩ = ψ_tail j := by
          intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
          rcases Finset.mem_filter.mp hf with ⟨hfF, _, hfz₁⟩
          rcases Finset.mem_filter.mp hfF with ⟨hfG, hfPin⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInjF, hNeF, hTripF, hDistF⟩
          have hExt : ∀ (mIdx : ℕ) (hm : mIdx < 2 * r1 + 1),
              bridgeExt z₁ b (tailOf f) ⟨mIdx, hm⟩ = bridgeExt a b f ⟨mIdx + 2, by omega⟩ := fun mIdx hm => by
            unfold bridgeExt tailOf
            by_cases h0m : mIdx = 0
            · simp [h0m, hfz₁, show (2 : ℕ) ≠ 2 * r by omega]
            · by_cases hLm : mIdx = 2 * r1
              · simp [hLm, show 2 * r1 ≠ 0 by omega, show 2 * r1 + 2 = 2 * r by omega, show 2 * r1 + 2 ≠ 0 by omega, show 2 * r ≠ 0 by omega]
              · simp only [h0m, hLm, ↓reduceDIte, show mIdx + 2 ≠ 0 by omega, show mIdx + 2 ≠ 2 * r by omega]
                congr 1; exact Fin.ext (by dsimp; omega)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, ?_⟩
          · intro i₁ i₂ hEq; have := congrArg Fin.val (hInjF hEq); dsimp at this; exact Fin.ext (by omega)
          · intro i
            refine ⟨fun hEq => ?_, (hNeF ⟨i.1 + 2, by omega⟩).2⟩
            have := congrArg Fin.val (hInjF (hEq.trans hfz₁.symm)); dsimp at this; omega
          · intro j
            have hS := hTripF ⟨j.1 + 1, by omega⟩
            rw [hExt (2 * j.1) (by omega), hExt (2 * j.1 + 1) (by omega), hExt (2 * j.1 + 2) (by omega)]
            simpa [show 2 * (j.1 + 1) = 2 * j.1 + 2 by omega,
              show 2 * (j.1 + 1) + 1 = 2 * j.1 + 1 + 2 by omega,
              show 2 * (j.1 + 1) + 2 = 2 * j.1 + 2 + 2 by omega] using hS
          · intro j₁ j₂ hne
            have hS := hDistF ⟨j₁.1 + 1, by omega⟩ ⟨j₂.1 + 1, by omega⟩
              (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
            rw [hExt (2 * j₁.1) (by omega), hExt (2 * j₁.1 + 2) (by omega),
                hExt (2 * j₂.1) (by omega), hExt (2 * j₂.1 + 2) (by omega)]
            simpa [show 2 * (j₁.1 + 1) = 2 * j₁.1 + 2 by omega, show 2 * (j₁.1 + 1) + 2 = 2 * j₁.1 + 2 + 2 by omega,
              show 2 * (j₂.1 + 1) = 2 * j₂.1 + 2 by omega, show 2 * (j₂.1 + 1) + 2 = 2 * j₂.1 + 2 + 2 by omega] using hS
          · intro j hj
            have hP := hfPin ⟨j.1 + 1, by omega⟩ (Finset.mem_filter.mp hj).2
            dsimp only [tailOf, ψ_tail]
            simpa [show 2 * (j.1 + 1) = 2 * j.1 + 2 by omega] using hP
        have hC := card_geoSeg_pin_le (RB2 := RB2) hn8 hRB2 r1 (by omega) z₁ b hz₁b P_tail ψ_tail
        rw [if_neg (by omega : r1 ≠ 1)] at hC
        have hCard : (F.filter fun f => f ⟨0, by omega⟩ = ψ_mid ⟨0, by omega⟩ ∧ f ⟨1, by omega⟩ = z₁).card ≤
            ((geoSegFamily RB2 r1 z₁ b).filter fun g => ∀ j ∈ P_tail, g ⟨2 * j.1, by have := j.2; omega⟩ = ψ_tail j).card := by
          rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
        exact le_trans (by exact_mod_cast hCard) hC
      have hExpEq : 2 * r - 2 - P_pin.card = (2 * r1 - 2 - P_tail.card) + 1 := by
        have : P_tail.card ≤ r1 := le_trans (Finset.card_le_univ _) (by simp)
        omega
      have hPow24 : (24 : ℝ) ^ (r - 2) = 24 * (24 : ℝ) ^ (r1 - 2) := by
        rw [show r - 2 = (r1 - 2) + 1 by omega, pow_succ]; ring
      have hPowLog : (Real.log (n : ℝ)) ^ r = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ r1 := by
        rw [hr1Eq, pow_succ]; ring
      have hPowN : (n : ℝ) ^ (2 * r - 2 - P_pin.card) = (n : ℝ) * (n : ℝ) ^ (2 * r1 - 2 - P_tail.card) := by
        rw [hExpEq, pow_succ]; ring
      have h3Le : 3 * (n : ℝ) / (RB2 : ℝ) ≤ 24 * Real.log (n : ℝ) * (n : ℝ) / (RB2 : ℝ) := by
        apply div_le_div_of_nonneg_right _ hRB2Pos.le; nlinarith
      calc (F.card : ℝ)
          ≤ ∑ _z₁ ∈ Z1, (16000 * (24 : ℝ) ^ (r1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
              (Real.log (n : ℝ)) ^ r1 * ((n : ℝ) ^ (2 * r1 - 2 - P_tail.card))) :=
            le_trans hPart (Finset.sum_le_sum hTailFib)
        _ = (Z1.card : ℝ) * (16000 * (24 : ℝ) ^ (r1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
              (Real.log (n : ℝ)) ^ r1 * ((n : ℝ) ^ (2 * r1 - 2 - P_tail.card))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (24 * Real.log (n : ℝ) * (n : ℝ) / (RB2 : ℝ)) * (16000 * (24 : ℝ) ^ (r1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
              (Real.log (n : ℝ)) ^ r1 * ((n : ℝ) ^ (2 * r1 - 2 - P_tail.card))) :=
            mul_le_mul_of_nonneg_right (le_trans hZ1Card h3Le) (by positivity)
        _ = 16000 * (24 : ℝ) ^ (r - 2) * (tauMax (4 * n ^ 2) : ℝ) *
              (Real.log (n : ℝ)) ^ r * ((n : ℝ) ^ (2 * r - 2 - P_pin.card)) / (RB2 : ℝ) := by
            rw [hPow24, hPowLog, hPowN]; ring
  -- Now prove by induction on `r`:
  intro r
  induction r with
  | zero => intro hr; omega
  | succ r' ih =>
    intro hr a b hab P_pin hPNE ψ_mid
    let r0 := r' + 1
    by_cases h0 : (⟨0, by omega⟩ : Fin r0) ∈ P_pin
    · exact hCase0 r0 hr a b hab P_pin h0 ψ_mid
    · by_cases hLast : (⟨r', by omega⟩ : Fin r0) ∈ P_pin
      · -- Reverse the segment via `geoSegRev` to put `r'` at `0`!
        let P_rev : Finset (Fin r0) := P_pin.image fun j => ⟨r' - j.1, by have := j.2; omega⟩
        let ψ_rev : Fin r0 → Fin n × Fin n := fun j => ψ_mid ⟨r' - j.1, by have := j.2; omega⟩
        have h0Rev : (⟨0, by omega⟩ : Fin r0) ∈ P_rev :=
          Finset.mem_image.mpr ⟨⟨r', by omega⟩, hLast, Fin.ext (by dsimp; omega)⟩
        have hCardRev : P_rev.card = P_pin.card :=
          Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := j₁.2; have := j₂.2; omega))
        have hInjRev : Set.InjOn (geoSegRev (n := n) (r := r0))
            (((geoSegFamily RB2 r0 a b).filter fun f => ∀ j ∈ P_pin, f ⟨2 * j.1, by have := j.2; omega⟩ = ψ_mid j) : Set _) :=
          fun f₁ _ f₂ _ h => by have := congrArg geoSegRev h; rwa [geoSegRev_invol, geoSegRev_invol] at this
        have hSubRev : ((geoSegFamily RB2 r0 a b).filter fun f => ∀ j ∈ P_pin, f ⟨2 * j.1, by have := j.2; omega⟩ = ψ_mid j).image
              (geoSegRev (n := n) (r := r0)) ⊆
            (geoSegFamily RB2 r0 b a).filter fun g => ∀ j ∈ P_rev, g ⟨2 * j.1, by have := j.2; omega⟩ = ψ_rev j := by
          intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
          rcases Finset.mem_filter.mp hf with ⟨hfG, hfP⟩
          refine Finset.mem_filter.mpr ⟨geoSegRev_mem (by omega) hfG, fun j hj => ?_⟩
          rcases Finset.mem_image.mp hj with ⟨j₀, hj₀, rfl⟩
          dsimp only [geoSegRev, ψ_rev]
          have hIdx : (⟨2 * r0 - 2 - 2 * (r' - j₀.1), by have := j₀.2; omega⟩ : Fin (2 * r0 - 1)) = ⟨2 * j₀.1, by have := j₀.2; omega⟩ :=
            Fin.ext (by dsimp [r0]; have := j₀.2; omega)
          have hJ : (⟨r' - (r' - j₀.1), by have := j₀.2; omega⟩ : Fin r0) = j₀ :=
            Fin.ext (by dsimp [r0]; have := j₀.2; omega)
          rw [hIdx, hJ]; exact hfP j₀ hj₀
        have hCardLe : ((geoSegFamily RB2 r0 a b).filter fun f => ∀ j ∈ P_pin, f ⟨2 * j.1, by have := j.2; omega⟩ = ψ_mid j).card ≤
            ((geoSegFamily RB2 r0 b a).filter fun g => ∀ j ∈ P_rev, g ⟨2 * j.1, by have := j.2; omega⟩ = ψ_rev j).card := by
          rw [← Finset.card_image_of_injOn hInjRev]; exact Finset.card_le_card hSubRev
        have hB := hCase0 r0 hr b a hab.symm P_rev h0Rev ψ_rev
        rw [hCardRev] at hB
        exact le_trans (by exact_mod_cast hCardLe) hB
      · -- Neither `0` nor `r'` is in `P_pin`: peel triple `0` (`≤ 24 * n² * ln n`)!
        set F := (geoSegFamily RB2 r0 a b).filter fun f => ∀ j ∈ P_pin, f ⟨2 * j.1, by have := j.2; omega⟩ = ψ_mid j
        let P_tail : Finset (Fin r') := Finset.univ.filter fun j => j.succ ∈ P_pin
        let ψ_tail : Fin r' → Fin n × Fin n := fun j => ψ_mid j.succ
        have hCardP : P_pin.card = P_tail.card := by
          have hEq : P_pin = P_tail.image Fin.succ := by
            ext j; simp only [Finset.mem_image, P_tail, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · exact Fin.cases (fun hj => False.elim (h0 hj)) (fun j' hj => ⟨j', hj, rfl⟩) j
            · rintro ⟨j', hj', rfl⟩; exact hj'
          rw [hEq, Finset.card_image_of_injective _ (Fin.succ_injective _)]
        have hPTailNE : P_tail.Nonempty := by
          rcases hPNE with ⟨j, hj⟩
          have hj0 : j.1 ≠ 0 := fun h => h0 (by have hEq : j = ⟨0, by omega⟩ := Fin.ext h; rwa [hEq] at hj)
          refine ⟨⟨j.1 - 1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hSucc : (⟨j.1 - 1, by have := j.2; omega⟩ : Fin r').succ = j := Fin.ext (by dsimp; omega)
          rwa [hSucc]
        let Pairs := ((Finset.univ : Finset (Fin n × Fin n)) ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter fun p =>
          p.2 ≠ b ∧ p.1 ≠ a ∧ p.2 ≠ a ∧ p.1 ≠ p.2 ∧
          Collinear (Process.toZ a) (Process.toZ p.1) (Process.toZ p.2) ∧
          RB2 < rInfVec (primVec ((p.2.1 : ℤ) - (a.1 : ℤ), (p.2.2 : ℤ) - (a.2 : ℤ)))
        have hPairsCard : (Pairs.card : ℝ) ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
          have hSub : Pairs ⊆ band3CollinearPairFinset RB2 a := fun p hp => by
            rcases (Finset.mem_filter.mp hp).2 with ⟨_, h1, h2, h12, hC, hH⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              h1.symm, h2.symm, h12, hC, ?_⟩
            rw [primVec_collinear_rInfVec_eq h1 h2 hC]; exact hH
          exact le_trans (by exact_mod_cast Finset.card_le_card hSub) (card_band3CollinearPairFinset_le hn3 hRB2 a)
        have hPart : (F.card : ℝ) ≤ ∑ p ∈ Pairs, ((F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2).card : ℝ) := by
          have hSub : F ⊆ Pairs.biUnion (fun p => F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2) := by
            intro f hf
            have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
            have hS0 := hGf.2.2.1 ⟨0, by omega⟩
            simp only [bridgeExt, Fin.val_mk, mul_zero, zero_add, Nat.sub_self, show (2 : ℕ) - 1 = 1 by decide,
              ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * r0 by omega,
              show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 2 * r0 by omega] at hS0
            have h01 : f ⟨0, by omega⟩ ≠ f ⟨1, by omega⟩ := fun h => by
              have := congrArg Fin.val (hGf.1 h); dsimp at this; omega
            exact Finset.mem_biUnion.mpr ⟨(f ⟨0, by omega⟩, f ⟨1, by omega⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                (hGf.2.1 ⟨1, by omega⟩).2, (hGf.2.1 ⟨0, by omega⟩).1, (hGf.2.1 ⟨1, by omega⟩).1, h01, hS0.1, hS0.2⟩,
              Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩
          exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
        -- Project each fiber to `geoSegFamily RB2 r' z₁ b`:
        have hFibSub : ∀ p ∈ Pairs,
            ((F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2).card : ℝ) ≤
            (((geoSegFamily RB2 r' p.2 b).filter fun g => ∀ j ∈ P_tail, g ⟨2 * j.1, by have := j.2; omega⟩ = ψ_tail j).card : ℝ) := by
          intro p _
          let tailOf : (Fin (2 * r0 - 1) → Fin n × Fin n) → (Fin (2 * r' - 1) → Fin n × Fin n) :=
            fun f i => f ⟨i.1 + 2, by have := i.2; omega⟩
          have hInj : Set.InjOn tailOf ((F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2) : Set _) := by
            intro f₁ hf₁ f₂ hf₂ hEq
            have hF1 := (Finset.mem_filter.mp hf₁).2; have hF2 := (Finset.mem_filter.mp hf₂).2
            funext i
            by_cases h0i : i.1 = 0
            · have : i = ⟨0, by omega⟩ := Fin.ext h0i; rw [this, hF1.1, hF2.1]
            · by_cases h1i : i.1 = 1
              · have : i = ⟨1, by omega⟩ := Fin.ext h1i; rw [this, hF1.2, hF2.2]
              · have hIdx : (⟨(⟨i.1 - 2, by have := i.2; omega⟩ : Fin (2 * r' - 1)).1 + 2, by have := i.2; omega⟩ : Fin (2 * r0 - 1)) = i :=
                  Fin.ext (by dsimp; omega)
                have hT := congrFun hEq ⟨i.1 - 2, by have := i.2; omega⟩
                dsimp only [tailOf] at hT; rwa [hIdx] at hT
          have hSub : (F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2).image tailOf ⊆
              (geoSegFamily RB2 r' p.2 b).filter fun g => ∀ j ∈ P_tail, g ⟨2 * j.1, by have := j.2; omega⟩ = ψ_tail j := by
            intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
            rcases Finset.mem_filter.mp hf with ⟨hfF, _, hfz₁⟩
            rcases Finset.mem_filter.mp hfF with ⟨hfG, hfPin⟩
            rcases (Finset.mem_filter.mp hfG).2 with ⟨hInjF, hNeF, hTripF, hDistF⟩
            have hExt : ∀ (mIdx : ℕ) (hm : mIdx < 2 * r' + 1),
                bridgeExt p.2 b (tailOf f) ⟨mIdx, hm⟩ = bridgeExt a b f ⟨mIdx + 2, by omega⟩ := fun mIdx hm => by
              unfold bridgeExt tailOf
              by_cases h0m : mIdx = 0
              · simp [h0m, hfz₁, show (2 : ℕ) ≠ 2 * r0 by omega]
              · by_cases hLm : mIdx = 2 * r'
                · simp [hLm, show 2 * r' ≠ 0 by omega, show 2 * r' + 2 = 2 * r0 by omega, show 2 * r' + 2 ≠ 0 by omega]
                · simp only [h0m, hLm, ↓reduceDIte, show mIdx + 2 ≠ 0 by omega, show mIdx + 2 ≠ 2 * r0 by omega]
                  congr 1; exact Fin.ext (by dsimp; omega)
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, ?_⟩
            · intro i₁ i₂ hEq; have := congrArg Fin.val (hInjF hEq); dsimp at this; exact Fin.ext (by omega)
            · intro i; refine ⟨fun hEq => ?_, (hNeF ⟨i.1 + 2, by omega⟩).2⟩
              have := congrArg Fin.val (hInjF (hEq.trans hfz₁.symm)); dsimp at this; omega
            · intro j
              have hS := hTripF j.succ
              rw [hExt (2 * j.1) (by omega), hExt (2 * j.1 + 1) (by omega), hExt (2 * j.1 + 2) (by omega)]
              simpa [Fin.val_succ, show 2 * (j.1 + 1) = 2 * j.1 + 2 by omega,
                show 2 * (j.1 + 1) + 1 = 2 * j.1 + 1 + 2 by omega, show 2 * (j.1 + 1) + 2 = 2 * j.1 + 2 + 2 by omega] using hS
            · intro j₁ j₂ hne
              have hS := hDistF j₁.succ j₂.succ (Fin.succ_injective _ |>.ne hne)
              rw [hExt (2 * j₁.1) (by omega), hExt (2 * j₁.1 + 2) (by omega),
                  hExt (2 * j₂.1) (by omega), hExt (2 * j₂.1 + 2) (by omega)]
              simpa [Fin.val_succ, show 2 * (j₁.1 + 1) = 2 * j₁.1 + 2 by omega, show 2 * (j₁.1 + 1) + 2 = 2 * j₁.1 + 2 + 2 by omega,
                show 2 * (j₂.1 + 1) = 2 * j₂.1 + 2 by omega, show 2 * (j₂.1 + 1) + 2 = 2 * j₂.1 + 2 + 2 by omega] using hS
            · intro j hj
              have hP := hfPin j.succ (Finset.mem_filter.mp hj).2
              dsimp only [tailOf, ψ_tail]
              simpa [Fin.val_succ, show 2 * (j.1 + 1) = 2 * j.1 + 2 by omega] using hP
          have hC : (F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2).card ≤
              ((geoSegFamily RB2 r' p.2 b).filter fun g => ∀ j ∈ P_tail, g ⟨2 * j.1, by have := j.2; omega⟩ = ψ_tail j).card := by
            rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
          exact_mod_cast hC
        have hTailBound : ∀ p ∈ Pairs,
            (((geoSegFamily RB2 r' p.2 b).filter fun g => ∀ j ∈ P_tail, g ⟨2 * j.1, by have := j.2; omega⟩ = ψ_tail j).card : ℝ) ≤
            16000 * (24 : ℝ) ^ (r' - 2) * (tauMax (4 * n ^ 2) : ℝ) *
              (Real.log (n : ℝ)) ^ r' * ((n : ℝ) ^ (2 * r' - 2 - P_tail.card)) / (RB2 : ℝ) := fun p hp => by
          have hp2b : p.2 ≠ b := (Finset.mem_filter.mp hp).2.1
          by_cases hr'3 : 3 ≤ r'
          · exact ih hr'3 p.2 b hp2b P_tail hPTailNE ψ_tail
          · -- Base `r' = 2` (`r0 = 3`, `P_pin = {1}`, `P_tail = {0}`): direct `card_cone_pairs_le`!
            have hr'Eq : r' = 2 := by omega
            have hPT0 : (⟨0, by omega⟩ : Fin r') ∈ P_tail := by
              rcases hPTailNE with ⟨j, hj⟩
              have hj1 : j.1 = 0 := by
                by_contra hne
                have hjLast : j.succ = ⟨r', by omega⟩ := Fin.ext (by dsimp [Fin.succ]; have := j.2; omega)
                exact hLast (hjLast ▸ (Finset.mem_filter.mp hj).2)
              have hEq0 : j = ⟨0, by omega⟩ := Fin.ext hj1; rwa [hEq0] at hj
            have hPTCard : P_tail.card = 1 := by
              have hEq : P_tail = {⟨0, by omega⟩} := by
                ext j; simp only [Finset.mem_singleton]
                constructor
                · intro hj
                  by_contra hne
                  have hjLast : j.succ = ⟨r', by omega⟩ := Fin.ext (by dsimp [Fin.succ]; have := j.2; have : j.1 ≠ 0 := fun h => hne (Fin.ext h); omega)
                  exact hLast (hjLast ▸ (Finset.mem_filter.mp hj).2)
                · rintro rfl; exact hPT0
              rw [hEq, Finset.card_singleton]
            set G := (geoSegFamily RB2 r' p.2 b).filter fun g => ∀ j ∈ P_tail, g ⟨2 * j.1, by have := j.2; omega⟩ = ψ_tail j
            by_cases hGEmp : G = ∅
            · rw [hGEmp, Finset.card_empty, Nat.cast_zero]; positivity
            · obtain ⟨g₀, hg₀⟩ := Finset.nonempty_iff_ne_empty.mpr hGEmp
              have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hg₀).1).2
              set x₀ := ψ_tail ⟨0, by omega⟩
              have hg00 : g₀ ⟨0, by omega⟩ = x₀ := (Finset.mem_filter.mp hg₀).2 ⟨0, by omega⟩ hPT0
              have hp2x : p.2 ≠ x₀ := (hg00 ▸ (hG0.2.1 ⟨0, by omega⟩).1).symm
              have hHS0 : RB2 < rInfVec (primVec ((x₀.1 : ℤ) - (p.2.1 : ℤ), (x₀.2 : ℤ) - (p.2.2 : ℤ))) := by
                have hT := hG0.2.2.1 ⟨0, by omega⟩
                simp only [bridgeExt, Fin.val_mk, mul_zero, zero_add, Nat.sub_self, show (2 : ℕ) - 1 = 1 by decide,
                  ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * r' by omega,
                  show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 2 * r' by omega] at hT
                rw [hg00] at hT
                rw [primVec_collinear_rInfVec_eq hp2x.symm (hG0.2.1 ⟨1, by omega⟩).1 hT.1]
                exact hT.2
              have hNotColB : ¬ Collinear (Process.toZ p.2) (Process.toZ x₀) (Process.toZ b) := by
                intro hColB
                have hT0 := (hG0.2.2.1 ⟨0, by omega⟩).1
                have hDist01 := hG0.2.2.2 ⟨0, by omega⟩ ⟨1, by omega⟩
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                simp only [bridgeExt, Fin.val_mk, mul_zero, zero_add, mul_one, Nat.sub_self,
                  show (2 : ℕ) - 1 = 1 by decide, show (2 : ℕ) + 2 = 4 by decide,
                  ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * r' by omega,
                  show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 2 * r' by omega,
                  show (4 : ℕ) = 2 * r' by omega, show (4 : ℕ) ≠ 0 by omega, show 2 * r' ≠ 0 by omega] at hT0 hDist01
                rw [hg00] at hT0
                have hZ1Ne : g₀ ⟨1, by omega⟩ ≠ p.2 := (hG0.2.1 ⟨1, by omega⟩).1
                have hColRefl : Collinear (Process.toZ p.2) (Process.toZ (g₀ ⟨1, by omega⟩)) (Process.toZ (g₀ ⟨1, by omega⟩)) := by
                  unfold Collinear; ring
                have hColB2 : Collinear (Process.toZ p.2) (Process.toZ (g₀ ⟨1, by omega⟩)) (Process.toZ b) :=
                  collinear_trans_of_ne (fun h => hp2x (toZ_injective h)) hT0 hColB
                rcases hDist01 with hN1 | hN2
                · exact hN1 hColRefl
                · exact hN2 hColB2
              let S_cone := (primLinePts p.2 x₀).filter fun z₁ =>
                RB2 < rInfVec (primVec ((z₁.1 : ℤ) - (b.1 : ℤ), (z₁.2 : ℤ) - (b.2 : ℤ)))
              have hGCard : (G.card : ℝ) ≤ ∑ z₁ ∈ S_cone, (((primLinePts b z₁).filter fun w₁ => w₁ ≠ b).card : ℝ) := by
                have hP' : G.card ≤ ∑ z₁ ∈ S_cone, (G.filter fun g => g ⟨1, by omega⟩ = z₁).card := by
                  have hSub' : G ⊆ S_cone.biUnion (fun z₁ => G.filter fun g => g ⟨1, by omega⟩ = z₁) := by
                    intro g hg
                    have hGg := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
                    have hg0' : g ⟨0, by omega⟩ = x₀ := (Finset.mem_filter.mp hg).2 ⟨0, by omega⟩ hPT0
                    have hT0 := (hGg.2.2.1 ⟨0, by omega⟩).1
                    have hT1 := (hGg.2.2.1 ⟨1, by omega⟩).2
                    simp only [bridgeExt, Fin.val_mk, mul_zero, zero_add, mul_one, Nat.sub_self,
                      show (2 : ℕ) - 1 = 1 by decide, show (2 : ℕ) + 2 = 4 by decide,
                      ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * r' by omega,
                      show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 2 * r' by omega,
                      show (4 : ℕ) = 2 * r' by omega, show (4 : ℕ) ≠ 0 by omega, show 2 * r' ≠ 0 by omega] at hT0 hT1
                    rw [hg0'] at hT0
                    have hNeg' : rInfVec (primVec (((g ⟨1, by omega⟩).1 : ℤ) - (b.1 : ℤ), ((g ⟨1, by omega⟩).2 : ℤ) - (b.2 : ℤ))) =
                        rInfVec (primVec ((b.1 : ℤ) - ((g ⟨1, by omega⟩).1 : ℤ), (b.2 : ℤ) - ((g ⟨1, by omega⟩).2 : ℤ))) := by
                      have hne1 : g ⟨1, by omega⟩ ≠ b := (hGg.2.1 ⟨1, by omega⟩).2
                      have hv1 : (((g ⟨1, by omega⟩).1 : ℤ) - (b.1 : ℤ), ((g ⟨1, by omega⟩).2 : ℤ) - (b.2 : ℤ)) ≠ (0, 0) := fun h => hne1
                        (Prod.ext (Fin.ext (by have := congrArg Prod.fst h; omega)) (Fin.ext (by have := congrArg Prod.snd h; omega)))
                      have hv2 : ((b.1 : ℤ) - ((g ⟨1, by omega⟩).1 : ℤ), (b.2 : ℤ) - ((g ⟨1, by omega⟩).2 : ℤ)) ≠ (0, 0) := fun h => hne1
                        (Prod.ext (Fin.ext (by have := congrArg Prod.fst h; omega)) (Fin.ext (by have := congrArg Prod.snd h; omega)))
                      exact primVec_rInf_eq_of_det2_zero hv1 hv2 (by unfold det2; dsimp only; ring)
                    exact Finset.mem_biUnion.mpr ⟨g ⟨1, by omega⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT0⟩, hNeg'.symm ▸ hT1⟩,
                      Finset.mem_filter.mpr ⟨hg, rfl⟩⟩
                  exact le_trans (Finset.card_le_card hSub') Finset.card_biUnion_le
                have hFib' : ∀ z₁ ∈ S_cone, (G.filter fun g => g ⟨1, by omega⟩ = z₁).card ≤
                    ((primLinePts b z₁).filter fun w₁ => w₁ ≠ b).card := fun z₁ _ => by
                  have hInj' : Set.InjOn (fun g : Fin (2 * r' - 1) → Fin n × Fin n => g ⟨2, by omega⟩)
                      ((G.filter fun g => g ⟨1, by omega⟩ = z₁) : Set _) := by
                    intro g₁ hg₁ g₂ hg₂ hEq
                    have h1 := (Finset.mem_filter.mp hg₁).2; have h2 := (Finset.mem_filter.mp hg₂).2
                    have h01 : g₁ ⟨0, by omega⟩ = x₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hg₁).1).2 ⟨0, by omega⟩ hPT0
                    have h02 : g₂ ⟨0, by omega⟩ = x₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hg₂).1).2 ⟨0, by omega⟩ hPT0
                    funext i
                    have hi : i.1 < 3 := by have := i.2; omega
                    rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h0i | h1i | h2i
                    · have : i = ⟨0, by omega⟩ := Fin.ext h0i; rw [this, h01, h02]
                    · have : i = ⟨1, by omega⟩ := Fin.ext h1i; rw [this, h1, h2]
                    · have : i = ⟨2, by omega⟩ := Fin.ext h2i; rw [this]; exact hEq
                  have hImg' : (G.filter fun g => g ⟨1, by omega⟩ = z₁).image (fun g => g ⟨2, by omega⟩) ⊆
                      (primLinePts b z₁).filter fun w₁ => w₁ ≠ b := by
                    intro w hw; rcases Finset.mem_image.mp hw with ⟨g, hg, rfl⟩
                    have hGg := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1).2
                    have hg1 := (Finset.mem_filter.mp hg).2
                    have hC := (hGg.2.2.1 ⟨1, by omega⟩).1
                    simp only [bridgeExt, Fin.val_mk, mul_one, show (2 : ℕ) - 1 = 1 by decide,
                      show (2 : ℕ) + 1 = 3 by decide, show (3 : ℕ) - 1 = 2 by decide,
                      show (2 : ℕ) + 2 = 4 by decide,
                      ↓reduceDIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 2 * r' by omega,
                      show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 2 * r' by omega,
                      show (4 : ℕ) = 2 * r' by omega, show (4 : ℕ) ≠ 0 by omega, show 2 * r' ≠ 0 by omega] at hC
                    rw [hg1] at hC
                    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (collinear_symm_123 hC).2.2.2.2⟩,
                      (hGg.2.1 ⟨2, by omega⟩).2⟩
                  rw [← Finset.card_image_of_injOn hInj']; exact Finset.card_le_card hImg'
                exact_mod_cast le_trans hP' (Finset.sum_le_sum hFib')
              have hCone := card_cone_pairs_le hn1 hRB2 hp2x hNotColB
              have hEucGe : (RB2 : ℝ) ≤ rEuclid (primVec ((x₀.1 : ℤ) - (p.2.1 : ℤ), (x₀.2 : ℤ) - (p.2.2 : ℤ))) :=
                le_trans (by exact_mod_cast hHS0.le) (rInfVec_le_rEuclid _)
              have hBr : 1 / (RB2 : ℝ) + (4 * Real.log (n : ℝ) + 6) /
                  rEuclid (primVec ((x₀.1 : ℤ) - (p.2.1 : ℤ), (x₀.2 : ℤ) - (p.2.2 : ℤ))) ≤
                  10 * Real.log (n : ℝ) / (RB2 : ℝ) := by
                have h2 := div_le_div_of_nonneg_left (by linarith : 0 ≤ 4 * Real.log (n : ℝ) + 6) hRB2Pos hEucGe
                have h3 : 1 / (RB2 : ℝ) + (4 * Real.log (n : ℝ) + 6) / (RB2 : ℝ) = (4 * Real.log (n : ℝ) + 7) / (RB2 : ℝ) := by ring
                have h4 := div_le_div_of_nonneg_right (by linarith : 4 * Real.log (n : ℝ) + 7 ≤ 10 * Real.log (n : ℝ)) hRB2Pos.le
                linarith
              calc (G.card : ℝ)
                  ≤ 3 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * (10 * Real.log (n : ℝ) / (RB2 : ℝ)) :=
                    le_trans (le_trans hGCard hCone) (mul_le_mul_of_nonneg_left hBr (by positivity))
                _ ≤ 16000 * (24 : ℝ) ^ (r' - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                      (Real.log (n : ℝ)) ^ r' * ((n : ℝ) ^ (2 * r' - 2 - P_tail.card)) / (RB2 : ℝ) := by
                    rw [hPTCard, show r' - 2 = 0 by omega, show 2 * r' - 2 - 1 = 1 by omega, hr'Eq]
                    simp only [pow_zero, mul_one, pow_one]
                    rw [← mul_div_assoc]
                    apply div_le_div_of_nonneg_right _ hRB2Pos.le
                    have hSq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
                    have hBaseNN : 0 ≤ (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) := by positivity
                    nlinarith [mul_le_mul_of_nonneg_left hSq hBaseNN]
        have hExpEq : 2 * r0 - 2 - P_pin.card = (2 * r' - 2 - P_tail.card) + 2 := by
          have : P_tail.card ≤ r' := le_trans (Finset.card_le_univ _) (by simp)
          omega
        have hPow24 : (24 : ℝ) ^ (r0 - 2) = 24 * (24 : ℝ) ^ (r' - 2) := by
          rw [show r0 - 2 = (r' - 2) + 1 by omega, pow_succ]; ring
        have hPowLog : (Real.log (n : ℝ)) ^ r0 = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ r' := by
          rw [show r0 = r' + 1 by omega, pow_succ]; ring
        have hPowN : (n : ℝ) ^ (2 * r0 - 2 - P_pin.card) = ((n : ℝ) ^ 2) * (n : ℝ) ^ (2 * r' - 2 - P_tail.card) := by
          rw [hExpEq, pow_add]; ring
        calc (F.card : ℝ)
            ≤ ∑ _p ∈ Pairs, (16000 * (24 : ℝ) ^ (r' - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                (Real.log (n : ℝ)) ^ r' * ((n : ℝ) ^ (2 * r' - 2 - P_tail.card)) / (RB2 : ℝ)) :=
              le_trans hPart (Finset.sum_le_sum fun p hp => le_trans (hFibSub p hp) (hTailBound p hp))
          _ = (Pairs.card : ℝ) * (16000 * (24 : ℝ) ^ (r' - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                (Real.log (n : ℝ)) ^ r' * ((n : ℝ) ^ (2 * r' - 2 - P_tail.card)) / (RB2 : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) * (16000 * (24 : ℝ) ^ (r' - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                (Real.log (n : ℝ)) ^ r' * ((n : ℝ) ^ (2 * r' - 2 - P_tail.card)) / (RB2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hPairsCard (by positivity)
          _ = 16000 * (24 : ℝ) ^ (r0 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                (Real.log (n : ℝ)) ^ r0 * ((n : ℝ) ^ (2 * r0 - 2 - P_pin.card)) / (RB2 : ℝ) := by
              rw [hPow24, hPowLog, hPowN]; ring

/-- Helper: exact `≤ 4 * (2 * n / (bdyLineHeight L + 1))` cardinality bound on `bdyLinePts L`! -/
lemma card_bdyLinePts_le_four_mul {n RB2 R_bdy : ℕ} (hRB2 : 1 ≤ RB2)
    {L : Band3BdyLineIdx n} (hVal : IsValidBdyLine RB2 R_bdy L) (hHLe : bdyLineHeight L ≤ n) :
    ((bdyLinePts L).card : ℝ) ≤ 4 * (2 * (n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) := by
  have hHGe2 : 2 ≤ bdyLineHeight L := by have := hVal.2.1; omega
  have hHP1 : (0 : ℝ) < (bdyLineHeight L : ℝ) + 1 := by positivity
  have hSubPos : (0 : ℝ) < ((bdyLineHeight L - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := card_primLinePts_le_of_rInf_gt (n := n) (RB2 := bdyLineHeight L - 1) (by omega) hVal.1
    (by have h2' : 2 ≤ rInfVec (primVec ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ))) := hHGe2
        unfold bdyLineHeight Process.toZ; dsimp only; omega)
  have hSub3 : (bdyLineHeight L : ℝ) + 1 ≤ 3 * ((bdyLineHeight L - 1 : ℕ) : ℝ) := by
    have hC : ((bdyLineHeight L - 1 : ℕ) : ℝ) = (bdyLineHeight L : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hC]; have : (2 : ℝ) ≤ (bdyLineHeight L : ℝ) := (by exact_mod_cast hHGe2); linarith
  have h1Le : (1 : ℝ) ≤ 2 * (n : ℝ) / ((bdyLineHeight L : ℝ) + 1) := by
    rw [le_div_iff₀ hHP1]
    have hA : (bdyLineHeight L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hHLe
    have hB : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  have h2Div : 2 * (n : ℝ) / ((bdyLineHeight L - 1 : ℕ) : ℝ) ≤ 6 * (n : ℝ) / ((bdyLineHeight L : ℝ) + 1) := by
    rw [div_le_div_iff₀ hSubPos hHP1]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hPtsEq : bdyLinePts L = primLinePts L.1 L.2 := rfl
  rw [hPtsEq]
  have hEq : 4 * (2 * (n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) =
      6 * (n : ℝ) / ((bdyLineHeight L : ℝ) + 1) + 2 * (n : ℝ) / ((bdyLineHeight L : ℝ) + 1) := by ring
  linarith

/-- Helper: every `f ∈ conResGeo r` restricts to `geoSegFamily RB2 r.pathLen (f 0) (f (2*r.pathLen))`! -/
private lemma conResGeo_proj_mem_geoSeg {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M : ℕ) (hM3 : 3 ≤ M)
    (r : ConResIdx n R0 M_dir m_micro D₀ M)
    {f : Fin (2 * r.pathLen + 1) → Fin n × Fin n}
    (hf : f ∈ conResGeo hn R0 M_dir RB2 R_bdy hm D₀ r) :
    let m := r.pathLen
    let g : Fin (2 * m - 1) → Fin n × Fin n := fun i => f ⟨i.1 + 1, by have := i.2; omega⟩
    f (spineSlot (0 : Fin (m + 1))) ≠ f (spineSlot (Fin.last m)) ∧
    g ∈ geoSegFamily RB2 m (f (spineSlot (0 : Fin (m + 1)))) (f (spineSlot (Fin.last m))) := by
  intro m g
  have hm1 : 1 ≤ m := by cases r <;> dsimp [m, ConResIdx.pathLen] <;> omega
  rcases (Finset.mem_filter.mp hf).2 with ⟨hInj, _, _, _, hTrip, hDist⟩
  have hNeEnds : f (spineSlot (0 : Fin (m + 1))) ≠ f (spineSlot (Fin.last m)) := fun h => by
    have := congrArg Fin.val (hInj h); simp only [spineSlot, Fin.val_zero, Fin.val_mk, Fin.val_last] at this; omega
  refine ⟨hNeEnds, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩⟩
  · intro i₁ i₂ hEq; have := congrArg Fin.val (hInj hEq); dsimp at this; exact Fin.ext (by omega)
  · intro i
    refine ⟨fun hEq => ?_, fun hEq => ?_⟩
    · have := congrArg Fin.val (hInj hEq); simp only [spineSlot, Fin.val_zero, Fin.val_mk, Fin.val_last] at this; omega
    · have := congrArg Fin.val (hInj hEq); dsimp [spineSlot] at this; have := i.2; omega
  · intro j
    have hExt : ∀ k : Fin (2 * m + 1), bridgeExt (f (spineSlot (0 : Fin (m + 1)))) (f (spineSlot (Fin.last m))) g k = f k := fun k => by
      unfold bridgeExt g
      by_cases h0 : k.1 = 0
      · rw [dif_pos h0]; congr 1; exact Fin.ext (by change 0 = k.1; omega)
      · by_cases hL : k.1 = 2 * m
        · rw [dif_neg h0, dif_pos hL]; congr 1; exact Fin.ext (by change 2 * m = k.1; omega)
        · rw [dif_neg h0, dif_neg hL]; congr 1; exact Fin.ext (by dsimp; omega)
    simp only [hExt]; exact hTrip j
  · intro j₁ j₂ hne
    have hExt : ∀ k : Fin (2 * m + 1), bridgeExt (f (spineSlot (0 : Fin (m + 1)))) (f (spineSlot (Fin.last m))) g k = f k := fun k => by
      unfold bridgeExt g
      by_cases h0 : k.1 = 0
      · rw [dif_pos h0]; congr 1; exact Fin.ext (by change 0 = k.1; omega)
      · by_cases hL : k.1 = 2 * m
        · rw [dif_neg h0, dif_pos hL]; congr 1; exact Fin.ext (by change 2 * m = k.1; omega)
        · rw [dif_neg h0, dif_neg hL]; congr 1; exact Fin.ext (by dsimp; omega)
    simp only [hExt]; exact hDist j₁ j₂ hne

/-- **UNIFIED STATIC `ConResIdx` CARDINALITY & `1 / RB2` MIDPOINT-PINNING BOUNDS**:
    For ALL 3 tiers (`tier0`, `tier1`, `tier2`) at `M ≥ 5`, `n ≥ 8`, `1 ≤ RB2 ≤ n`:
    1. Unpinned: `|(conResGeo r)| ≤ 600 * 24^M * conResGeoFloor r`;
    2. Pinned (`P_pin.Nonempty`): `|{(f ∈ conResGeo r) | ∀ j ∈ P_pin, f (midSlot j) = ψ_mid j}| ≤ 600 * 24^M * conResGeoFloor r * n^{-|P_pin|} / RB2`! -/
theorem card_conResGeo_bounds {n : ℕ} (hn8 : 8 ≤ n) (R0 M_dir RB2 R_bdy : ℕ)
    (hRB2 : 1 ≤ RB2) (hRB2Le : RB2 ≤ n) {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M : ℕ) (hM5 : 5 ≤ M)
    (r : ConResIdx n R0 M_dir m_micro D₀ M) :
    (((conResGeo (by omega : 0 < n) R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) ≤
      600 * (24 : ℝ) ^ M * conResGeoFloor r) ∧
    (∀ (P_pin : Finset (Fin r.pathLen)), P_pin.Nonempty →
      ∀ (ψ_mid : Fin r.pathLen → Fin n × Fin n),
        (((conResGeo (by omega : 0 < n) R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            ∀ j ∈ P_pin, f (midSlot j) = ψ_mid j).card : ℝ) ≤
          600 * (24 : ℝ) ^ M * conResGeoFloor r / (((n : ℝ) ^ P_pin.card) * (RB2 : ℝ))) := by
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  -- Helper: bound `geoSeg` card for a fixed endpoint pair `(a, b)` for BOTH unpinned & pinned!
  have hFibCard : ∀ (P_pin : Finset (Fin r.pathLen)) (ψ_mid : Fin r.pathLen → Fin n × Fin n)
      (a b : Fin n × Fin n),
      (((conResGeo hn R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ j ∈ P_pin, f (midSlot j) = ψ_mid j) ∧
          f (spineSlot (0 : Fin (r.pathLen + 1))) = a ∧
          f (spineSlot (Fin.last r.pathLen)) = b).card : ℝ) ≤
        if P_pin.Nonempty then
          16000 * (24 : ℝ) ^ (r.pathLen - 2) * (tauMax (4 * n ^ 2) : ℝ) *
            (Real.log (n : ℝ)) ^ r.pathLen * ((n : ℝ) ^ (2 * r.pathLen - 2 - P_pin.card)) / (RB2 : ℝ)
        else
          16000 * (24 : ℝ) ^ (r.pathLen - 2) * (tauMax (4 * n ^ 2) : ℝ) *
            (Real.log (n : ℝ)) ^ r.pathLen * ((n : ℝ) ^ (2 * r.pathLen - 2)) := by
    intro P_pin ψ_mid a b
    let m := r.pathLen
    have hm3 : 3 ≤ m := by cases r <;> dsimp [m, ConResIdx.pathLen] <;> omega
    set F := (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      (∀ j ∈ P_pin, f (midSlot j) = ψ_mid j) ∧
      f (spineSlot (0 : Fin (m + 1))) = a ∧ f (spineSlot (Fin.last m)) = b
    by_cases hEmp : F = ∅
    · rw [hEmp, Finset.card_empty, Nat.cast_zero]; split_ifs <;> positivity
    · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
      have h0End := (Finset.mem_filter.mp hf₀).2.2
      have hab : a ≠ b := h0End.1 ▸ h0End.2 ▸ (conResGeo_proj_mem_geoSeg hn R0 M_dir RB2 R_bdy hm D₀ M (by omega) r
        (Finset.mem_filter.mp hf₀).1).1
      let proj : (Fin (2 * m + 1) → Fin n × Fin n) → (Fin (2 * m - 1) → Fin n × Fin n) :=
        fun f i => f ⟨i.1 + 1, by have := i.2; omega⟩
      have hInj : Set.InjOn proj (F : Set _) := by
        intro f₁ hf₁ f₂ hf₂ hEq
        have h1 := (Finset.mem_filter.mp hf₁).2.2; have h2 := (Finset.mem_filter.mp hf₂).2.2
        funext i
        by_cases h0i : i.1 = 0
        · have : i = spineSlot (0 : Fin (m + 1)) := Fin.ext (by simpa [spineSlot] using h0i); rw [this, h1.1, h2.1]
        · by_cases hLi : i.1 = 2 * m
          · have : i = spineSlot (Fin.last m) := Fin.ext (by simpa [spineSlot] using hLi); rw [this, h1.2, h2.2]
          · have hIdx : (⟨(⟨i.1 - 1, by have := i.2; omega⟩ : Fin (2 * m - 1)).1 + 1, by have := i.2; omega⟩ : Fin (2 * m + 1)) = i :=
              Fin.ext (by dsimp; omega)
            have hT := congrFun hEq ⟨i.1 - 1, by have := i.2; omega⟩
            dsimp only [proj] at hT; rwa [hIdx] at hT
      have hSub : F.image proj ⊆ (geoSegFamily RB2 m a b).filter fun g =>
          ∀ j ∈ P_pin, g ⟨2 * j.1, by have := j.2; omega⟩ = ψ_mid j := by
        intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfG, hfP, hfa, hfb⟩
        have hM := (conResGeo_proj_mem_geoSeg hn R0 M_dir RB2 R_bdy hm D₀ M (by omega) r hfG).2
        rw [hfa, hfb] at hM
        exact Finset.mem_filter.mpr ⟨hM, fun j hj => hfP j hj⟩
      have hCardLe : F.card ≤ ((geoSegFamily RB2 m a b).filter fun g =>
          ∀ j ∈ P_pin, g ⟨2 * j.1, by have := j.2; omega⟩ = ψ_mid j).card := by
        rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
      split_ifs with hNE
      · exact le_trans (by exact_mod_cast hCardLe) (card_geoSeg_pin_rb2_le hn8 hRB2 hRB2Le m hm3 a b hab P_pin hNE ψ_mid)
      · have hPEmp : P_pin = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNE
        have hC := card_geoSeg_pin_le (RB2 := RB2) hn8 hRB2 m (by omega) a b hab P_pin ψ_mid
        rw [if_neg (by omega : m ≠ 1), hPEmp, Finset.card_empty, Nat.sub_zero] at hC
        rw [hPEmp] at hCardLe
        exact le_trans (by exact_mod_cast hCardLe) hC
  -- Common algebraic simplification `500 * τ_max * n² * (ln n)² * (n² ln n)^(m - 2) = 500 * τ_max * (ln n)^m * n^(2 m - 2)`:
  have hFloorAlg : ∀ k : ℕ, 2 ≤ k →
      500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
        (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (k - 2) =
      500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ k * ((n : ℝ) ^ (2 * k - 2)) := fun k hk => by
    rw [mul_pow, ← pow_mul]
    have h1 : (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ (k - 2) = (Real.log (n : ℝ)) ^ k := by
      rw [← pow_add, show 2 + (k - 2) = k by omega]
    have h2 : (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * (k - 2)) = (n : ℝ) ^ (2 * k - 2) := by
      rw [← pow_add, show 2 + 2 * (k - 2) = 2 * k - 2 by omega]
    calc 500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
            ((n : ℝ) ^ (2 * (k - 2)) * (Real.log (n : ℝ)) ^ (k - 2))
        = 500 * (tauMax (4 * n ^ 2) : ℝ) * ((Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ (k - 2)) *
            ((n : ℝ) ^ 2 * (n : ℝ) ^ (2 * (k - 2))) := by ring
      _ = _ := by rw [h1, h2]
  have hPowSub : ∀ (k p : ℕ), p ≤ 2 * k - 2 →
      ((n : ℝ) ^ (2 * k - 2 - p)) = ((n : ℝ) ^ (2 * k - 2)) / ((n : ℝ) ^ p) := fun k p hp => by
    rw [eq_div_iff (pow_ne_zero p hnPos.ne'), ← pow_add, Nat.sub_add_cancel hp]
  have hBdyHLe : ∀ L : Band3BdyLineIdx n, bdyLineHeight L ≤ n := fun L => by
    unfold bdyLineHeight Process.toZ rInfVec
    have hG := mul_primVec_eq ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ))
    by_cases h0 : ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ)) = (0, 0)
    · rw [h0]; simp [primVec]
    · have hg : 1 ≤ gcdVec ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ)) :=
        gcdVec_pos_of_ne_zero h0
      have h1 : (primVec ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ))).1.natAbs ≤ n := by
        have hM := congrArg (fun x : ℤ => x.natAbs) (congrArg Prod.fst hG)
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at hM
        have hLe := Nat.le_mul_of_pos_left (primVec ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ))).1.natAbs hg
        have hB : ((L.2.1 : ℤ) - (L.1.1 : ℤ)).natAbs ≤ n := by have := L.1.1.2; have := L.2.1.2; omega
        omega
      have h2 : (primVec ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ))).2.natAbs ≤ n := by
        have hM := congrArg (fun x : ℤ => x.natAbs) (congrArg Prod.snd hG)
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at hM
        have hLe := Nat.le_mul_of_pos_left (primVec ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ))).2.natAbs hg
        have hB : ((L.2.2 : ℤ) - (L.1.2 : ℤ)).natAbs ≤ n := by have := L.1.2.2; have := L.2.2.2; omega
        omega
      exact max_le h1 h2
  -- Prove both unpinned and pinned uniformly by cases on `r`:
  have hMain : ∀ (P_pin : Finset (Fin r.pathLen)) (ψ_mid : Fin r.pathLen → Fin n × Fin n),
      (((conResGeo hn R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          ∀ j ∈ P_pin, f (midSlot j) = ψ_mid j).card : ℝ) ≤
        if P_pin.Nonempty then
          600 * (24 : ℝ) ^ M * conResGeoFloor r / (((n : ℝ) ^ P_pin.card) * (RB2 : ℝ))
        else 600 * (24 : ℝ) ^ M * conResGeoFloor r := by
    intro P_pin ψ_mid
    have hPLe : P_pin.card ≤ r.pathLen := le_trans (Finset.card_le_univ _) (by simp)
    have h24Le : (24 : ℝ) ^ (r.pathLen - 2) ≤ (24 : ℝ) ^ M :=
      pow_le_pow_right₀ (by norm_num) (by cases r <;> dsimp [ConResIdx.pathLen] <;> omega)
    cases r with
    | tier0 v z T =>
      dsimp only [ConResIdx.pathLen] at hPLe h24Le
      have hEq : ((conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 v z T)).filter fun f =>
            ∀ j ∈ P_pin, f (midSlot j) = ψ_mid j) =
          (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 v z T)).filter fun f =>
            (∀ j ∈ P_pin, f (midSlot j) = ψ_mid j) ∧
            f (spineSlot (0 : Fin (M + 1))) = v ∧ f (spineSlot (Fin.last M)) = z := by
        ext f; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, (Finset.mem_filter.mp h1).2.2.1.2⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
      rw [hEq]
      have hF : (((conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 v z T)).filter fun f =>
            (∀ j ∈ P_pin, f (midSlot j) = ψ_mid j) ∧
            f (spineSlot (0 : Fin (M + 1))) = v ∧ f (spineSlot (Fin.last M)) = z).card : ℝ) ≤
          if P_pin.Nonempty then
            16000 * (24 : ℝ) ^ (M - 2) * (tauMax (4 * n ^ 2) : ℝ) *
              (Real.log (n : ℝ)) ^ M * ((n : ℝ) ^ (2 * M - 2 - P_pin.card)) / (RB2 : ℝ)
          else
            16000 * (24 : ℝ) ^ (M - 2) * (tauMax (4 * n ^ 2) : ℝ) *
              (Real.log (n : ℝ)) ^ M * ((n : ℝ) ^ (2 * M - 2)) := hFibCard P_pin ψ_mid v z
      dsimp only [conResGeoFloor]; rw [hFloorAlg M (by omega)]
      split_ifs at hF ⊢ with hNE
      · rw [hPowSub M P_pin.card (le_trans hPLe (by omega))] at hF
        refine le_trans hF ?_
        have hAlg : 16000 * (24 : ℝ) ^ (M - 2) * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ M *
            ((n : ℝ) ^ (2 * M - 2) / (n : ℝ) ^ P_pin.card) / (RB2 : ℝ) =
            32 * (24 : ℝ) ^ (M - 2) * (500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ M * (n : ℝ) ^ (2 * M - 2)) /
              ((n : ℝ) ^ P_pin.card * (RB2 : ℝ)) := by ring
        rw [hAlg]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hC : 32 * (24 : ℝ) ^ (M - 2) ≤ 600 * (24 : ℝ) ^ M := by have : (0 : ℝ) ≤ (24 : ℝ) ^ M := (by positivity); linarith [h24Le]
        exact mul_le_mul_of_nonneg_right hC (by positivity)
      · refine le_trans hF ?_
        have hAlg : 16000 * (24 : ℝ) ^ (M - 2) * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ M * (n : ℝ) ^ (2 * M - 2) =
            32 * (24 : ℝ) ^ (M - 2) * (500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ M * (n : ℝ) ^ (2 * M - 2)) := by ring
        rw [hAlg]
        have hC : 32 * (24 : ℝ) ^ (M - 2) ≤ 600 * (24 : ℝ) ^ M := by have : (0 : ℝ) ≤ (24 : ℝ) ^ M := (by positivity); linarith [h24Le]
        exact mul_le_mul_of_nonneg_right hC (by positivity)
    | tier1 L₁ z T =>
      dsimp only [ConResIdx.pathLen] at hPLe h24Le
      set F := (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T)).filter fun f =>
        ∀ j ∈ P_pin, f (midSlot j) = ψ_mid j
      by_cases hEmp : F = ∅
      · rw [hEmp, Finset.card_empty, Nat.cast_zero]; dsimp only [conResGeoFloor]; split_ifs <;> positivity
      · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
        have hVal1 : IsValidBdyLine RB2 R_bdy L₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.1.1
        have hL1Card := card_bdyLinePts_le_four_mul hRB2 hVal1 (hBdyHLe L₁)
        have hPart : (F.card : ℝ) ≤ ∑ a ∈ bdyLinePts L₁,
            (((conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T)).filter fun f =>
                (∀ j ∈ P_pin, f (midSlot j) = ψ_mid j) ∧
                f (spineSlot (0 : Fin ((M - 1) + 1))) = a ∧ f (spineSlot (Fin.last (M - 1))) = z).card : ℝ) := by
          have hSub : F ⊆ (bdyLinePts L₁).biUnion (fun a =>
              (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T)).filter fun f =>
                (∀ j ∈ P_pin, f (midSlot j) = ψ_mid j) ∧
                f (spineSlot (0 : Fin ((M - 1) + 1))) = a ∧ f (spineSlot (Fin.last (M - 1))) = z) := by
            intro f hf
            have hBdy := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.1
            exact Finset.mem_biUnion.mpr ⟨f (spineSlot (0 : Fin ((M - 1) + 1))), hBdy.2.1,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2, rfl, hBdy.2.2.1⟩⟩
          exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
        dsimp only [conResGeoFloor]
        have hF1 : 500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
            (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 3) =
            500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2)) := by
          simpa [show M - 1 - 2 = M - 3 by omega] using hFloorAlg (M - 1) (by omega)
        have hFloorEq : (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) *
            (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 3) =
            (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
            (500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2))) := by
          rw [← hF1]; ring
        rw [hFloorEq]
        split_ifs with hNE
        · have hSum : (F.card : ℝ) ≤ (4 * (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1))) *
              (16000 * (24 : ℝ) ^ (M - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2 - P_pin.card)) / (RB2 : ℝ)) := by
            calc (F.card : ℝ)
                ≤ ∑ _a ∈ bdyLinePts L₁, (16000 * (24 : ℝ) ^ (M - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                    (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2 - P_pin.card)) / (RB2 : ℝ)) :=
                  le_trans hPart (Finset.sum_le_sum fun a _ => by have hF := hFibCard P_pin ψ_mid a z; rw [if_pos hNE] at hF; exact hF)
              _ = ((bdyLinePts L₁).card : ℝ) * (16000 * (24 : ℝ) ^ (M - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                    (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2 - P_pin.card)) / (RB2 : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (4 * (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1))) * (16000 * (24 : ℝ) ^ (M - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                    (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2 - P_pin.card)) / (RB2 : ℝ)) :=
                  mul_le_mul_of_nonneg_right hL1Card (by positivity)
          rw [hPowSub (M - 1) P_pin.card (le_trans hPLe (by omega))] at hSum
          refine le_trans hSum ?_
          have hAlg : (4 * (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1))) *
              (16000 * (24 : ℝ) ^ (M - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 1) *
                ((n : ℝ) ^ (2 * (M - 1) - 2) / (n : ℝ) ^ P_pin.card) / (RB2 : ℝ)) =
              128 * (24 : ℝ) ^ (M - 1 - 2) * ((2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
                (500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 1) * (n : ℝ) ^ (2 * (M - 1) - 2))) /
                ((n : ℝ) ^ P_pin.card * (RB2 : ℝ)) := by ring
          rw [hAlg]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hC : 128 * (24 : ℝ) ^ (M - 1 - 2) ≤ 600 * (24 : ℝ) ^ M := by have : (0 : ℝ) ≤ (24 : ℝ) ^ M := (by positivity); linarith [h24Le]
          exact mul_le_mul_of_nonneg_right hC (by positivity)
        · have hSum : (F.card : ℝ) ≤ (4 * (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1))) *
              (16000 * (24 : ℝ) ^ (M - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2))) := by
            calc (F.card : ℝ)
                ≤ ∑ _a ∈ bdyLinePts L₁, (16000 * (24 : ℝ) ^ (M - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                    (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2))) :=
                  le_trans hPart (Finset.sum_le_sum fun a _ => by have hF := hFibCard P_pin ψ_mid a z; rw [if_neg hNE] at hF; exact hF)
              _ = ((bdyLinePts L₁).card : ℝ) * (16000 * (24 : ℝ) ^ (M - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                    (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (4 * (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1))) * (16000 * (24 : ℝ) ^ (M - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                    (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2))) :=
                  mul_le_mul_of_nonneg_right hL1Card (by positivity)
          refine le_trans hSum ?_
          have hAlg : (4 * (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1))) *
              (16000 * (24 : ℝ) ^ (M - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 1) *
                (n : ℝ) ^ (2 * (M - 1) - 2)) =
              128 * (24 : ℝ) ^ (M - 1 - 2) * ((2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
                (500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 1) * (n : ℝ) ^ (2 * (M - 1) - 2))) := by ring
          rw [hAlg]
          have hC : 128 * (24 : ℝ) ^ (M - 1 - 2) ≤ 600 * (24 : ℝ) ^ M := by have : (0 : ℝ) ≤ (24 : ℝ) ^ M := (by positivity); linarith [h24Le]
          exact mul_le_mul_of_nonneg_right hC (by positivity)
    | tier2 L₁ L₂ T =>
      dsimp only [ConResIdx.pathLen] at hPLe h24Le
      set F := (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T)).filter fun f =>
        ∀ j ∈ P_pin, f (midSlot j) = ψ_mid j
      by_cases hEmp : F = ∅
      · rw [hEmp, Finset.card_empty, Nat.cast_zero]; dsimp only [conResGeoFloor]; split_ifs <;> positivity
      · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
        have hVal1 : IsValidBdyLine RB2 R_bdy L₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.1.1
        have hVal2 : IsValidBdyLine RB2 R_bdy L₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.1.2.1
        have hL12Card : (((bdyLinePts L₁ ×ˢ bdyLinePts L₂).card : ℝ)) ≤
            32 * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) := by
          rw [Finset.card_product, Nat.cast_mul]
          have h1 := card_bdyLinePts_le_four_mul hRB2 hVal1 (hBdyHLe L₁)
          have h2 := card_bdyLinePts_le_four_mul hRB2 hVal2 (hBdyHLe L₂)
          calc ((bdyLinePts L₁).card : ℝ) * ((bdyLinePts L₂).card : ℝ)
              ≤ (4 * (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1))) *
                (4 * (2 * (n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1))) :=
                mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
            _ = _ := by
                have h1p : (bdyLineHeight L₁ : ℝ) + 1 ≠ 0 := by positivity
                have h2p : (bdyLineHeight L₂ : ℝ) + 1 ≠ 0 := by positivity
                field_simp [h1p, h2p] <;> ring
        have hPart : (F.card : ℝ) ≤ ∑ ab ∈ bdyLinePts L₁ ×ˢ bdyLinePts L₂,
            (((conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T)).filter fun f =>
                (∀ j ∈ P_pin, f (midSlot j) = ψ_mid j) ∧
                f (spineSlot (0 : Fin ((M - 2) + 1))) = ab.1 ∧ f (spineSlot (Fin.last (M - 2))) = ab.2).card : ℝ) := by
          have hSub : F ⊆ (bdyLinePts L₁ ×ˢ bdyLinePts L₂).biUnion (fun ab =>
              (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T)).filter fun f =>
                (∀ j ∈ P_pin, f (midSlot j) = ψ_mid j) ∧
                f (spineSlot (0 : Fin ((M - 2) + 1))) = ab.1 ∧ f (spineSlot (Fin.last (M - 2))) = ab.2) := by
            intro f hf
            have hBdy := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.1
            exact Finset.mem_biUnion.mpr ⟨(f (spineSlot (0 : Fin ((M - 2) + 1))), f (spineSlot (Fin.last (M - 2)))),
              Finset.mem_product.mpr ⟨hBdy.2.2.1, hBdy.2.2.2.1⟩,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2, rfl, rfl⟩⟩
          exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
        dsimp only [conResGeoFloor]
        have hF2 : 500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
            (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 4) =
            500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2)) := by
          simpa [show M - 2 - 2 = M - 4 by omega] using hFloorAlg (M - 2) (by omega)
        have hFloorEq : (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
            500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
              (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 4) =
            (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
            (500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2))) := by
          rw [← hF2]; ring
        rw [hFloorEq]
        have h24T2 : 1024 * (24 : ℝ) ^ (M - 2 - 2) ≤ 600 * (24 : ℝ) ^ M := by
          have hP : (24 : ℝ) ^ M = 24 ^ 4 * (24 : ℝ) ^ (M - 2 - 2) := by
            rw [← pow_add, show 4 + (M - 2 - 2) = M by omega]
          rw [hP]; have : (0 : ℝ) ≤ (24 : ℝ) ^ (M - 2 - 2) := (by positivity); nlinarith
        split_ifs with hNE
        · have hSum : (F.card : ℝ) ≤ (32 * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)))) *
              (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2 - P_pin.card)) / (RB2 : ℝ)) := by
            calc (F.card : ℝ)
                ≤ ∑ _ab ∈ bdyLinePts L₁ ×ˢ bdyLinePts L₂, (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                    (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2 - P_pin.card)) / (RB2 : ℝ)) :=
                  le_trans hPart (Finset.sum_le_sum fun ab _ => by have hF := hFibCard P_pin ψ_mid ab.1 ab.2; rw [if_pos hNE] at hF; exact hF)
              _ = ((bdyLinePts L₁ ×ˢ bdyLinePts L₂).card : ℝ) * (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                    (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2 - P_pin.card)) / (RB2 : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (32 * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)))) *
                    (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                    (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2 - P_pin.card)) / (RB2 : ℝ)) :=
                  mul_le_mul_of_nonneg_right hL12Card (by positivity)
          rw [hPowSub (M - 2) P_pin.card (le_trans hPLe (by omega))] at hSum
          refine le_trans hSum ?_
          have hAlg : (32 * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)))) *
              (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 2) *
                ((n : ℝ) ^ (2 * (M - 2) - 2) / (n : ℝ) ^ P_pin.card) / (RB2 : ℝ)) =
              1024 * (24 : ℝ) ^ (M - 2 - 2) *
                ((2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
                (500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 2) * (n : ℝ) ^ (2 * (M - 2) - 2))) /
                ((n : ℝ) ^ P_pin.card * (RB2 : ℝ)) := by ring
          rw [hAlg]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right h24T2 (by positivity)
        · have hSum : (F.card : ℝ) ≤ (32 * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)))) *
              (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2))) := by
            calc (F.card : ℝ)
                ≤ ∑ _ab ∈ bdyLinePts L₁ ×ˢ bdyLinePts L₂, (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                    (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2))) :=
                  le_trans hPart (Finset.sum_le_sum fun ab _ => by have hF := hFibCard P_pin ψ_mid ab.1 ab.2; rw [if_neg hNE] at hF; exact hF)
              _ = ((bdyLinePts L₁ ×ˢ bdyLinePts L₂).card : ℝ) * (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                    (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (32 * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)))) *
                    (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                    (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2))) :=
                  mul_le_mul_of_nonneg_right hL12Card (by positivity)
          refine le_trans hSum ?_
          have hAlg : (32 * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)))) *
              (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 2) *
                (n : ℝ) ^ (2 * (M - 2) - 2)) =
              1024 * (24 : ℝ) ^ (M - 2 - 2) *
                ((2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
                (500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 2) * (n : ℝ) ^ (2 * (M - 2) - 2))) := by ring
          rw [hAlg]
          exact mul_le_mul_of_nonneg_right h24T2 (by positivity)
  refine ⟨?_, fun P_pin hNE ψ_mid => ?_⟩
  · have h := hMain ∅ (fun _ => (⟨0, hn⟩, ⟨0, hn⟩))
    simp only [Finset.not_nonempty_empty, ↓reduceIte, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, Finset.filter_true] at h
    exact h
  · have h := hMain P_pin ψ_mid; rwa [if_pos hNE] at h

/-- **STATIC TWO-ENDPOINT BAND-1 LINE PINNING (`card_geoSeg_band1_pin_le`)**:
    In `geoSegFamily RB2 m a b` (`m ≥ 4`, `a ≠ b`) with Band-1 pair exclusion `R0 < bdyLineHeight (f i, f j)`
    for all distinct non-endpoint pairs `¬ ((i = 0 ∧ j = 2*m) ∨ (i = 2*m ∧ j = 0))`, pinning ANY internal
    slot `iStar : Fin (2 * m - 1)` to a Band-1 line `l : PaperBand1LineIdx n R0` yields at most
    `35 * 16000 * 24^(m - 3) * (τ_max(4 n²))² * (ln n)^m * n^(2 m - 3)` realizations! -/
theorem card_geoSeg_band1_pin_le {n R0 RB2 : ℕ} (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2)
    (m : ℕ) (hm4 : 4 ≤ m) (a b : Fin n × Fin n) (hab : a ≠ b)
    (iStar : Fin (2 * m - 1)) (l : PaperBand1LineIdx n R0) :
    (((geoSegFamily RB2 m a b).filter fun f =>
        (∀ i j : Fin (2 * m + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m) → ¬ (i.1 = 2 * m ∧ j.1 = 0) →
          R0 < bdyLineHeight (bridgeExt a b f i, bridgeExt a b f j)) ∧
        f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
      35 * 16000 * (24 : ℝ) ^ (m - 3) * ((tauMax (4 * n ^ 2) : ℝ) ^ 2) *
        (Real.log (n : ℝ)) ^ m * ((n : ℝ) ^ (2 * m - 3)) := by
  have hn3 : 3 ≤ n := by omega
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hLeft : ∀ (k : ℕ) (a' b' : Fin n × Fin n), a' ≠ b' →
      ∀ (m' : ℕ) (hm' : k + 3 ≤ m') (iS : Fin (2 * m' - 1)), iS.1 / 2 = k →
        (((geoSegFamily RB2 m' a' b').filter fun f =>
            (∀ i j : Fin (2 * m' + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m') → ¬ (i.1 = 2 * m' ∧ j.1 = 0) →
              R0 < bdyLineHeight (bridgeExt a' b' f i, bridgeExt a' b' f j)) ∧
            f iS ∈ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
          35 * 16000 * (24 : ℝ) ^ (m' - 3) * ((tauMax (4 * n ^ 2) : ℝ) ^ 2) *
            (Real.log (n : ℝ)) ^ m' * ((n : ℝ) ^ (2 * m' - 3)) := by
    intro k
    induction k with
    | zero =>
      intro a' b' hab' m' hm' iS hiS
      set F := (geoSegFamily RB2 m' a' b').filter fun f =>
        (∀ i j : Fin (2 * m' + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m') → ¬ (i.1 = 2 * m' ∧ j.1 = 0) →
          R0 < bdyLineHeight (bridgeExt a' b' f i, bridgeExt a' b' f j)) ∧
        f iS ∈ latticeLinePts l.dir l.toLatticeIntercept
      let isSec : Bool := decide (iS.1 = 1)
      let Pairs := ((Finset.univ : Finset (Fin n × Fin n)) ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter fun p =>
        p.1 ≠ a' ∧ p.2 ≠ a' ∧ p.1 ≠ p.2 ∧
        Collinear (Process.toZ a') (Process.toZ p.1) (Process.toZ p.2) ∧
        RB2 < bdyLineHeight (a', p.2) ∧
        R0 < bdyLineHeight (a', if isSec then p.2 else p.1) ∧
        (if isSec then p.2 else p.1) ∈ latticeLinePts l.dir l.toLatticeIntercept
      have hPairsBd := card_band3Pairs_hitting_band1Line_le hn3 hRB2 l a' isSec
      let PairsNe := Pairs.filter fun p => p.2 ≠ b'
      have hPart : (F.card : ℝ) ≤ ∑ p ∈ PairsNe, ((F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2).card : ℝ) := by
        have hSub : F ⊆ PairsNe.biUnion (fun p => F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2) := by
          intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfG, hB1, hOnL⟩
          have hGf := (Finset.mem_filter.mp hfG).2
          have hS0 := hGf.2.2.1 ⟨0, by omega⟩
          simp only [bridgeExt, Fin.val_mk, mul_zero, zero_add, Nat.sub_self, show (2 : ℕ) - 1 = 1 by decide,
            ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * m' by omega,
            show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 2 * m' by omega] at hS0
          have h01 : f ⟨0, by omega⟩ ≠ f ⟨1, by omega⟩ := fun h => by
            have := congrArg Fin.val (hGf.1 h); dsimp at this; omega
          have hEqI : (if isSec then f ⟨1, by omega⟩ else f ⟨0, by omega⟩) = f iS := by
            dsimp only [isSec]; rcases (by omega : iS.1 = 0 ∨ iS.1 = 1) with h0 | h1
            · simp [h0]; congr 1; exact Fin.ext h0.symm
            · simp [h1]; congr 1; exact Fin.ext h1.symm
          have hB1' : R0 < bdyLineHeight (a', f iS) := by
            have h := hB1 ⟨0, by omega⟩ ⟨iS.1 + 1, by have := iS.2; omega⟩
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
              (by dsimp; have := iS.2; omega) (by dsimp; omega)
            simp only [bridgeExt, Fin.val_mk, ↓reduceDIte, show iS.1 + 1 ≠ 0 by omega,
              show iS.1 + 1 ≠ 2 * m' by have := iS.2; omega, Nat.add_sub_cancel, Fin.eta] at h
            exact h
          exact Finset.mem_biUnion.mpr ⟨(f ⟨0, by omega⟩, f ⟨1, by omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              (hGf.2.1 ⟨0, by omega⟩).1, (hGf.2.1 ⟨1, by omega⟩).1, h01, hS0.1, hS0.2, hEqI ▸ hB1', hEqI ▸ hOnL⟩,
              (hGf.2.1 ⟨1, by omega⟩).2⟩,
            Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hTailFib : ∀ p ∈ PairsNe, ((F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2).card : ℝ) ≤
          16000 * (24 : ℝ) ^ (m' - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
            (Real.log (n : ℝ)) ^ (m' - 1) * ((n : ℝ) ^ (2 * (m' - 1) - 2)) := fun p hp => by
        have hp2b : p.2 ≠ b' := (Finset.mem_filter.mp hp).2
        let tailOf : (Fin (2 * m' - 1) → Fin n × Fin n) → (Fin (2 * (m' - 1) - 1) → Fin n × Fin n) :=
          fun f i => f ⟨i.1 + 2, by have := i.2; omega⟩
        have hInj : Set.InjOn tailOf ((F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2) : Set _) := by
          intro f₁ hf₁ f₂ hf₂ hEq
          have h1 := (Finset.mem_filter.mp hf₁).2; have h2 := (Finset.mem_filter.mp hf₂).2
          funext i
          by_cases h0i : i.1 = 0
          · have : i = ⟨0, by omega⟩ := Fin.ext h0i; rw [this, h1.1, h2.1]
          · by_cases h1i : i.1 = 1
            · have : i = ⟨1, by omega⟩ := Fin.ext h1i; rw [this, h1.2, h2.2]
            · have hIdx : (⟨(⟨i.1 - 2, by have := i.2; omega⟩ : Fin (2 * (m' - 1) - 1)).1 + 2, by have := i.2; omega⟩ : Fin (2 * m' - 1)) = i :=
                Fin.ext (by dsimp; omega)
              have hT := congrFun hEq ⟨i.1 - 2, by have := i.2; omega⟩
              dsimp only [tailOf] at hT; rwa [hIdx] at hT
        have hSub : (F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2).image tailOf ⊆
            (geoSegFamily RB2 (m' - 1) p.2 b').filter fun g =>
              ∀ j ∈ (∅ : Finset (Fin (m' - 1))), g ⟨2 * j.1, by have := j.2; omega⟩ = p.2 := by
          intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
          rcases Finset.mem_filter.mp hf with ⟨hfF, _, hfz₁⟩
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2 with ⟨hInjF, hNeF, hTripF, hDistF⟩
          have hExt : ∀ (mIdx : ℕ) (hm : mIdx < 2 * (m' - 1) + 1),
              bridgeExt p.2 b' (tailOf f) ⟨mIdx, hm⟩ = bridgeExt a' b' f ⟨mIdx + 2, by omega⟩ := fun mIdx hm => by
            unfold bridgeExt tailOf
            by_cases h0m : mIdx = 0
            · simp [h0m, hfz₁, show (2 : ℕ) ≠ 2 * m' by omega]
            · by_cases hLm : mIdx = 2 * (m' - 1)
              · simp [hLm, show 2 * (m' - 1) ≠ 0 by omega, show 2 * (m' - 1) + 2 = 2 * m' by omega, show 2 * (m' - 1) + 2 ≠ 0 by omega, show 2 * m' ≠ 0 by omega]
              · simp only [h0m, hLm, ↓reduceDIte, show mIdx + 2 ≠ 0 by omega, show mIdx + 2 ≠ 2 * m' by omega]
                congr 1; exact Fin.ext (by dsimp; omega)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩,
            fun _ hj => (Finset.notMem_empty _ hj).elim⟩
          · intro i₁ i₂ hEq; have := congrArg Fin.val (hInjF hEq); dsimp at this; exact Fin.ext (by omega)
          · intro i; refine ⟨fun hEq => ?_, (hNeF ⟨i.1 + 2, by omega⟩).2⟩
            have := congrArg Fin.val (hInjF (hEq.trans hfz₁.symm)); dsimp at this; omega
          · intro j
            have hS := hTripF ⟨j.1 + 1, by omega⟩
            rw [hExt (2 * j.1) (by omega), hExt (2 * j.1 + 1) (by omega), hExt (2 * j.1 + 2) (by omega)]
            simpa [show 2 * (j.1 + 1) = 2 * j.1 + 2 by omega,
              show 2 * (j.1 + 1) + 1 = 2 * j.1 + 1 + 2 by omega, show 2 * (j.1 + 1) + 2 = 2 * j.1 + 2 + 2 by omega] using hS
          · intro j₁ j₂ hne
            have hS := hDistF ⟨j₁.1 + 1, by omega⟩ ⟨j₂.1 + 1, by omega⟩
              (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
            rw [hExt (2 * j₁.1) (by omega), hExt (2 * j₁.1 + 2) (by omega),
                hExt (2 * j₂.1) (by omega), hExt (2 * j₂.1 + 2) (by omega)]
            simpa [show 2 * (j₁.1 + 1) = 2 * j₁.1 + 2 by omega, show 2 * (j₁.1 + 1) + 2 = 2 * j₁.1 + 2 + 2 by omega,
              show 2 * (j₂.1 + 1) = 2 * j₂.1 + 2 by omega, show 2 * (j₂.1 + 1) + 2 = 2 * j₂.1 + 2 + 2 by omega] using hS
        have hC := card_geoSeg_pin_le (RB2 := RB2) hn8 hRB2 (m' - 1) (by omega) p.2 b' hp2b ∅ (fun _ => p.2)
        rw [if_neg (by omega : m' - 1 ≠ 1), Finset.card_empty, Nat.sub_zero] at hC
        have hCard : (F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2).card ≤
            ((geoSegFamily RB2 (m' - 1) p.2 b').filter fun g =>
              ∀ j ∈ (∅ : Finset (Fin (m' - 1))), g ⟨2 * j.1, by have := j.2; omega⟩ = p.2).card := by
          rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
        exact le_trans (by exact_mod_cast hCard) hC
      have hPNLe : (PairsNe.card : ℝ) ≤ (Pairs.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      have hPowLog : (Real.log (n : ℝ)) ^ m' = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (m' - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hPowN : (n : ℝ) ^ (2 * m' - 3) = (n : ℝ) * (n : ℝ) ^ (2 * (m' - 1) - 2) := by
        rw [← pow_succ', show 2 * (m' - 1) - 2 + 1 = 2 * m' - 3 by omega]
      calc (F.card : ℝ)
          ≤ ∑ _p ∈ PairsNe, (16000 * (24 : ℝ) ^ (m' - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
              (Real.log (n : ℝ)) ^ (m' - 1) * ((n : ℝ) ^ (2 * (m' - 1) - 2))) :=
            le_trans hPart (Finset.sum_le_sum hTailFib)
        _ = (PairsNe.card : ℝ) * (16000 * (24 : ℝ) ^ (m' - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
              (Real.log (n : ℝ)) ^ (m' - 1) * ((n : ℝ) ^ (2 * (m' - 1) - 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (35 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ)) *
              (16000 * (24 : ℝ) ^ (m' - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
              (Real.log (n : ℝ)) ^ (m' - 1) * ((n : ℝ) ^ (2 * (m' - 1) - 2))) :=
            mul_le_mul_of_nonneg_right (le_trans hPNLe hPairsBd) (by positivity)
        _ = 35 * 16000 * (24 : ℝ) ^ (m' - 3) * ((tauMax (4 * n ^ 2) : ℝ) ^ 2) *
              (Real.log (n : ℝ)) ^ m' * ((n : ℝ) ^ (2 * m' - 3)) := by
            rw [show m' - 1 - 2 = m' - 3 by omega, hPowLog, hPowN]; ring
    | succ k' ihk =>
      intro a' b' hab' m' hm' iS hiS
      set F := (geoSegFamily RB2 m' a' b').filter fun f =>
        (∀ i j : Fin (2 * m' + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m') → ¬ (i.1 = 2 * m' ∧ j.1 = 0) →
          R0 < bdyLineHeight (bridgeExt a' b' f i, bridgeExt a' b' f j)) ∧
        f iS ∈ latticeLinePts l.dir l.toLatticeIntercept
      let Pairs := ((Finset.univ : Finset (Fin n × Fin n)) ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter fun p =>
        p.2 ≠ b' ∧ p.1 ≠ a' ∧ p.2 ≠ a' ∧ p.1 ≠ p.2 ∧
        Collinear (Process.toZ a') (Process.toZ p.1) (Process.toZ p.2) ∧
        RB2 < rInfVec (primVec ((p.2.1 : ℤ) - (a'.1 : ℤ), (p.2.2 : ℤ) - (a'.2 : ℤ)))
      have hPairsCard : (Pairs.card : ℝ) ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
        have hSub : Pairs ⊆ band3CollinearPairFinset RB2 a' := fun p hp => by
          rcases (Finset.mem_filter.mp hp).2 with ⟨_, h1, h2, h12, hC, hH⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            h1.symm, h2.symm, h12, hC, ?_⟩
          rw [primVec_collinear_rInfVec_eq h1 h2 hC]; exact hH
        exact le_trans (by exact_mod_cast Finset.card_le_card hSub) (card_band3CollinearPairFinset_le hn3 hRB2 a')
      have hPart : (F.card : ℝ) ≤ ∑ p ∈ Pairs, ((F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2).card : ℝ) := by
        have hSub : F ⊆ Pairs.biUnion (fun p => F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2) := by
          intro f hf
          have hGf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          have hS0 := hGf.2.2.1 ⟨0, by omega⟩
          simp only [bridgeExt, Fin.val_mk, mul_zero, zero_add, Nat.sub_self, show (2 : ℕ) - 1 = 1 by decide,
            ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * m' by omega,
            show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 2 * m' by omega] at hS0
          have h01 : f ⟨0, by omega⟩ ≠ f ⟨1, by omega⟩ := fun h => by
            have := congrArg Fin.val (hGf.1 h); dsimp at this; omega
          exact Finset.mem_biUnion.mpr ⟨(f ⟨0, by omega⟩, f ⟨1, by omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              (hGf.2.1 ⟨1, by omega⟩).2, (hGf.2.1 ⟨0, by omega⟩).1, (hGf.2.1 ⟨1, by omega⟩).1, h01, hS0.1, hS0.2⟩,
            Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      let iTail : Fin (2 * (m' - 1) - 1) := ⟨iS.1 - 2, by have := iS.2; omega⟩
      have hTailFib : ∀ p ∈ Pairs, ((F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2).card : ℝ) ≤
          35 * 16000 * (24 : ℝ) ^ (m' - 1 - 3) * ((tauMax (4 * n ^ 2) : ℝ) ^ 2) *
            (Real.log (n : ℝ)) ^ (m' - 1) * ((n : ℝ) ^ (2 * (m' - 1) - 3)) := fun p hp => by
        have hp2b : p.2 ≠ b' := (Finset.mem_filter.mp hp).2.1
        let tailOf : (Fin (2 * m' - 1) → Fin n × Fin n) → (Fin (2 * (m' - 1) - 1) → Fin n × Fin n) :=
          fun f i => f ⟨i.1 + 2, by have := i.2; omega⟩
        have hInj : Set.InjOn tailOf ((F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2) : Set _) := by
          intro f₁ hf₁ f₂ hf₂ hEq
          have h1 := (Finset.mem_filter.mp hf₁).2; have h2 := (Finset.mem_filter.mp hf₂).2
          funext i
          by_cases h0i : i.1 = 0
          · have : i = ⟨0, by omega⟩ := Fin.ext h0i; rw [this, h1.1, h2.1]
          · by_cases h1i : i.1 = 1
            · have : i = ⟨1, by omega⟩ := Fin.ext h1i; rw [this, h1.2, h2.2]
            · have hIdx : (⟨(⟨i.1 - 2, by have := i.2; omega⟩ : Fin (2 * (m' - 1) - 1)).1 + 2, by have := i.2; omega⟩ : Fin (2 * m' - 1)) = i :=
                Fin.ext (by dsimp; omega)
              have hT := congrFun hEq ⟨i.1 - 2, by have := i.2; omega⟩
              dsimp only [tailOf] at hT; rwa [hIdx] at hT
        have hSub : (F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2).image tailOf ⊆
            (geoSegFamily RB2 (m' - 1) p.2 b').filter fun g =>
              (∀ i j : Fin (2 * (m' - 1) + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * (m' - 1)) → ¬ (i.1 = 2 * (m' - 1) ∧ j.1 = 0) →
                R0 < bdyLineHeight (bridgeExt p.2 b' g i, bridgeExt p.2 b' g j)) ∧
              g iTail ∈ latticeLinePts l.dir l.toLatticeIntercept := by
          intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
          rcases Finset.mem_filter.mp hf with ⟨hfF, _, hfz₁⟩
          rcases Finset.mem_filter.mp hfF with ⟨hfG, hB1F, hOnL⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInjF, hNeF, hTripF, hDistF⟩
          have hExt : ∀ (mIdx : ℕ) (hm : mIdx < 2 * (m' - 1) + 1),
              bridgeExt p.2 b' (tailOf f) ⟨mIdx, hm⟩ = bridgeExt a' b' f ⟨mIdx + 2, by omega⟩ := fun mIdx hm => by
            unfold bridgeExt tailOf
            by_cases h0m : mIdx = 0
            · simp [h0m, hfz₁, show (2 : ℕ) ≠ 2 * m' by omega]
            · by_cases hLm : mIdx = 2 * (m' - 1)
              · simp [hLm, show 2 * (m' - 1) ≠ 0 by omega, show 2 * (m' - 1) + 2 = 2 * m' by omega, show 2 * (m' - 1) + 2 ≠ 0 by omega, show 2 * m' ≠ 0 by omega]
              · simp only [h0m, hLm, ↓reduceDIte, show mIdx + 2 ≠ 0 by omega, show mIdx + 2 ≠ 2 * m' by omega]
                congr 1; exact Fin.ext (by dsimp; omega)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
          · intro i₁ i₂ hEq; have := congrArg Fin.val (hInjF hEq); dsimp at this; exact Fin.ext (by omega)
          · intro i; refine ⟨fun hEq => ?_, (hNeF ⟨i.1 + 2, by omega⟩).2⟩
            have := congrArg Fin.val (hInjF (hEq.trans hfz₁.symm)); dsimp at this; omega
          · intro j
            have hS := hTripF ⟨j.1 + 1, by omega⟩
            rw [hExt (2 * j.1) (by omega), hExt (2 * j.1 + 1) (by omega), hExt (2 * j.1 + 2) (by omega)]
            simpa [show 2 * (j.1 + 1) = 2 * j.1 + 2 by omega,
              show 2 * (j.1 + 1) + 1 = 2 * j.1 + 1 + 2 by omega, show 2 * (j.1 + 1) + 2 = 2 * j.1 + 2 + 2 by omega] using hS
          · intro j₁ j₂ hne
            have hS := hDistF ⟨j₁.1 + 1, by omega⟩ ⟨j₂.1 + 1, by omega⟩
              (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
            rw [hExt (2 * j₁.1) (by omega), hExt (2 * j₁.1 + 2) (by omega),
                hExt (2 * j₂.1) (by omega), hExt (2 * j₂.1 + 2) (by omega)]
            simpa [show 2 * (j₁.1 + 1) = 2 * j₁.1 + 2 by omega, show 2 * (j₁.1 + 1) + 2 = 2 * j₁.1 + 2 + 2 by omega,
              show 2 * (j₂.1 + 1) = 2 * j₂.1 + 2 by omega, show 2 * (j₂.1 + 1) + 2 = 2 * j₂.1 + 2 + 2 by omega] using hS
          · intro i₁ i₂ hne _ _
            rw [hExt i₁.1 i₁.2, hExt i₂.1 i₂.2]
            exact hB1F ⟨i₁.1 + 2, by omega⟩ ⟨i₂.1 + 2, by omega⟩
              (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              (by dsimp; omega) (by dsimp; omega)
          · have hIdx : (⟨iTail.1 + 2, by omega⟩ : Fin (2 * m' - 1)) = iS := Fin.ext (by dsimp [iTail]; omega)
            dsimp only [tailOf]; rw [hIdx]; exact hOnL
        have hCard : (F.filter fun f => f ⟨0, by omega⟩ = p.1 ∧ f ⟨1, by omega⟩ = p.2).card ≤
            ((geoSegFamily RB2 (m' - 1) p.2 b').filter fun g =>
              (∀ i j : Fin (2 * (m' - 1) + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * (m' - 1)) → ¬ (i.1 = 2 * (m' - 1) ∧ j.1 = 0) →
                R0 < bdyLineHeight (bridgeExt p.2 b' g i, bridgeExt p.2 b' g j)) ∧
              g iTail ∈ latticeLinePts l.dir l.toLatticeIntercept).card := by
          rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
        exact le_trans (by exact_mod_cast hCard) (ihk p.2 b' hp2b (m' - 1) (by omega) iTail (by dsimp [iTail]; omega))
      have hPow24 : (24 : ℝ) ^ (m' - 3) = 24 * (24 : ℝ) ^ (m' - 1 - 3) := by
        rw [show m' - 3 = (m' - 1 - 3) + 1 by omega, pow_succ]; ring
      have hPowLog : (Real.log (n : ℝ)) ^ m' = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (m' - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hPowN : (n : ℝ) ^ (2 * m' - 3) = (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * (m' - 1) - 3) := by
        rw [← pow_add, show 2 + (2 * (m' - 1) - 3) = 2 * m' - 3 by omega]
      calc (F.card : ℝ)
          ≤ ∑ _p ∈ Pairs, (35 * 16000 * (24 : ℝ) ^ (m' - 1 - 3) * ((tauMax (4 * n ^ 2) : ℝ) ^ 2) *
              (Real.log (n : ℝ)) ^ (m' - 1) * ((n : ℝ) ^ (2 * (m' - 1) - 3))) :=
            le_trans hPart (Finset.sum_le_sum hTailFib)
        _ = (Pairs.card : ℝ) * (35 * 16000 * (24 : ℝ) ^ (m' - 1 - 3) * ((tauMax (4 * n ^ 2) : ℝ) ^ 2) *
              (Real.log (n : ℝ)) ^ (m' - 1) * ((n : ℝ) ^ (2 * (m' - 1) - 3))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) * (35 * 16000 * (24 : ℝ) ^ (m' - 1 - 3) *
              ((tauMax (4 * n ^ 2) : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ (m' - 1) * ((n : ℝ) ^ (2 * (m' - 1) - 3))) :=
            mul_le_mul_of_nonneg_right hPairsCard (by positivity)
        _ = 35 * 16000 * (24 : ℝ) ^ (m' - 3) * ((tauMax (4 * n ^ 2) : ℝ) ^ 2) *
              (Real.log (n : ℝ)) ^ m' * ((n : ℝ) ^ (2 * m' - 3)) := by
            rw [hPow24, hPowLog, hPowN]; ring
  by_cases hL : iStar.1 / 2 + 3 ≤ m
  · exact hLeft (iStar.1 / 2) a b hab m hL iStar rfl
  · let iRev : Fin (2 * m - 1) := ⟨2 * m - 2 - iStar.1, by have := iStar.2; omega⟩
    have hR : iRev.1 / 2 + 3 ≤ m := by dsimp [iRev]; have := iStar.2; omega
    have hInjRev : Set.InjOn (geoSegRev (n := n) (r := m))
        (((geoSegFamily RB2 m a b).filter fun f =>
          (∀ i j : Fin (2 * m + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m) → ¬ (i.1 = 2 * m ∧ j.1 = 0) →
            R0 < bdyLineHeight (bridgeExt a b f i, bridgeExt a b f j)) ∧
          f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept) : Set _) :=
      fun f₁ _ f₂ _ h => by have := congrArg geoSegRev h; rwa [geoSegRev_invol, geoSegRev_invol] at this
    have hSubRev : ((geoSegFamily RB2 m a b).filter fun f =>
          (∀ i j : Fin (2 * m + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m) → ¬ (i.1 = 2 * m ∧ j.1 = 0) →
            R0 < bdyLineHeight (bridgeExt a b f i, bridgeExt a b f j)) ∧
          f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept).image (geoSegRev (n := n) (r := m)) ⊆
        (geoSegFamily RB2 m b a).filter fun g =>
          (∀ i j : Fin (2 * m + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m) → ¬ (i.1 = 2 * m ∧ j.1 = 0) →
            R0 < bdyLineHeight (bridgeExt b a g i, bridgeExt b a g j)) ∧
          g iRev ∈ latticeLinePts l.dir l.toLatticeIntercept := by
      intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
      rcases Finset.mem_filter.mp hf with ⟨hfG, hB1, hOnL⟩
      refine Finset.mem_filter.mpr ⟨geoSegRev_mem (by omega) hfG, ?_, ?_⟩
      · intro i j hne hE1 hE2
        rw [bridgeExt_geoSegRev (by omega) a b f, bridgeExt_geoSegRev (by omega) a b f]
        exact hB1 ⟨2 * m - i.1, by omega⟩ ⟨2 * m - j.1, by omega⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := i.2; have := j.2; omega)))
          (by dsimp; have := i.2; have := j.2; omega) (by dsimp; have := i.2; have := j.2; omega)
      · dsimp only [geoSegRev, iRev]
        have hIdx : (⟨2 * m - 2 - (2 * m - 2 - iStar.1), by have := iStar.2; omega⟩ : Fin (2 * m - 1)) = iStar :=
          Fin.ext (by dsimp; have := iStar.2; omega)
        rw [hIdx]; exact hOnL
    have hCardLe : ((geoSegFamily RB2 m a b).filter fun f =>
          (∀ i j : Fin (2 * m + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m) → ¬ (i.1 = 2 * m ∧ j.1 = 0) →
            R0 < bdyLineHeight (bridgeExt a b f i, bridgeExt a b f j)) ∧
          f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept).card ≤
        ((geoSegFamily RB2 m b a).filter fun g =>
          (∀ i j : Fin (2 * m + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m) → ¬ (i.1 = 2 * m ∧ j.1 = 0) →
            R0 < bdyLineHeight (bridgeExt b a g i, bridgeExt b a g j)) ∧
          g iRev ∈ latticeLinePts l.dir l.toLatticeIntercept).card := by
      rw [← Finset.card_image_of_injOn hInjRev]; exact Finset.card_le_card hSubRev
    exact le_trans (by exact_mod_cast hCardLe) (hLeft (iRev.1 / 2) b a hab.symm m hR iRev rfl)

/-- Helper: a valid boundary line `L` (`RB2 < bdyLineHeight L`, `R0 ≤ RB2`) intersects ANY Band-1 line
    `l` (`r_∞(l) ≤ R0`) in at most `1` grid point! -/
lemma card_bdyLinePts_inter_band1Line_le_one {n R0 RB2 R_bdy : ℕ} (hR0 : R0 ≤ RB2)
    {L : Band3BdyLineIdx n} (hVal : IsValidBdyLine RB2 R_bdy L) (l : PaperBand1LineIdx n R0) :
    (bdyLinePts L ∩ latticeLinePts l.dir l.toLatticeIntercept).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p₁ hp₁ p₂ hp₂
  by_contra hne
  have h1L := (Finset.mem_inter.mp hp₁).1; have h2L := (Finset.mem_inter.mp hp₂).1
  have h1B := (Finset.mem_inter.mp hp₁).2; have h2B := (Finset.mem_inter.mp hp₂).2
  have hCol1 : Collinear (Process.toZ L.1) (Process.toZ L.2) (Process.toZ p₁) := (Finset.mem_filter.mp h1L).2
  have hCol2 : Collinear (Process.toZ L.1) (Process.toZ L.2) (Process.toZ p₂) := (Finset.mem_filter.mp h2L).2
  have hLNe : Process.toZ L.1 ≠ Process.toZ L.2 := fun h => hVal.1 (toZ_injective h)
  -- `bdyLineHeight (p₁, p₂) = bdyLineHeight L > RB2 ≥ R0` while `p₁, p₂ ∈ l` gives `bdyLineHeight (p₁, p₂) = r_∞(l) ≤ R0`!
  have hDet1 : det2 ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ))
      ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) = 0 := by
    have c1 := (collinear_iff_det2_eq_zero _ _ _).mp hCol1
    have c2 := (collinear_iff_det2_eq_zero _ _ _).mp hCol2
    unfold det2 Process.toZ at c1 c2; unfold det2; dsimp only at c1 c2 ⊢
    calc ((L.2.1 : ℤ) - (L.1.1 : ℤ)) * ((p₂.2 : ℤ) - (p₁.2 : ℤ)) -
          ((L.2.2 : ℤ) - (L.1.2 : ℤ)) * ((p₂.1 : ℤ) - (p₁.1 : ℤ))
        = (((L.2.1 : ℤ) - (L.1.1 : ℤ)) * ((p₂.2 : ℤ) - (L.1.2 : ℤ)) -
            ((L.2.2 : ℤ) - (L.1.2 : ℤ)) * ((p₂.1 : ℤ) - (L.1.1 : ℤ))) -
          (((L.2.1 : ℤ) - (L.1.1 : ℤ)) * ((p₁.2 : ℤ) - (L.1.2 : ℤ)) -
            ((L.2.2 : ℤ) - (L.1.2 : ℤ)) * ((p₁.1 : ℤ) - (L.1.1 : ℤ))) := by ring
      _ = 0 - 0 := by rw [c2, c1]
      _ = 0 := by ring
  have hV1 : ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ)) ≠ (0, 0) := fun h => hVal.1
    (Prod.ext (Fin.ext (by have := congrArg Prod.fst h; omega)) (Fin.ext (by have := congrArg Prod.snd h; omega)))
  have hV2 : ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) ≠ (0, 0) := fun h => hne
    (Prod.ext (Fin.ext (by have := congrArg Prod.fst h; omega)) (Fin.ext (by have := congrArg Prod.snd h; omega)))
  have hEqH1 : bdyLineHeight (p₁, p₂) = bdyLineHeight L := by
    unfold bdyLineHeight Process.toZ; dsimp only; exact (primVec_rInf_eq_of_det2_zero hV1 hV2 hDet1).symm
  have hd1 := (Finset.mem_filter.mp h1B).2; have hd2 := (Finset.mem_filter.mp h2B).2
  have hDet2 : det2 l.dir ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) = 0 := by
    unfold det2; dsimp only at hd1 hd2 ⊢
    calc l.dir.1 * ((p₂.2 : ℤ) - (p₁.2 : ℤ)) - l.dir.2 * ((p₂.1 : ℤ) - (p₁.1 : ℤ))
        = (l.dir.1 * (p₂.2 : ℤ) - l.dir.2 * (p₂.1 : ℤ)) - (l.dir.1 * (p₁.2 : ℤ) - l.dir.2 * (p₁.1 : ℤ)) := by ring
      _ = l.toLatticeIntercept - l.toLatticeIntercept := by rw [hd2, hd1]
      _ = 0 := by ring
  have hPrimDir : primVec l.dir = l.dir := by
    have hG : gcdVec l.dir = 1 := paperBand1Dir_isPrimitiveVec l.dirIdx
    have hM := mul_primVec_eq l.dir; rw [hG] at hM; simpa using hM
  have hEqH2 : bdyLineHeight (p₁, p₂) = rInfVec l.dir := by
    unfold bdyLineHeight Process.toZ; dsimp only; rw [← primVec_rInf_eq_of_det2_zero l.dir_ne_zero hV2 hDet2, hPrimDir]
  have hGt := hVal.2.1; have hLe := paperBand1Dir_rInfVec_le l.dirIdx
  dsimp only [PaperBand1LineIdx.dirIdx] at hLe
  omega

/-- **UNIFIED STATIC `ConResIdx` BAND-1 LINE PINNING (`card_conResGeo_band1_pin_le`)**:
    For ALL 3 tiers (`tier0`, `tier1`, `tier2`) at `M ≥ 6`, `n ≥ 8`, `R0 ≤ RB2 ≤ n`, `1 ≤ RB2`,
    and ANY free open slot `i* ∈ r.freeOpenSlots` and Band-1 line `l : PaperBand1LineIdx n R0`:
    `|(conResGeo r).filter (f i* ∈ l)| ≤ 40000 * 24^M * (max (R_bdy + 1) (tauMax (4 n²)) / n) * conResGeoFloor r`! -/
theorem card_conResGeo_band1_pin_le {n : ℕ} (hn8 : 8 ≤ n) (R0 M_dir RB2 R_bdy : ℕ)
    (hR0 : R0 ≤ RB2) (hRB2 : 1 ≤ RB2) (hRB2Le : RB2 ≤ n) {m_micro : ℕ} (hm : 0 < m_micro)
    (D₀ M : ℕ) (hM6 : 6 ≤ M)
    (r : ConResIdx n R0 M_dir m_micro D₀ M)
    (iStar : Fin (2 * r.pathLen + 1)) (hiFree : iStar ∈ r.freeOpenSlots)
    (l : PaperBand1LineIdx n R0) :
    (((conResGeo (by omega : 0 < n) R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
      40000 * (24 : ℝ) ^ M *
        ((max ((R_bdy : ℝ) + 1) (tauMax (4 * n ^ 2) : ℝ)) / (n : ℝ)) * conResGeoFloor r := by
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  set B_fac : ℝ := max ((R_bdy : ℝ) + 1) (tauMax (4 * n ^ 2) : ℝ)
  have hBGeTau : (tauMax (4 * n ^ 2) : ℝ) ≤ B_fac := le_max_right _ _
  have hBGeR : (R_bdy : ℝ) + 1 ≤ B_fac := le_max_left _ _
  have hTauGe1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := by
    have hDiv1 : 1 ≤ (1 : ℕ).divisors.card := by simp
    exact_mod_cast le_trans hDiv1 (divisors_card_le_tauMax (by omega) (by nlinarith : 1 ≤ 4 * n ^ 2))
  have hFloorAlg : ∀ k : ℕ, 2 ≤ k →
      500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
        (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (k - 2) =
      500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ k * ((n : ℝ) ^ (2 * k - 2)) := fun k hk => by
    rw [mul_pow, ← pow_mul]
    have h1 : (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ (k - 2) = (Real.log (n : ℝ)) ^ k := by
      rw [← pow_add, show 2 + (k - 2) = k by omega]
    have h2 : (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * (k - 2)) = (n : ℝ) ^ (2 * k - 2) := by
      rw [← pow_add, show 2 + 2 * (k - 2) = 2 * k - 2 by omega]
    calc 500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
            ((n : ℝ) ^ (2 * (k - 2)) * (Real.log (n : ℝ)) ^ (k - 2))
        = 500 * (tauMax (4 * n ^ 2) : ℝ) * ((Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ (k - 2)) *
            ((n : ℝ) ^ 2 * (n : ℝ) ^ (2 * (k - 2))) := by ring
      _ = _ := by rw [h1, h2]
  have hBdyHLe : ∀ L : Band3BdyLineIdx n, bdyLineHeight L ≤ n := fun L => by
    unfold bdyLineHeight Process.toZ rInfVec
    have hG := mul_primVec_eq ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ))
    by_cases h0 : ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ)) = (0, 0)
    · rw [h0]; simp [primVec]
    · have hg : 1 ≤ gcdVec ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ)) := gcdVec_pos_of_ne_zero h0
      have h1 : (primVec ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ))).1.natAbs ≤ n := by
        have hM := congrArg (fun x : ℤ => x.natAbs) (congrArg Prod.fst hG)
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at hM
        have := Nat.le_mul_of_pos_left (primVec ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ))).1.natAbs hg
        have : ((L.2.1 : ℤ) - (L.1.1 : ℤ)).natAbs ≤ n := by have := L.1.1.2; have := L.2.1.2; omega
        omega
      have h2 : (primVec ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ))).2.natAbs ≤ n := by
        have hM := congrArg (fun x : ℤ => x.natAbs) (congrArg Prod.snd hG)
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at hM
        have := Nat.le_mul_of_pos_left (primVec ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ))).2.natAbs hg
        have : ((L.2.2 : ℤ) - (L.1.2 : ℤ)).natAbs ≤ n := by have := L.1.2.2; have := L.2.2.2; omega
        omega
      exact max_le h1 h2
  -- Helper for interior slot `1 ≤ iStar.1 ≤ 2 * r.pathLen - 1` given fixed endpoints `(a, b)`:
  have hFibInt : ∀ (hInt : 1 ≤ iStar.1 ∧ iStar.1 ≤ 2 * r.pathLen - 1) (a b : Fin n × Fin n),
      (((conResGeo hn R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept ∧
          f (spineSlot (0 : Fin (r.pathLen + 1))) = a ∧
          f (spineSlot (Fin.last r.pathLen)) = b).card : ℝ) ≤
        35 * 16000 * (24 : ℝ) ^ (r.pathLen - 3) * ((tauMax (4 * n ^ 2) : ℝ) ^ 2) *
          (Real.log (n : ℝ)) ^ r.pathLen * ((n : ℝ) ^ (2 * r.pathLen - 3)) := by
    intro hInt a b
    let m := r.pathLen
    have hm4 : 4 ≤ m := by cases r <;> dsimp [m, ConResIdx.pathLen] <;> omega
    set F := (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept ∧
      f (spineSlot (0 : Fin (m + 1))) = a ∧ f (spineSlot (Fin.last m)) = b
    by_cases hEmp : F = ∅
    · rw [hEmp, Finset.card_empty, Nat.cast_zero]; positivity
    · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
      have h0End := (Finset.mem_filter.mp hf₀).2.2
      have hab : a ≠ b := h0End.1 ▸ h0End.2 ▸ (conResGeo_proj_mem_geoSeg hn R0 M_dir RB2 R_bdy hm D₀ M (by omega) r
        (Finset.mem_filter.mp hf₀).1).1
      let proj : (Fin (2 * m + 1) → Fin n × Fin n) → (Fin (2 * m - 1) → Fin n × Fin n) :=
        fun f i => f ⟨i.1 + 1, by have := i.2; omega⟩
      have hInj : Set.InjOn proj (F : Set _) := by
        intro f₁ hf₁ f₂ hf₂ hEq
        have h1 := (Finset.mem_filter.mp hf₁).2.2; have h2 := (Finset.mem_filter.mp hf₂).2.2
        funext i
        by_cases h0i : i.1 = 0
        · have : i = spineSlot (0 : Fin (m + 1)) := Fin.ext (by simpa [spineSlot] using h0i); rw [this, h1.1, h2.1]
        · by_cases hLi : i.1 = 2 * m
          · have : i = spineSlot (Fin.last m) := Fin.ext (by simpa [spineSlot] using hLi); rw [this, h1.2, h2.2]
          · have hIdx : (⟨(⟨i.1 - 1, by have := i.2; omega⟩ : Fin (2 * m - 1)).1 + 1, by have := i.2; omega⟩ : Fin (2 * m + 1)) = i :=
              Fin.ext (by dsimp; omega)
            have hT := congrFun hEq ⟨i.1 - 1, by have := i.2; omega⟩
            dsimp only [proj] at hT; rwa [hIdx] at hT
      let iS : Fin (2 * m - 1) := ⟨iStar.1 - 1, by omega⟩
      have hSub : F.image proj ⊆ (geoSegFamily RB2 m a b).filter fun g =>
          (∀ i j : Fin (2 * m + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m) → ¬ (i.1 = 2 * m ∧ j.1 = 0) →
            R0 < bdyLineHeight (bridgeExt a b g i, bridgeExt a b g j)) ∧
          g iS ∈ latticeLinePts l.dir l.toLatticeIntercept := by
        intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfG, hfOnL, hfa, hfb⟩
        have hM := (conResGeo_proj_mem_geoSeg hn R0 M_dir RB2 R_bdy hm D₀ M (by omega) r hfG).2
        rw [hfa, hfb] at hM
        have hB1F := (Finset.mem_filter.mp hfG).2.2.2.2.1
        have hExt : ∀ k : Fin (2 * m + 1), bridgeExt a b (proj f) k = f k := fun k => by
          unfold bridgeExt proj
          by_cases h0 : k.1 = 0
          · rw [dif_pos h0, ← hfa]; congr 1; exact Fin.ext (by change 0 = k.1; omega)
          · by_cases hL : k.1 = 2 * m
            · rw [dif_neg h0, dif_pos hL, ← hfb]; congr 1; exact Fin.ext (by change 2 * m = k.1; omega)
            · rw [dif_neg h0, dif_neg hL]; congr 1; exact Fin.ext (by dsimp; omega)
        refine Finset.mem_filter.mpr ⟨hM, ?_, ?_⟩
        · intro i j hne hE1 hE2
          rw [hExt i, hExt j]
          refine hB1F i j hne ?_
          intro ⟨hPi, hPj⟩
          cases r with
          | tier0 _ _ _ =>
            dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hPi hPj hE1 hE2
            rcases hPi with hi0 | hiL <;> rcases hPj with hj0 | hjL
            · exact hne (Fin.ext (hi0.trans hj0.symm))
            · exact hE1 ⟨hi0, hjL⟩
            · exact hE2 ⟨hiL, hj0⟩
            · exact hne (Fin.ext (hiL.trans hjL.symm))
          | tier1 _ _ _ =>
            dsimp only [ConResIdx.isPinnedSlot] at hPi hPj
            exact hne (Fin.ext (hPi.trans hPj.symm))
          | tier2 _ _ _ => exact hPi
        · dsimp only [proj, iS]
          have hIdx : (⟨iStar.1 - 1 + 1, by omega⟩ : Fin (2 * m + 1)) = iStar := Fin.ext (by dsimp; omega)
          rw [hIdx]; exact hfOnL
      have hCardLe : F.card ≤ ((geoSegFamily RB2 m a b).filter fun g =>
          (∀ i j : Fin (2 * m + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m) → ¬ (i.1 = 2 * m ∧ j.1 = 0) →
            R0 < bdyLineHeight (bridgeExt a b g i, bridgeExt a b g j)) ∧
          g iS ∈ latticeLinePts l.dir l.toLatticeIntercept).card := by
        rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
      exact le_trans (by exact_mod_cast hCardLe) (card_geoSeg_band1_pin_le hn8 hRB2 m hm4 a b hab iS l)
  -- Helper for unpinned `geoSeg` card for a fixed endpoint pair `(a, b)`:
  have hFibUnp : ∀ (a b : Fin n × Fin n),
      (((conResGeo hn R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          f (spineSlot (0 : Fin (r.pathLen + 1))) = a ∧
          f (spineSlot (Fin.last r.pathLen)) = b).card : ℝ) ≤
        16000 * (24 : ℝ) ^ (r.pathLen - 2) * (tauMax (4 * n ^ 2) : ℝ) *
          (Real.log (n : ℝ)) ^ r.pathLen * ((n : ℝ) ^ (2 * r.pathLen - 2)) := fun a b => by
    let m := r.pathLen
    have hm3 : 3 ≤ m := by cases r <;> dsimp [m, ConResIdx.pathLen] <;> omega
    set F := (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      f (spineSlot (0 : Fin (m + 1))) = a ∧ f (spineSlot (Fin.last m)) = b
    by_cases hEmp : F = ∅
    · rw [hEmp, Finset.card_empty, Nat.cast_zero]; positivity
    · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
      have h0End := (Finset.mem_filter.mp hf₀).2
      have hab : a ≠ b := h0End.1 ▸ h0End.2 ▸ (conResGeo_proj_mem_geoSeg hn R0 M_dir RB2 R_bdy hm D₀ M (by omega) r
        (Finset.mem_filter.mp hf₀).1).1
      let proj : (Fin (2 * m + 1) → Fin n × Fin n) → (Fin (2 * m - 1) → Fin n × Fin n) :=
        fun f i => f ⟨i.1 + 1, by have := i.2; omega⟩
      have hInj : Set.InjOn proj (F : Set _) := by
        intro f₁ hf₁ f₂ hf₂ hEq
        have h1 := (Finset.mem_filter.mp hf₁).2; have h2 := (Finset.mem_filter.mp hf₂).2
        funext i
        by_cases h0i : i.1 = 0
        · have : i = spineSlot (0 : Fin (m + 1)) := Fin.ext (by simpa [spineSlot] using h0i); rw [this, h1.1, h2.1]
        · by_cases hLi : i.1 = 2 * m
          · have : i = spineSlot (Fin.last m) := Fin.ext (by simpa [spineSlot] using hLi); rw [this, h1.2, h2.2]
          · have hIdx : (⟨(⟨i.1 - 1, by have := i.2; omega⟩ : Fin (2 * m - 1)).1 + 1, by have := i.2; omega⟩ : Fin (2 * m + 1)) = i :=
              Fin.ext (by dsimp; omega)
            have hT := congrFun hEq ⟨i.1 - 1, by have := i.2; omega⟩
            dsimp only [proj] at hT; rwa [hIdx] at hT
      have hSub : F.image proj ⊆ (geoSegFamily RB2 m a b).filter fun g =>
          ∀ j ∈ (∅ : Finset (Fin m)), g ⟨2 * j.1, by have := j.2; omega⟩ = a := by
        intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfG, hfa, hfb⟩
        have hM := (conResGeo_proj_mem_geoSeg hn R0 M_dir RB2 R_bdy hm D₀ M (by omega) r hfG).2
        rw [hfa, hfb] at hM
        exact Finset.mem_filter.mpr ⟨hM, fun _ hj => (Finset.notMem_empty _ hj).elim⟩
      have hC := card_geoSeg_pin_le (RB2 := RB2) hn8 hRB2 m (by omega) a b hab ∅ (fun _ => a)
      rw [if_neg (by omega : m ≠ 1), Finset.card_empty, Nat.sub_zero] at hC
      have hCardLe : F.card ≤ ((geoSegFamily RB2 m a b).filter fun g =>
          ∀ j ∈ (∅ : Finset (Fin m)), g ⟨2 * j.1, by have := j.2; omega⟩ = a).card := by
        rw [← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
      exact le_trans (by exact_mod_cast hCardLe) hC
  have h24Le : ∀ k ≤ M, (24 : ℝ) ^ k ≤ (24 : ℝ) ^ M := fun k hk => pow_le_pow_right₀ (by norm_num) hk
  have hNP : ¬ r.isPinnedSlot iStar := (Finset.mem_filter.mp hiFree).2
  let F := (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ r).filter fun f => f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept
  by_cases hEmp : F = ∅
  · change (F.card : ℝ) ≤ _
    rw [hEmp, Finset.card_empty, Nat.cast_zero]
    have hFlNN : 0 ≤ conResGeoFloor r := by
      cases r <;> dsimp only [conResGeoFloor] <;> positivity
    positivity
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
  cases r with
  | tier0 v z T =>
    dsimp only [ConResIdx.pathLen] at hFibInt hFibUnp
    have hInt : 1 ≤ iStar.1 ∧ iStar.1 ≤ 2 * M - 1 := by
      dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hNP; have hI2 := iStar.2; dsimp only [ConResIdx.pathLen] at hI2; omega
    have hEq : F = (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 v z T)).filter fun f =>
        f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept ∧
        f (spineSlot (0 : Fin (M + 1))) = v ∧ f (spineSlot (Fin.last M)) = z := by
      ext f; simp only [F, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, (Finset.mem_filter.mp h1).2.2.1.2⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
    change (F.card : ℝ) ≤ _; rw [hEq]
    have hB := hFibInt hInt v z
    dsimp only [conResGeoFloor]; rw [hFloorAlg M (by omega)]
    have hN : (n : ℝ) ^ (2 * M - 3) = (n : ℝ) ^ (2 * M - 2) / (n : ℝ) := by
      rw [eq_div_iff hnPos.ne', ← pow_succ, show 2 * M - 3 + 1 = 2 * M - 2 by omega]
    rw [hN] at hB
    refine le_trans hB ?_
    have hAlg : 35 * 16000 * (24 : ℝ) ^ (M - 3) * (tauMax (4 * n ^ 2) : ℝ) ^ 2 *
        (Real.log (n : ℝ)) ^ M * ((n : ℝ) ^ (2 * M - 2) / (n : ℝ)) =
        (1120 * (24 : ℝ) ^ (M - 3)) * ((tauMax (4 * n ^ 2) : ℝ) / (n : ℝ)) *
          (500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ M * (n : ℝ) ^ (2 * M - 2)) := by ring
    rw [hAlg]
    have hC1 : 1120 * (24 : ℝ) ^ (M - 3) ≤ 40000 * (24 : ℝ) ^ M := by have : (0 : ℝ) ≤ (24 : ℝ) ^ M := (by positivity); linarith [h24Le (M - 3) (by omega)]
    have hC2 : (tauMax (4 * n ^ 2) : ℝ) / (n : ℝ) ≤ B_fac / (n : ℝ) := div_le_div_of_nonneg_right hBGeTau hnPos.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul hC1 hC2 (by positivity) (by positivity)) (by positivity)
  | tier1 L₁ z T =>
    dsimp only [ConResIdx.pathLen] at hFibInt hFibUnp
    have hVal1 : IsValidBdyLine RB2 R_bdy L₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.1.1
    have hF1 : 500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
        (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 3) =
        500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2)) := by
      simpa [show M - 1 - 2 = M - 3 by omega] using hFloorAlg (M - 1) (by omega)
    dsimp only [conResGeoFloor]
    have hFloorEq : (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) *
        (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 3) =
        (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
        (500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2))) := by
      rw [← hF1]; ring
    rw [hFloorEq]
    by_cases h0i : iStar.1 = 0
    · -- `iStar = 0`: `f 0 ∈ bdyLinePts L₁ ∩ latticeLinePts l` has `≤ 1` choice!
      have hCap1 : ((bdyLinePts L₁ ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤ 1 := by
        exact_mod_cast card_bdyLinePts_inter_band1Line_le_one hR0 hVal1 l
      have hPart : (F.card : ℝ) ≤ ∑ a ∈ bdyLinePts L₁ ∩ latticeLinePts l.dir l.toLatticeIntercept,
          (((conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T)).filter fun f =>
            f (spineSlot (0 : Fin ((M - 1) + 1))) = a ∧ f (spineSlot (Fin.last (M - 1))) = z).card : ℝ) := by
        have hSub : F ⊆ (bdyLinePts L₁ ∩ latticeLinePts l.dir l.toLatticeIntercept).biUnion (fun a =>
            (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T)).filter fun f =>
              f (spineSlot (0 : Fin ((M - 1) + 1))) = a ∧ f (spineSlot (Fin.last (M - 1))) = z) := by
          intro f hf
          have hBdy := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.1
          have hOnL := (Finset.mem_filter.mp hf).2
          have hEq0 : f (spineSlot (0 : Fin ((M - 1) + 1))) = f iStar := congrArg f (Fin.ext (by change 0 = iStar.1; omega))
          exact Finset.mem_biUnion.mpr ⟨f (spineSlot (0 : Fin ((M - 1) + 1))),
            Finset.mem_inter.mpr ⟨hBdy.2.1, hEq0 ▸ hOnL⟩,
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, rfl, hBdy.2.2.1⟩⟩
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hSum : (F.card : ℝ) ≤ 1 * (16000 * (24 : ℝ) ^ (M - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
            (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2))) := by
        calc (F.card : ℝ)
            ≤ ∑ _a ∈ bdyLinePts L₁ ∩ latticeLinePts l.dir l.toLatticeIntercept,
                (16000 * (24 : ℝ) ^ (M - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                  (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2))) :=
              le_trans hPart (Finset.sum_le_sum fun a _ => hFibUnp a z)
          _ = ((bdyLinePts L₁ ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) *
                (16000 * (24 : ℝ) ^ (M - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                  (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * (16000 * (24 : ℝ) ^ (M - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2))) :=
              mul_le_mul_of_nonneg_right hCap1 (by positivity)
      have hR1 : (1 : ℝ) ≤ (B_fac / (n : ℝ)) * (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) := by
        have hHLeR : (bdyLineHeight L₁ : ℝ) + 1 ≤ B_fac :=
          le_trans (by have : (bdyLineHeight L₁ : ℝ) ≤ (R_bdy : ℝ) := (by exact_mod_cast hVal1.2.2); linarith) hBGeR
        have hEq : (B_fac / (n : ℝ)) * (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) =
            2 * B_fac / ((bdyLineHeight L₁ : ℝ) + 1) := by
          have h1p : (bdyLineHeight L₁ : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hnPos.ne', h1p] <;> ring
        rw [hEq, one_le_div (by positivity)]; linarith
      refine le_trans hSum ?_
      have hAlg : 1 * (16000 * (24 : ℝ) ^ (M - 1 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
          (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2))) =
          (32 * (24 : ℝ) ^ (M - 1 - 2)) * 1 *
          (500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2))) := by ring
      rw [hAlg]
      have hC1 : 32 * (24 : ℝ) ^ (M - 1 - 2) ≤ 40000 * (24 : ℝ) ^ M := by have : (0 : ℝ) ≤ (24 : ℝ) ^ M := (by positivity); linarith [h24Le (M - 1 - 2) (by omega)]
      calc _ ≤ (40000 * (24 : ℝ) ^ M) * ((B_fac / (n : ℝ)) * (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1))) *
              (500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hC1 hR1 zero_le_one (by positivity)) (by positivity)
        _ = _ := by ring
    · -- `1 ≤ iStar.1 ≤ 2*(M - 1) - 1`: sum `hFibInt` over `a ∈ bdyLinePts L₁`!
      have hInt : 1 ≤ iStar.1 ∧ iStar.1 ≤ 2 * (M - 1) - 1 := by
        dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hNP; have hI2 := iStar.2; dsimp only [ConResIdx.pathLen] at hI2; omega
      have hL1Card := card_bdyLinePts_le_four_mul hRB2 hVal1 (hBdyHLe L₁)
      have hPart : (F.card : ℝ) ≤ ∑ a ∈ bdyLinePts L₁,
          (((conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T)).filter fun f =>
            f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept ∧
            f (spineSlot (0 : Fin ((M - 1) + 1))) = a ∧ f (spineSlot (Fin.last (M - 1))) = z).card : ℝ) := by
        have hSub : F ⊆ (bdyLinePts L₁).biUnion (fun a =>
            (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T)).filter fun f =>
              f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept ∧
              f (spineSlot (0 : Fin ((M - 1) + 1))) = a ∧ f (spineSlot (Fin.last (M - 1))) = z) := by
          intro f hf
          have hBdy := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.1
          exact Finset.mem_biUnion.mpr ⟨f (spineSlot (0 : Fin ((M - 1) + 1))), hBdy.2.1,
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2, rfl, hBdy.2.2.1⟩⟩
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hSum : (F.card : ℝ) ≤ (4 * (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1))) *
            (35 * 16000 * (24 : ℝ) ^ (M - 1 - 3) * ((tauMax (4 * n ^ 2) : ℝ) ^ 2) *
            (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 3))) := by
        calc (F.card : ℝ)
            ≤ ∑ _a ∈ bdyLinePts L₁, (35 * 16000 * (24 : ℝ) ^ (M - 1 - 3) * ((tauMax (4 * n ^ 2) : ℝ) ^ 2) *
                (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 3))) :=
              le_trans hPart (Finset.sum_le_sum fun a _ => hFibInt hInt a z)
          _ = ((bdyLinePts L₁).card : ℝ) * (35 * 16000 * (24 : ℝ) ^ (M - 1 - 3) * ((tauMax (4 * n ^ 2) : ℝ) ^ 2) *
                (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 3))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1))) *
                (35 * 16000 * (24 : ℝ) ^ (M - 1 - 3) * ((tauMax (4 * n ^ 2) : ℝ) ^ 2) *
                (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 3))) :=
              mul_le_mul_of_nonneg_right hL1Card (by positivity)
      have hN : (n : ℝ) ^ (2 * (M - 1) - 3) = (n : ℝ) ^ (2 * (M - 1) - 2) / (n : ℝ) := by
        rw [eq_div_iff hnPos.ne', ← pow_succ, show 2 * (M - 1) - 3 + 1 = 2 * (M - 1) - 2 by omega]
      rw [hN] at hSum
      refine le_trans hSum ?_
      have hAlg : (4 * (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1))) *
          (35 * 16000 * (24 : ℝ) ^ (M - 1 - 3) * ((tauMax (4 * n ^ 2) : ℝ) ^ 2) *
            (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2) / (n : ℝ))) =
          (4480 * (24 : ℝ) ^ (M - 1 - 3)) * ((tauMax (4 * n ^ 2) : ℝ) / (n : ℝ)) *
          ((2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
            (500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 1) * ((n : ℝ) ^ (2 * (M - 1) - 2)))) := by ring
      rw [hAlg]
      have hC1 : 4480 * (24 : ℝ) ^ (M - 1 - 3) ≤ 40000 * (24 : ℝ) ^ M := by have : (0 : ℝ) ≤ (24 : ℝ) ^ M := (by positivity); linarith [h24Le (M - 1 - 3) (by omega)]
      have hC2 : (tauMax (4 * n ^ 2) : ℝ) / (n : ℝ) ≤ B_fac / (n : ℝ) := div_le_div_of_nonneg_right hBGeTau hnPos.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul hC1 hC2 (by positivity) (by positivity)) (by positivity)
  | tier2 L₁ L₂ T =>
    dsimp only [ConResIdx.pathLen] at hFibInt hFibUnp
    have hVal1 : IsValidBdyLine RB2 R_bdy L₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.1.1
    have hVal2 : IsValidBdyLine RB2 R_bdy L₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.1.2.1
    have hF2 : 500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
        (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 4) =
        500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2)) := by
      simpa [show M - 2 - 2 = M - 4 by omega] using hFloorAlg (M - 2) (by omega)
    dsimp only [conResGeoFloor]
    have hFloorEq : (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
        500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
        (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 4) =
        (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
        (500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2))) := by
      rw [← hF2]; ring
    rw [hFloorEq]
    by_cases h0i : iStar.1 = 0
    · -- `iStar = 0`: `a ∈ bdyLinePts L₁ ∩ l` (`≤ 1`), `b ∈ bdyLinePts L₂` (`≤ 4 * 2n / (h₂ + 1)`)!
      have hCap1 : ((bdyLinePts L₁ ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤ 1 := by
        exact_mod_cast card_bdyLinePts_inter_band1Line_le_one hR0 hVal1 l
      have hL2Card := card_bdyLinePts_le_four_mul hRB2 hVal2 (hBdyHLe L₂)
      set Dom := (bdyLinePts L₁ ∩ latticeLinePts l.dir l.toLatticeIntercept) ×ˢ bdyLinePts L₂
      have hDomCard : (Dom.card : ℝ) ≤ 4 * (B_fac / (n : ℝ)) *
          (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) := by
        rw [Finset.card_product, Nat.cast_mul]
        have hH1 : (bdyLineHeight L₁ : ℝ) + 1 ≤ B_fac :=
          le_trans (by have : (bdyLineHeight L₁ : ℝ) ≤ (R_bdy : ℝ) := (by exact_mod_cast hVal1.2.2); linarith) hBGeR
        have h1Le : (1 : ℝ) ≤ B_fac / ((bdyLineHeight L₁ : ℝ) + 1) := (one_le_div (by positivity)).mpr hH1
        calc _ ≤ 1 * (4 * (2 * (n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1))) :=
              mul_le_mul hCap1 hL2Card (Nat.cast_nonneg _) zero_le_one
          _ ≤ (B_fac / ((bdyLineHeight L₁ : ℝ) + 1)) * (4 * (2 * (n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_right h1Le (by positivity)
          _ = 4 * (B_fac / (n : ℝ)) * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) := by
              have h1p : (bdyLineHeight L₁ : ℝ) + 1 ≠ 0 := by positivity
              have h2p : (bdyLineHeight L₂ : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hnPos.ne', h1p, h2p] <;> ring
      have hPart : (F.card : ℝ) ≤ ∑ ab ∈ Dom,
          (((conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T)).filter fun f =>
            f (spineSlot (0 : Fin ((M - 2) + 1))) = ab.1 ∧ f (spineSlot (Fin.last (M - 2))) = ab.2).card : ℝ) := by
        have hSub : F ⊆ Dom.biUnion (fun ab =>
            (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T)).filter fun f =>
              f (spineSlot (0 : Fin ((M - 2) + 1))) = ab.1 ∧ f (spineSlot (Fin.last (M - 2))) = ab.2) := by
          intro f hf
          have hBdy := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.1
          have hOnL := (Finset.mem_filter.mp hf).2
          have hEq0 : f (spineSlot (0 : Fin ((M - 2) + 1))) = f iStar := congrArg f (Fin.ext (by change 0 = iStar.1; omega))
          exact Finset.mem_biUnion.mpr ⟨(f (spineSlot (0 : Fin ((M - 2) + 1))), f (spineSlot (Fin.last (M - 2)))),
            Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hBdy.2.2.1, hEq0 ▸ hOnL⟩, hBdy.2.2.2.1⟩,
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, rfl, rfl⟩⟩
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hSum : (F.card : ℝ) ≤ (4 * (B_fac / (n : ℝ)) * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)))) *
            (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
            (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2))) := by
        calc (F.card : ℝ)
            ≤ ∑ _ab ∈ Dom, (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2))) :=
              le_trans hPart (Finset.sum_le_sum fun ab _ => hFibUnp ab.1 ab.2)
          _ = (Dom.card : ℝ) * (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * (B_fac / (n : ℝ)) * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)))) *
                (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2))) :=
              mul_le_mul_of_nonneg_right hDomCard (by positivity)
      refine le_trans hSum ?_
      have hAlg : (4 * (B_fac / (n : ℝ)) * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)))) *
          (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2))) =
          (128 * (24 : ℝ) ^ (M - 2 - 2)) * (B_fac / (n : ℝ)) *
          ((2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
            (500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2)))) := by ring
      rw [hAlg]
      have hC1 : 128 * (24 : ℝ) ^ (M - 2 - 2) ≤ 40000 * (24 : ℝ) ^ M := by have : (0 : ℝ) ≤ (24 : ℝ) ^ M := (by positivity); linarith [h24Le (M - 2 - 2) (by omega)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (by positivity)) (by positivity)
    · by_cases hLi : iStar.1 = 2 * (M - 2)
      · -- `iStar = 2*(M - 2)`: `a ∈ bdyLinePts L₁`, `b ∈ bdyLinePts L₂ ∩ l` (`≤ 1`)!
        have hCap2 : ((bdyLinePts L₂ ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤ 1 := by
          exact_mod_cast card_bdyLinePts_inter_band1Line_le_one hR0 hVal2 l
        have hL1Card := card_bdyLinePts_le_four_mul hRB2 hVal1 (hBdyHLe L₁)
        set Dom := bdyLinePts L₁ ×ˢ (bdyLinePts L₂ ∩ latticeLinePts l.dir l.toLatticeIntercept)
        have hDomCard : (Dom.card : ℝ) ≤ 4 * (B_fac / (n : ℝ)) *
            (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) := by
          rw [Finset.card_product, Nat.cast_mul]
          have hH2 : (bdyLineHeight L₂ : ℝ) + 1 ≤ B_fac :=
            le_trans (by have : (bdyLineHeight L₂ : ℝ) ≤ (R_bdy : ℝ) := (by exact_mod_cast hVal2.2.2); linarith) hBGeR
          have h1Le : (1 : ℝ) ≤ B_fac / ((bdyLineHeight L₂ : ℝ) + 1) := (one_le_div (by positivity)).mpr hH2
          calc _ ≤ (4 * (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1))) * 1 :=
                mul_le_mul hL1Card hCap2 (Nat.cast_nonneg _) (by positivity)
            _ ≤ (4 * (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1))) * (B_fac / ((bdyLineHeight L₂ : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left h1Le (by positivity)
            _ = 4 * (B_fac / (n : ℝ)) * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) := by
                have h1p : (bdyLineHeight L₁ : ℝ) + 1 ≠ 0 := by positivity
                have h2p : (bdyLineHeight L₂ : ℝ) + 1 ≠ 0 := by positivity
                field_simp [hnPos.ne', h1p, h2p] <;> ring
        have hPart : (F.card : ℝ) ≤ ∑ ab ∈ Dom,
            (((conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T)).filter fun f =>
              f (spineSlot (0 : Fin ((M - 2) + 1))) = ab.1 ∧ f (spineSlot (Fin.last (M - 2))) = ab.2).card : ℝ) := by
          have hSub : F ⊆ Dom.biUnion (fun ab =>
              (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T)).filter fun f =>
                f (spineSlot (0 : Fin ((M - 2) + 1))) = ab.1 ∧ f (spineSlot (Fin.last (M - 2))) = ab.2) := by
            intro f hf
            have hBdy := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.1
            have hOnL := (Finset.mem_filter.mp hf).2
            have hEqL : f (spineSlot (Fin.last (M - 2))) = f iStar := congrArg f (Fin.ext (by change 2 * (M - 2) = iStar.1; omega))
            exact Finset.mem_biUnion.mpr ⟨(f (spineSlot (0 : Fin ((M - 2) + 1))), f (spineSlot (Fin.last (M - 2)))),
              Finset.mem_product.mpr ⟨hBdy.2.2.1, Finset.mem_inter.mpr ⟨hBdy.2.2.2.1, hEqL ▸ hOnL⟩⟩,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, rfl, rfl⟩⟩
          exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
        have hSum : (F.card : ℝ) ≤ (4 * (B_fac / (n : ℝ)) * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)))) *
              (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
              (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2))) := by
          calc (F.card : ℝ)
              ≤ ∑ _ab ∈ Dom, (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                  (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2))) :=
                le_trans hPart (Finset.sum_le_sum fun ab _ => hFibUnp ab.1 ab.2)
            _ = (Dom.card : ℝ) * (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                  (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (4 * (B_fac / (n : ℝ)) * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)))) *
                  (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) *
                  (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2))) :=
                mul_le_mul_of_nonneg_right hDomCard (by positivity)
        refine le_trans hSum ?_
        have hAlg : (4 * (B_fac / (n : ℝ)) * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)))) *
            (16000 * (24 : ℝ) ^ (M - 2 - 2) * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2))) =
            (128 * (24 : ℝ) ^ (M - 2 - 2)) * (B_fac / (n : ℝ)) *
            ((2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
              (500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2)))) := by ring
        rw [hAlg]
        have hC1 : 128 * (24 : ℝ) ^ (M - 2 - 2) ≤ 40000 * (24 : ℝ) ^ M := by have : (0 : ℝ) ≤ (24 : ℝ) ^ M := (by positivity); linarith [h24Le (M - 2 - 2) (by omega)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (by positivity)) (by positivity)
      · -- Interior `1 ≤ iStar.1 ≤ 2*(M - 2) - 1`: sum `hFibInt` over `bdyLinePts L₁ ×ˢ bdyLinePts L₂`!
        have hInt : 1 ≤ iStar.1 ∧ iStar.1 ≤ 2 * (M - 2) - 1 := by
          have := iStar.2; dsimp [ConResIdx.pathLen] at *; omega
        have hL12Card : (((bdyLinePts L₁ ×ˢ bdyLinePts L₂).card : ℝ)) ≤
            32 * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) := by
          rw [Finset.card_product, Nat.cast_mul]
          calc _ ≤ (4 * (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1))) *
                (4 * (2 * (n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1))) :=
                mul_le_mul (card_bdyLinePts_le_four_mul hRB2 hVal1 (hBdyHLe L₁))
                  (card_bdyLinePts_le_four_mul hRB2 hVal2 (hBdyHLe L₂)) (Nat.cast_nonneg _) (by positivity)
            _ = _ := by
                have h1p : (bdyLineHeight L₁ : ℝ) + 1 ≠ 0 := by positivity
                have h2p : (bdyLineHeight L₂ : ℝ) + 1 ≠ 0 := by positivity
                field_simp [h1p, h2p] <;> ring
        have hPart : (F.card : ℝ) ≤ ∑ ab ∈ bdyLinePts L₁ ×ˢ bdyLinePts L₂,
            (((conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T)).filter fun f =>
              f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept ∧
              f (spineSlot (0 : Fin ((M - 2) + 1))) = ab.1 ∧ f (spineSlot (Fin.last (M - 2))) = ab.2).card : ℝ) := by
          have hSub : F ⊆ (bdyLinePts L₁ ×ˢ bdyLinePts L₂).biUnion (fun ab =>
              (conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T)).filter fun f =>
                f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept ∧
                f (spineSlot (0 : Fin ((M - 2) + 1))) = ab.1 ∧ f (spineSlot (Fin.last (M - 2))) = ab.2) := by
            intro f hf
            have hBdy := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.1
            exact Finset.mem_biUnion.mpr ⟨(f (spineSlot (0 : Fin ((M - 2) + 1))), f (spineSlot (Fin.last (M - 2)))),
              Finset.mem_product.mpr ⟨hBdy.2.2.1, hBdy.2.2.2.1⟩,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2, rfl, rfl⟩⟩
          exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
        have hSum : (F.card : ℝ) ≤ (32 * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)))) *
              (35 * 16000 * (24 : ℝ) ^ (M - 2 - 3) * ((tauMax (4 * n ^ 2) : ℝ) ^ 2) *
                (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 3))) := by
          calc (F.card : ℝ)
              ≤ ∑ _ab ∈ bdyLinePts L₁ ×ˢ bdyLinePts L₂,
                  (35 * 16000 * (24 : ℝ) ^ (M - 2 - 3) * ((tauMax (4 * n ^ 2) : ℝ) ^ 2) *
                    (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 3))) :=
                le_trans hPart (Finset.sum_le_sum fun ab _ => hFibInt hInt ab.1 ab.2)
            _ = ((bdyLinePts L₁ ×ˢ bdyLinePts L₂).card : ℝ) *
                  (35 * 16000 * (24 : ℝ) ^ (M - 2 - 3) * ((tauMax (4 * n ^ 2) : ℝ) ^ 2) *
                    (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 3))) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (32 * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)))) *
                  (35 * 16000 * (24 : ℝ) ^ (M - 2 - 3) * ((tauMax (4 * n ^ 2) : ℝ) ^ 2) *
                    (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 3))) :=
                mul_le_mul_of_nonneg_right hL12Card (by positivity)
        have hN : (n : ℝ) ^ (2 * (M - 2) - 3) = (n : ℝ) ^ (2 * (M - 2) - 2) / (n : ℝ) := by
          rw [eq_div_iff hnPos.ne', ← pow_succ, show 2 * (M - 2) - 3 + 1 = 2 * (M - 2) - 2 by omega]
        rw [hN] at hSum
        refine le_trans hSum ?_
        have hAlg : (32 * (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)))) *
            (35 * 16000 * (24 : ℝ) ^ (M - 2 - 3) * ((tauMax (4 * n ^ 2) : ℝ) ^ 2) *
              (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2) / (n : ℝ))) =
            (35840 * (24 : ℝ) ^ (M - 2 - 3)) * ((tauMax (4 * n ^ 2) : ℝ) / (n : ℝ)) *
            ((2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
              (500 * (tauMax (4 * n ^ 2) : ℝ) * (Real.log (n : ℝ)) ^ (M - 2) * ((n : ℝ) ^ (2 * (M - 2) - 2)))) := by ring
        rw [hAlg]
        have hC1 : 35840 * (24 : ℝ) ^ (M - 2 - 3) ≤ 40000 * (24 : ℝ) ^ M := by have : (0 : ℝ) ≤ (24 : ℝ) ^ M := (by positivity); linarith [h24Le (M - 2 - 3) (by omega)]
        have hC2 : (tauMax (4 * n ^ 2) : ℝ) / (n : ℝ) ≤ B_fac / (n : ℝ) := div_le_div_of_nonneg_right hBGeTau hnPos.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul hC1 hC2 (by positivity) (by positivity)) (by positivity)

end NoThreeInLine.Closure

