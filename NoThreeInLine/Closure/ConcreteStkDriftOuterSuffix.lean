import NoThreeInLine.Closure.ConcreteStkDriftOuterBasics

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-- Pure-macro `(M_stk - 1)`-triple suffix template obtained by peeling the depth-1 root triple
    from a maximal-depth (`r.len.1 + 1 = M_stk`) stacking index `r`. -/
def stkResOuterSufTpl {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) (hMax : r.len.1 + 1 = M_stk) :
    Band3PathTemplateRes R0 M_dir m_micro D₀ (M_stk - 1) where
  region := fun i => r.template.region ⟨2 + i.1, by have := i.2; omega⟩
  midPlaced := fun j => r.template.midPlaced ⟨1 + j.1, by have := j.2; omega⟩
  sig := fun i => r.template.sig ⟨2 + i.1, by have := i.2; omega⟩

lemma stkP3_isPlaced_stkResOuterSufTpl_eq {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) (hMax : r.len.1 + 1 = M_stk)
    (i : Fin (2 * (M_stk - 1) + 1)) :
    (stkResOuterSufTpl r hMax).isPlaced i =
      r.template.isPlaced ⟨2 + i.1, by have := i.2; omega⟩ := by
  unfold Band3PathTemplateRes.isPlaced; dsimp only [stkResOuterSufTpl]
  by_cases hOdd : i.1 % 2 = 1
  · rw [dif_pos hOdd, dif_pos (by omega)]
    congr 1; apply Fin.ext; dsimp only; omega
  · rw [dif_neg hOdd, dif_neg (by omega)]

lemma stkP3_isPlaced_stkResOuterSufTpl_rev {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) (hMax : r.len.1 + 1 = M_stk)
    (k : Fin (2 * (r.len.1 + 1) + 1)) (hk2 : 2 ≤ k.1) :
    (stkResOuterSufTpl r hMax).isPlaced ⟨k.1 - 2, by have := k.2; omega⟩ =
      r.template.isPlaced k := by
  rw [stkP3_isPlaced_stkResOuterSufTpl_eq r hMax ⟨k.1 - 2, by have := k.2; omega⟩]
  congr 1; apply Fin.ext; dsimp only; omega

/-- Tier-0 `ConResIdx` of length `M_stk - 1` linking depth-1 vertex `x` to outer endpoint `z`. -/
def stkResOuterConIdx {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) (hMax : r.len.1 + 1 = M_stk)
    (x z : Fin n × Fin n) :
    ConResIdx n R0 M_dir m_micro D₀ (M_stk - 1) :=
  ConResIdx.tier0 x z (stkResOuterSufTpl r hMax)

lemma stkP3_finset_mem_filter_val_p3 {α : Type*} {s : Finset α} {p : α → Prop}
    {dp : DecidablePred p} {a : α} (h : a ∈ @Finset.filter α p dp s) : a ∈ s ∧ p a :=
  (@Finset.mem_filter α p dp s a).mp h

lemma stkP3_finset_mem_filter_mk_p3 {α : Type*} {s : Finset α} {p : α → Prop}
    {dp : DecidablePred p} {a : α} (h : a ∈ s ∧ p a) : a ∈ @Finset.filter α p dp s :=
  (@Finset.mem_filter α p dp s a).mpr h

lemma stkP3_finset_card_filter_congr_dec_p3 {α : Type*} {s : Finset α} {p : α → Prop}
    {dp₁ dp₂ : DecidablePred p} :
    (@Finset.filter α p dp₁ s).card = (@Finset.filter α p dp₂ s).card :=
  congrArg Finset.card (Finset.ext fun a => by
    rw [@Finset.mem_filter α p dp₁ s a, @Finset.mem_filter α p dp₂ s a])

lemma stkP3_stkRes_outer_freeOpenSlots_eq_p3 {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) (hMax : r.len.1 + 1 = M_stk)
    (x z : Fin n × Fin n) :
    (stkResOuterConIdx r hMax x z).freeOpenSlots =
      (stkResOuterSufTpl r hMax).openSlots.filter fun i => ¬ (i.1 = 0 ∨ i.1 = 2 * (M_stk - 1)) := by
  unfold ConResIdx.freeOpenSlots stkResOuterConIdx
  dsimp only [ConResIdx.template, ConResIdx.isPinnedSlot, ConResIdx.pathLen]
  exact Finset.ext fun i =>
    ⟨fun h => stkP3_finset_mem_filter_mk_p3 (stkP3_finset_mem_filter_val_p3 h),
     fun h => stkP3_finset_mem_filter_mk_p3 (stkP3_finset_mem_filter_val_p3 h)⟩

lemma stkP3_stkRes_outer_geoLe_p3 {n M_dir RB2 m_micro D₀ M_stk : ℕ}
    (hn : 0 < n) (hLogPos : 0 < Real.log (n : ℝ)) (hm : 0 < m_micro)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hMax : r.len.1 + 1 = M_stk) (hMstk2 : 2 ≤ M_stk) :
    (((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk (stkResDepth1Prefix r)).card : ℝ) +
        stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk (stkResDepth1Prefix r)) *
      ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M_stk - 1) ≤
      ((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) +
        stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r := by
  have hLenL : r.len.1 = M_stk - 1 := Nat.eq_sub_of_add_eq hMax
  have hG0Le : ((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk (stkResDepth1Prefix r)).card : ℝ) ≤
      stkResDepth1Geo hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r :=
    stkP3_card_stkGeoRealizationsRes_depth1_le_stkResDepth1Geo hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r
  have hEnv0 : stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk (stkResDepth1Prefix r) *
      ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M_stk - 1) =
      stkResGeoFloor certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk r := by
    rw [stkResGeoEnv_of_len_zero _ _ _ _ _ _ _ (stkResDepth1Prefix r) rfl]
    unfold stkResGeoFloor; dsimp only [stkResDepth1Prefix, StkResIdx.pathLen]
    by_cases hMicro : (r.template.region ⟨1, by omega⟩).1.isRight = true ∨
        (r.template.region ⟨2, by omega⟩).1.isRight = true
    · simp only [hMicro, ↓reduceIte]
      rw [pow_zero, mul_one,
        show ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M_stk - 1) = ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.len.1 from congrArg _ hLenL.symm]
    · simp only [hMicro, ↓reduceIte]
      rw [← pow_add, show 0 + 1 + (M_stk - 1) = r.len.1 + 1 by omega]
  have hEnvR : stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r =
      stkResDepth1Geo hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r *
        ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M_stk - 1) +
      stkResGeoFloor certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk r := by
    unfold stkResGeoEnv; rw [if_neg (by omega : r.len.1 ≠ 0), hLenL]
  rw [add_mul, hEnv0, hEnvR]
  have h1 := mul_le_mul_of_nonneg_right hG0Le (pow_nonneg (mul_nonneg (sq_nonneg (n : ℝ)) hLogPos.le) (M_stk - 1))
  linarith only [h1, Nat.cast_nonneg (α := ℝ) (stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card]

lemma stkP3_stkRes_outer_placed_prod_split_p3 {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) (hMax : r.len.1 + 1 = M_stk) (hMstk2 : 2 ≤ M_stk)
    (g : Band3RegionRes R0 M_dir m_micro D₀ → Band1StateSig R0 → ℝ) :
    (∏ i ∈ (stkResDepth1Prefix r).template.nonRootPlacedSlots,
        g ((stkResDepth1Prefix r).template.region i) ((stkResDepth1Prefix r).template.sig i)) *
      (∏ i ∈ (stkResOuterSufTpl r hMax).placedSlots,
        g ((stkResOuterSufTpl r hMax).region i) ((stkResOuterSufTpl r hMax).sig i)) =
      ∏ i ∈ r.template.nonRootPlacedSlots, g (r.template.region i) (r.template.sig i) := by
  have hUPl : r.template.nonRootPlacedSlots =
      r.template.nonRootPlacedSlots.filter (fun i => ¬ 3 ≤ i.1) ∪
      r.template.nonRootPlacedSlots.filter (fun i => 3 ≤ i.1) := by
    rw [Finset.union_comm]; exact (stkP3_filter_union_filter_not_self _ _).symm
  conv_rhs => rw [hUPl, Finset.prod_union (stkP3_disjoint_filter_filter_not_self _ _ _).symm]
  congr 1
  · refine Finset.prod_bij (fun i _ => (⟨i.1, by have hi2 := i.2; dsimp only [stkResDepth1Prefix, StkResIdx.pathLen] at hi2 ⊢; omega⟩ : Fin (2 * r.pathLen + 1))) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi; rcases stkP3_mem_nonRootPlacedSlots_iff.mp hi with ⟨hP, hi0⟩
      have hi2 := i.2; dsimp only [stkResDepth1Prefix, StkResIdx.pathLen] at hi2
      exact Finset.mem_filter.mpr ⟨stkP3_mem_nonRootPlacedSlots_iff.mpr ⟨(stkP3_isPlaced_stkResDepth1Prefix_eq r i).symm.trans hP, hi0⟩, by dsimp only; omega⟩
    · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
    · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkP, hkLt⟩
      rcases stkP3_mem_nonRootPlacedSlots_iff.mp hkP with ⟨hP, hk0⟩
      exact ⟨⟨k.1, by dsimp only [stkResDepth1Prefix, StkResIdx.pathLen]; omega⟩,
        stkP3_mem_nonRootPlacedSlots_iff.mpr ⟨(stkP3_isPlaced_stkResDepth1Prefix_rev r k (by omega)).trans hP, hk0⟩, Fin.ext rfl⟩
  · refine Finset.prod_bij (fun i _ => (⟨2 + i.1, by have hi2 := i.2; dsimp only [StkResIdx.pathLen]; omega⟩ : Fin (2 * r.pathLen + 1))) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      have hi1 : 1 ≤ i.1 := by
        have hP := stkP3_mem_placedSlots_iff.mp hi; unfold Band3PathTemplateRes.isPlaced at hP
        by_contra h; rw [dif_neg (by omega)] at hP; cases hP
      exact Finset.mem_filter.mpr ⟨stkP3_mem_nonRootPlacedSlots_iff.mpr ⟨(stkP3_isPlaced_stkResOuterSufTpl_eq r hMax i).symm.trans (stkP3_mem_placedSlots_iff.mp hi), by dsimp only; omega⟩, by dsimp only; omega⟩
    · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
    · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkP, hk3⟩
      have hk2 := k.2
      exact ⟨⟨k.1 - 2, by omega⟩,
        stkP3_mem_placedSlots_iff.mpr ((stkP3_isPlaced_stkResOuterSufTpl_rev r hMax k (by omega)).trans (stkP3_mem_nonRootPlacedSlots_iff.mp hkP).1),
        Fin.ext (by dsimp only; omega)⟩

lemma stkP3_stkRes_outer_open_prod_split_p3 {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) (hMax : r.len.1 + 1 = M_stk) (hMstk2 : 2 ≤ M_stk)
    (g : Band3RegionRes R0 M_dir m_micro D₀ → Band1StateSig R0 → ℝ) :
    (∏ i ∈ (stkResDepth1Prefix r).template.nonRootOpenSlots,
        g ((stkResDepth1Prefix r).template.region i) ((stkResDepth1Prefix r).template.sig i)) *
      (∏ i ∈ (stkResOuterSufTpl r hMax).openSlots.filter (fun i => ¬ (i.1 = 0 ∨ i.1 = 2 * (M_stk - 1))),
        g ((stkResOuterSufTpl r hMax).region i) ((stkResOuterSufTpl r hMax).sig i)) *
      g (r.template.region (Fin.last (2 * r.pathLen))) (r.template.sig (Fin.last (2 * r.pathLen))) =
      ∏ i ∈ r.template.nonRootOpenSlots, g (r.template.region i) (r.template.sig i) := by
  let lastSlot : Fin (2 * r.pathLen + 1) := Fin.last (2 * r.pathLen)
  have hEndMem : lastSlot ∈ r.template.nonRootOpenSlots :=
    stkP3_mem_nonRootOpenSlots_iff.mpr ⟨by unfold Band3PathTemplateRes.isPlaced; simp [lastSlot, StkResIdx.pathLen],
      by simp [lastSlot, StkResIdx.pathLen]⟩
  have hErase : r.template.nonRootOpenSlots.erase lastSlot =
      (r.template.nonRootOpenSlots.erase lastSlot).filter (fun i => ¬ 3 ≤ i.1) ∪
      (r.template.nonRootOpenSlots.erase lastSlot).filter (fun i => 3 ≤ i.1) := by
    rw [Finset.union_comm]; exact (stkP3_filter_union_filter_not_self _ _).symm
  conv_rhs => rw [← Finset.mul_prod_erase r.template.nonRootOpenSlots _ hEndMem, hErase, Finset.prod_union (stkP3_disjoint_filter_filter_not_self _ _ _).symm]
  have h1 : (∏ i ∈ (stkResDepth1Prefix r).template.nonRootOpenSlots,
        g ((stkResDepth1Prefix r).template.region i) ((stkResDepth1Prefix r).template.sig i)) =
      ∏ i ∈ (r.template.nonRootOpenSlots.erase lastSlot).filter (fun i => ¬ 3 ≤ i.1),
        g (r.template.region i) (r.template.sig i) := by
    refine Finset.prod_bij (fun i _ => (⟨i.1, by have hi2 := i.2; dsimp only [stkResDepth1Prefix, StkResIdx.pathLen] at hi2 ⊢; omega⟩ : Fin (2 * r.pathLen + 1))) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi; rcases stkP3_mem_nonRootOpenSlots_iff.mp hi with ⟨hO, hi0⟩
      have hi2 := i.2; dsimp only [stkResDepth1Prefix, StkResIdx.pathLen] at hi2
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [lastSlot, StkResIdx.pathLen] at this; omega,
        stkP3_mem_nonRootOpenSlots_iff.mpr ⟨(stkP3_isPlaced_stkResDepth1Prefix_eq r i).symm.trans hO, hi0⟩⟩, by dsimp only; omega⟩
    · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
    · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkE, hkLt⟩
      rcases stkP3_mem_nonRootOpenSlots_iff.mp (Finset.mem_erase.mp hkE).2 with ⟨hO, hk0⟩
      exact ⟨⟨k.1, by dsimp only [stkResDepth1Prefix, StkResIdx.pathLen]; omega⟩,
        stkP3_mem_nonRootOpenSlots_iff.mpr ⟨(stkP3_isPlaced_stkResDepth1Prefix_rev r k (by omega)).trans hO, hk0⟩, Fin.ext rfl⟩
  have h2 : (∏ i ∈ (stkResOuterSufTpl r hMax).openSlots.filter (fun i => ¬ (i.1 = 0 ∨ i.1 = 2 * (M_stk - 1))),
        g ((stkResOuterSufTpl r hMax).region i) ((stkResOuterSufTpl r hMax).sig i)) =
      ∏ i ∈ (r.template.nonRootOpenSlots.erase lastSlot).filter (fun i => 3 ≤ i.1),
        g (r.template.region i) (r.template.sig i) := by
    refine Finset.prod_bij (fun i _ => (⟨2 + i.1, by have hi2 := i.2; dsimp only [StkResIdx.pathLen]; omega⟩ : Fin (2 * r.pathLen + 1))) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi; rcases Finset.mem_filter.mp hi with ⟨hiO, hiNP⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [lastSlot, StkResIdx.pathLen] at this; omega,
        stkP3_mem_nonRootOpenSlots_iff.mpr ⟨(stkP3_isPlaced_stkResOuterSufTpl_eq r hMax i).symm.trans (stkP3_mem_openSlots_iff.mp hiO), by dsimp only; omega⟩⟩, by dsimp only; omega⟩
    · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
    · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkE, hk3⟩
      rcases Finset.mem_erase.mp hkE with ⟨hkNe, hkO⟩
      have hkLt : k.1 < 2 * (r.len.1 + 1) := by
        have hk2 := k.2; have hNeV : k.1 ≠ 2 * r.pathLen := fun h => hkNe (Fin.ext (by simp [lastSlot]; exact h))
        dsimp only [StkResIdx.pathLen] at hk2 hNeV; omega
      exact ⟨⟨k.1 - 2, by omega⟩,
        Finset.mem_filter.mpr ⟨stkP3_mem_openSlots_iff.mpr ((stkP3_isPlaced_stkResOuterSufTpl_rev r hMax k (by omega)).trans (stkP3_mem_nonRootOpenSlots_iff.mp hkO).1), by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩
  rw [h1, h2]; ring

lemma stkP3_conBeta0Prod_le_one_p3 {n M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ) :
    conBeta0Prod r k ≤ 1 := by
  unfold conBeta0Prod
  exact Finset.prod_le_one₀
    (fun _ _ => Finset.prod_nonneg fun _ _ => by unfold band1Beta0Step band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)
    (fun _ _ => Finset.prod_le_one₀
      (fun _ _ => by unfold band1Beta0Step band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)
      (fun _ _ => by unfold band1Beta0Step band1Beta0StepGen beta0Of; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _))))

end NoThreeInLine.Closure
