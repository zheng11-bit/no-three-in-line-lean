import NoThreeInLine.Closure.ConcreteStkDriftPart2

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

set_option maxHeartbeats 2800000

private lemma stkThin_isPlaced {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk)
    (i : Fin (2 * ((stkResDepth1Prefix r).len.1 + 1) + 1)) :
    (stkResDepth1Prefix r).template.isPlaced i =
      r.template.isPlaced ⟨i.1, by have hi := i.2; dsimp only [stkResDepth1Prefix] at hi; omega⟩ := by
  unfold Band3PathTemplateRes.isPlaced; dsimp only [stkResDepth1Prefix]
  by_cases hOdd : i.1 % 2 = 1
  · rw [dif_pos hOdd, dif_pos hOdd]
    congr 1; apply Fin.ext; have hi := i.2; dsimp only [stkResDepth1Prefix] at hi; dsimp only; omega
  · rw [dif_neg hOdd, dif_neg hOdd]

/-- Single-index site-thinning spike event for `StkResIdx` (uses `m_micro / RB2` point-pin cap `M_w`)! -/
def stkBadThinSingle {n M_dir RB2 m_micro D₀ : ℕ} (hn : 0 < n) (hm : 0 < m_micro)
    (C_stk1 C_stk_all P_thin_max : ℝ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : Prop :=
  let p := certScheduleBaseActual
  let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
  let st' := ω ⟨j + 1, Nat.succ_lt_succ hj⟩
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let K_op : ℕ := 2 * p.Mstk + 1
  let m := r.template.nonRootOpenSlots.card
  let vSc0 := stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j
  let F_pl := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
    (∀ i ∈ r.template.nonRootPlacedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r.template.nonRootOpenSlots, f i ∈ st.openSet)
  let N_u : (Fin n × Fin n) → ℝ := fun u => ((F_pl.filter fun f => ∃ i ∈ r.template.nonRootOpenSlots, f i = u).card : ℝ)
  let C_w : ℝ := max 64 C_stk1
  let C_pt_stk : ℝ := 64 * (C_stk_all + 1) * C_w ^ p.Mstk
  let M_w : ℝ := ((m : ℝ) + 1) * ((2 : ℝ) ^ (D * K_op) * C_pt_stk) * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0
  let E_cap : ℝ := (m : ℝ) * P_thin_max * ((2 : ℝ) ^ (D * K_op) * C_stk_all * vSc0)
  2 * E_cap + M_w * (Real.log (n : ℝ)) ^ 2 < ∑ u ∈ obsThinnedSites st st', N_u u

/-- Combined site-thinning spike event for `stkResPostZProc` covering BOTH `r` AND (when `1 ≤ r.len.1`) `stkResPrefix r hLen`! -/
def stkBadThinStep {n M_dir RB2 m_micro D₀ : ℕ} (hn : 0 < n) (hm : 0 < m_micro)
    (C_stk1 C_stk_all P_thin_max : ℝ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : Prop :=
  stkBadThinSingle (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r j hj ω ∨
  ∃ hLen : 1 ≤ r.len.1, stkBadThinSingle (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max (stkResPrefix r hLen) j hj ω

/-- Conditional probability bound `P(stkBadThinSingle r j | ℱ_j) ≤ exp(-(ln n)^2)` via `weighted_bern_chernoff_le`! -/
theorem condProb_stkBadThinSingle_le {n M_dir RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMicroRB2Eps : (m_micro : ℝ) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0))
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    {C_stk1 C_stk_all P_thin_max : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCstkAll : 0 ≤ C_stk_all) (hPthinNN : 0 ≤ P_thin_max)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n)
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hDisj : Disjoint (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed)
    (hNonempty : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0)
    (hThinLe : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet,
      pThinOfState (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) j
        (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u ≤ P_thin_max)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStkAll : ∀ r' : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk,
      IsGoodStkIdx r' → ¬ stkResRetired r' j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) →
      stkResRawCount (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        r' (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) ≤
      C_stk_all * stkResVScale (by omega : 0 < n) M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r' j)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hGood : IsGoodStkIdx r) (hNotRet : ¬ stkResRetired r j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    μ.condExp ℱ j (fun ω' => if stkBadThinSingle (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r j hj ω' then (1 : ℝ) else 0) ω ≤
      Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
  intro p hn N spec μ ℱ
  set st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set K_op : ℕ := 2 * p.Mstk + 1
  set m := r.template.nonRootOpenSlots.card
  set vSc0 := stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j
  set F_pl := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
    (∀ i ∈ r.template.nonRootPlacedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r.template.nonRootOpenSlots, f i ∈ st.openSet)
  set N_u : (Fin n × Fin n) → ℝ := fun u => ((F_pl.filter fun f => ∃ i ∈ r.template.nonRootOpenSlots, f i = u).card : ℝ)
  set C_w : ℝ := max 64 C_stk1
  set C_pt_stk : ℝ := 64 * (C_stk_all + 1) * C_w ^ p.Mstk
  set M_w : ℝ := ((m : ℝ) + 1) * ((2 : ℝ) ^ (D * K_op) * C_pt_stk) * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0
  set E_cap : ℝ := (m : ℝ) * P_thin_max * ((2 : ℝ) ^ (D * K_op) * C_stk_all * vSc0)
  have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j hj.le
  have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb j hj.le
  have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
    have hPos : 0 < μ.fiberProb ℱ j ω := by
      unfold FinProbSpace.fiberProb
      have hS := Finset.single_le_sum (f := fun x => if ℱ.hist j x = ℱ.hist j ω then μ.prob x else 0)
        (fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Finset.mem_univ ω)
      simp only [↓reduceIte] at hS; exact lt_of_lt_of_le hProb hS
    exact hPos.ne'
  have hVS0 := stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r j
  have hMwPos : 0 < M_w := by
    dsimp [M_w, C_pt_stk, C_w]; have : (0 : ℝ) < max 64 C_stk1 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have : (0 : ℝ) < (m_micro : ℝ) := Nat.cast_pos.mpr hm; have : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2; positivity
  have hCardS : ((Fintype.card (Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D * K_op) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have hSig : Fintype.card (Band1StateSig p.R0) = 2 ^ D := by unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]
    rw [hSig, ← pow_mul]; push_cast; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (Nat.add_le_add_right (Nat.mul_le_mul_left 2 r.len.2) 1))
  have hSubFpl : F_pl ⊆ Finset.univ.biUnion fun σ : Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0 =>
      stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r.withTemplate ⟨r.template.midPlaced, r.template.region, σ⟩) st := by
    intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfPl, hfOp⟩
    refine Finset.mem_biUnion.mpr ⟨fun i => siteStateSig st (f i), Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
    · exact hfG
    · intro i hi0 hP; exact hfPl i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, hi0⟩)
    · intro i hi0 hO; exact ⟨hfOp i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO⟩, hi0⟩), rfl⟩
  have hFplCard : (F_pl.card : ℝ) ≤ (2 : ℝ) ^ (D * K_op) * C_stk_all * vSc0 := by
    have hSum : (F_pl.card : ℝ) ≤ ∑ σ : Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0,
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r.withTemplate ⟨r.template.midPlaced, r.template.region, σ⟩) st := by
      simp_rw [stkResRawCount_eq_card_validSet]; exact_mod_cast le_trans (Finset.card_le_card hSubFpl) Finset.card_biUnion_le
    calc (F_pl.card : ℝ) ≤ ∑ _σ : Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0, C_stk_all * vSc0 :=
          le_trans hSum (Finset.sum_le_sum fun σ _ => hStkAll (r.withTemplate ⟨r.template.midPlaced, r.template.region, σ⟩) hGood hNotRet)
      _ = ((Fintype.card (Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) * (C_stk_all * vSc0) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by have := mul_le_mul_of_nonneg_right hCardS (mul_nonneg hCstkAll hVS0.le); linarith
  have hNuLe : ∀ u : Fin n × Fin n, 0 ≤ N_u u ∧ N_u u ≤ M_w := fun u => by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hSub : (F_pl.filter fun f => ∃ i ∈ r.template.nonRootOpenSlots, f i = u) ⊆
        (Finset.univ : Finset (Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0)).biUnion fun σ =>
          r.template.nonRootOpenSlots.biUnion fun i =>
            (stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r.withTemplate ⟨r.template.midPlaced, r.template.region, σ⟩) st).filter fun f => f i = u := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfP, i, hi, hfu⟩
      rcases Finset.mem_biUnion.mp (hSubFpl hfP) with ⟨σ, hσ, hfV⟩
      exact Finset.mem_biUnion.mpr ⟨σ, hσ, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hfV, hfu⟩⟩⟩
    have hEach : ∀ σ : Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0, ∀ i ∈ r.template.nonRootOpenSlots,
        (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r.withTemplate ⟨r.template.midPlaced, r.template.region, σ⟩) st).filter fun f => f i = u).card : ℝ) ≤
        C_pt_stk * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := fun σ i hi => by
      let r_σ := r.withTemplate ⟨r.template.midPlaced, r.template.region, σ⟩
      have hD1G : IsGoodStkIdx (stkResDepth1Prefix r_σ) :=
        ⟨isMacroTailStkIdx_of_len_zero rfl, hGood.2⟩

      have hD1NR : ¬ stkResRetired (stkResDepth1Prefix r_σ) j st := by
        rintro (h1 | ⟨x, hx, hBad⟩); · exact hNotRet (Or.inl h1)
        · refine hNotRet (Or.inr ⟨⟨x.1, by have he : x.val < 3 := x.isLt; omega⟩, ?_, hBad⟩)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hx).2⟩
          have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          exact (stkThin_isPlaced r_σ x).symm.trans hO
      exact stkRes_sharp_point_pin_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMicroRB2Eps hCstk1 hCstkAll
        hInvSt hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy r_σ hGood hNotRet (hStkAll _ hD1G hD1NR) i (Finset.mem_filter.mp hi).2 u
    have hU : N_u u ≤ ∑ σ : Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0, ∑ i ∈ r.template.nonRootOpenSlots,
        (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r.withTemplate ⟨r.template.midPlaced, r.template.region, σ⟩) st).filter fun f => f i = u).card : ℝ) := by
      dsimp only [N_u]
      exact_mod_cast le_trans (le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le) (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    calc N_u u ≤ ∑ _σ : Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0, ∑ _i ∈ r.template.nonRootOpenSlots, (C_pt_stk * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0) :=
          le_trans hU (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i hi => hEach σ i hi)
      _ = ((Fintype.card (Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) * ((m : ℝ) * (C_pt_stk * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
      _ ≤ (2 : ℝ) ^ (D * K_op) * (((m : ℝ) + 1) * (C_pt_stk * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0)) := by
          have h0 : 0 ≤ C_pt_stk * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by
            dsimp [C_pt_stk, C_w]; have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity
          exact mul_le_mul hCardS (mul_le_mul_of_nonneg_right (by linarith) h0) (by positivity) (by positivity)
      _ = M_w := by dsimp [M_w]; ring
  have hExpLe : (∑ u : Fin n × Fin n, N_u u * pThinOfState spec j st u) ≤ E_cap := by
    have hSumNu : (∑ u : Fin n × Fin n, N_u u) ≤ (m : ℝ) * (F_pl.card : ℝ) := by
      have hSwap : (∑ u : Fin n × Fin n, N_u u) = ∑ f ∈ F_pl, ∑ u : Fin n × Fin n, if ∃ i ∈ r.template.nonRootOpenSlots, f i = u then (1 : ℝ) else 0 := by
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        dsimp only [N_u]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

      rw [hSwap]
      calc _ ≤ ∑ _f ∈ F_pl, (m : ℝ) := by
            refine Finset.sum_le_sum fun f _ => ?_
            have hSub : (Finset.univ.filter fun u => ∃ i ∈ r.template.nonRootOpenSlots, f i = u) ⊆ r.template.nonRootOpenSlots.image f := fun u hu => by
              rcases (Finset.mem_filter.mp hu).2 with ⟨i, hi, rfl⟩; exact Finset.mem_image_of_mem f hi
            have hC : ((Finset.univ.filter fun u => ∃ i ∈ r.template.nonRootOpenSlots, f i = u).card : ℝ) ≤ (m : ℝ) := by
              exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_image_le
            rwa [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (m : ℝ) * (F_pl.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    calc ∑ u : Fin n × Fin n, N_u u * pThinOfState spec j st u
        ≤ ∑ u : Fin n × Fin n, N_u u * P_thin_max := by
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hu : u ∈ st.openSet
          · exact mul_le_mul_of_nonneg_left (hThinLe u hu) (hNuLe u).1
          · have hNu0 : N_u u = 0 := by
              dsimp [N_u]; rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              rintro f hf ⟨i, hi, rfl⟩; exact hu ((Finset.mem_filter.mp hf).2.2 i hi)
            rw [hNu0, zero_mul, zero_mul]
      _ = (∑ u : Fin n × Fin n, N_u u) * P_thin_max := by rw [Finset.sum_mul]
      _ ≤ ((m : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_stk_all * vSc0)) * P_thin_max :=
          mul_le_mul_of_nonneg_right (le_trans hSumNu (mul_le_mul_of_nonneg_left hFplCard (Nat.cast_nonneg m))) hPthinNN
      _ = E_cap := by dsimp [E_cap]; ring
  have hObsSub : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), s.1 ∈ st.openSet →
      obsThinnedSites st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) ⊆ Finset.univ.filter fun u => s.2.2 u = true := fun s hwO u hu => by
    rcases Finset.mem_filter.mp hu with ⟨huSdiff, hNoGB, hNoLine⟩
    rcases Finset.mem_sdiff.mp huSdiff with ⟨huOp, huNotOp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hF; have hTF : s.2.2 u = false := Bool.eq_false_iff.mpr hF
    apply huNotOp
    refine (stepFromCoins_site_open_iff spec (fun _ => rfl) (fun _ _ _ h => h.2.2.2.1) st hInv1 huOp hwO s.2.1 s.2.2).mpr ⟨?_, hTF, ?_⟩
    · intro hB23
      have hSub := (Finset.mem_inter.mp (band23KillerSet_subset_open_geomBlocked_gen spec (fun _ _ _ h => h.2.2.2.1) st u hB23)).2
      have hwSdiff : s.1 ∈ (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).placed \ st.placed :=
        Finset.mem_sdiff.mpr ⟨by unfold stepFromCoins; exact Finset.mem_insert_self _ _, Finset.disjoint_left.mp hDisj hwO⟩
      apply hNoGB s.1 hwSdiff
      rcases (Finset.mem_filter.mp hSub).2 with hEq | ⟨p₀, hpPl, hCol⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hEq.symm⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨p₀, hpPl, (collinear_symm_123 hCol).2.1⟩⟩
    · intro d hSig1 hHit
      have hSt1 : st.lineState (band1LineOfPtDir d u) = 1 := by unfold siteStateSig at hSig1; exact stk_of_decide_eq_true hSig1
      have hLt2 : (st.lineState (band1LineOfPtDir d u)).1 < 2 := by rw [hSt1]; decide
      have hEqL := hNoLine d; unfold stepFromCoins at hEqL; dsimp only at hEqL
      rcases hHit with hwL | hvT
      · rw [if_neg (fun h => h.2.1 hwL), if_pos hwL, hSt1] at hEqL; exact absurd hEqL (by unfold bumpLineState; decide)
      · by_cases hwL : s.1 ∈ spec.linePts (band1LineOfPtDir d u)
        · rw [if_neg (fun h => h.2.1 hwL), if_pos hwL, hSt1] at hEqL; exact absurd hEqL (by unfold bumpLineState; decide)
        · rw [if_pos ⟨hLt2, hwL, hvT⟩, if_neg hwL, hSt1] at hEqL; exact absurd hEqL (by unfold bumpLineState; decide)
  have hEq : μ.condExp ℱ j (fun ω' => if stkBadThinSingle (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r j hj ω' then (1 : ℝ) else 0) ω =
      μ.condExp ℱ j (fun ω' => if 2 * E_cap + M_w * (Real.log (n : ℝ)) ^ 2 < ∑ u ∈ obsThinnedSites st (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩), N_u u
        then (1 : ℝ) else 0) ω := by
    rw [← sub_eq_zero, ← stk_condExp_sub μ ℱ j]
    refine condExp_zero_of_fiber_zero μ ℱ j _ ω fun ω' hH _ => ?_
    have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st := agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
    unfold stkBadThinSingle; dsimp only; rw [hAtJ, sub_self]
  rw [hEq, fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hj
    (fun s => if 2 * E_cap + M_w * (Real.log (n : ℝ)) ^ 2 < ∑ u ∈ obsThinnedSites st s, N_u u then (1 : ℝ) else 0) ω hFib hNotAb hNonempty]
  have hMono : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
        (if 2 * E_cap + M_w * (Real.log (n : ℝ)) ^ 2 < ∑ u ∈ obsThinnedSites st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2), N_u u
          then (1 : ℝ) else 0)) ≤
      ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
        if 2 * (∑ u : Fin n × Fin n, N_u u * pThinOfState spec j st u) + M_w * (Real.log (n : ℝ)) ^ 2 ≤
          ∑ u : Fin n × Fin n, if s.2.2 u = true then N_u u else 0 then oneStepWeight spec j st s else 0 := by
    refine Finset.sum_le_sum fun s _ => ?_
    have hW0 := oneStepWeight_nonneg spec j st s
    by_cases hwO : s.1 ∈ st.openSet
    · split_ifs with h1 h2
      · linarith
      · exfalso; apply h2
        have hSub := Finset.sum_le_sum_of_subset_of_nonneg (hObsSub s hwO) fun u _ _ => (hNuLe u).1
        rw [Finset.sum_filter] at hSub; linarith [hExpLe]
      · rw [mul_zero]; exact hW0
      · rw [mul_zero]
    · have hWZ : oneStepWeight spec j st s = 0 := by
        unfold oneStepWeight oneStepPickProb
        have hP0 : (∑ c ∈ spec.A_cur j, if s.1 ∈ st.openSet ∩ spec.cellPts c then spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun c _ => if_neg fun h => hwO (Finset.mem_inter.mp h).1
        rw [hP0, zero_mul, zero_mul]
      simp [hWZ]
  have hMargT : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
        if 2 * (∑ u : Fin n × Fin n, N_u u * pThinOfState spec j st u) + M_w * (Real.log (n : ℝ)) ^ 2 ≤
          ∑ u : Fin n × Fin n, if s.2.2 u = true then N_u u else 0 then oneStepWeight spec j st s else 0) =
      ∑ t : (Fin n × Fin n) → Bool,
        if 2 * (∑ u : Fin n × Fin n, N_u u * pThinOfState spec j st u) + M_w * (Real.log (n : ℝ)) ^ 2 ≤
          ∑ u : Fin n × Fin n, if t u = true then N_u u else 0 then bernWeight (pThinOfState spec j st) t else 0 := by
    have hL : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
          if 2 * (∑ u : Fin n × Fin n, N_u u * pThinOfState spec j st u) + M_w * (Real.log (n : ℝ)) ^ 2 ≤
            ∑ u : Fin n × Fin n, if s.2.2 u = true then N_u u else 0 then oneStepWeight spec j st s else 0) =
        ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
          (if 2 * (∑ u : Fin n × Fin n, N_u u * pThinOfState spec j st u) + M_w * (Real.log (n : ℝ)) ^ 2 ≤
            ∑ u : Fin n × Fin n, if s.2.2 u = true then N_u u else 0 then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    rw [hL, stk_sum_oneStepWeight_thin spec j st hNonempty
      (fun t => if 2 * (∑ u : Fin n × Fin n, N_u u * pThinOfState spec j st u) +
        M_w * (Real.log (n : ℝ)) ^ 2 ≤ ∑ u : Fin n × Fin n, if t u then N_u u else 0 then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  exact le_trans hMono (hMargT.trans_le (weighted_bern_chernoff_le (pThinOfState spec j st) N_u hMwPos (sq_nonneg _)
    (pThinOfState_bounds spec j st) hNuLe))

/-- Conditional probability bound `P(stkBadThinStep r j | ℱ_j) ≤ 2 * exp(-(ln n)^2)` (union bound over `r` and `stkResPrefix r`)! -/
theorem condProb_stkBadThinStep_le {n M_dir RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMicroRB2Eps : (m_micro : ℝ) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0))
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    {C_stk1 C_stk_all P_thin_max : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCstkAll : 0 ≤ C_stk_all) (hPthinNN : 0 ≤ P_thin_max)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n)
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hDisj : Disjoint (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed)
    (hNonempty : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0)
    (hThinLe : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet,
      pThinOfState (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) j
        (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u ≤ P_thin_max)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStkAll : ∀ r' : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk,
      IsGoodStkIdx r' → ¬ stkResRetired r' j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) →
      stkResRawCount (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        r' (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) ≤
      C_stk_all * stkResVScale (by omega : 0 < n) M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r' j)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hGood : IsGoodStkIdx r) (hNotRet : ¬ stkResRetired r j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    μ.condExp ℱ j (fun ω' => if stkBadThinStep (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r j hj ω' then (1 : ℝ) else 0) ω ≤
      2 * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
  intro p hn N spec μ ℱ
  have hB1 := condProb_stkBadThinSingle_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMicroRB2Eps hj
    hCstk1 hCstkAll hPthinNN ω hProb hNotAb hDisj hNonempty hThinLe hHS hStk1 hStkAll hQSlLo hMomMicro hMomBdy r hGood hNotRet
  by_cases hLen : 1 ≤ r.len.1
  · let r_pre := stkResPrefix r hLen
    have hGood_pre : IsGoodStkIdx r_pre := stkResPrefix_isGood hLen hGood
    have hNR_pre : ¬ stkResRetired r_pre j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) := by
      rintro (h1 | ⟨i, hi, hBad⟩); · exact hNotRet (Or.inl h1)
      · refine hNotRet (Or.inr ⟨⟨i.1, by have := i.2; dsimp [r_pre, stkResPrefix] at *; omega⟩, ?_, hBad⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2⟩
        have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2; unfold Band3PathTemplateRes.isPlaced at hO ⊢; dsimp [r_pre, stkResPrefix] at hO; split_ifs at hO ⊢ <;> exact hO
    have hB2 := condProb_stkBadThinSingle_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMicroRB2Eps hj
      hCstk1 hCstkAll hPthinNN ω hProb hNotAb hDisj hNonempty hThinLe hHS hStk1 hStkAll hQSlLo hMomMicro hMomBdy r_pre hGood_pre hNR_pre
    have hLe : μ.condExp ℱ j (fun ω' => if stkBadThinStep (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r j hj ω' then (1 : ℝ) else 0) ω ≤
        μ.condExp ℱ j (fun ω' => (if stkBadThinSingle (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r j hj ω' then (1 : ℝ) else 0) +
          (if stkBadThinSingle (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r_pre j hj ω' then (1 : ℝ) else 0)) ω := by
      rw [← sub_nonpos, ← stk_condExp_sub μ ℱ j]
      unfold FinProbSpace.condExp; split_ifs with hZ
      · exact le_rfl
      · refine div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun ω' _ => ?_) (by unfold FinProbSpace.fiberProb; exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl])
        split_ifs with hH
        · refine mul_nonpos_of_nonneg_of_nonpos (μ.prob_nonneg ω') ?_
          unfold stkBadThinStep; by_cases hA : stkBadThinSingle (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r j hj ω'
          · by_cases hB : stkBadThinSingle (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r_pre j hj ω' <;> simp [hA, hB]
          · by_cases hB : stkBadThinSingle (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r_pre j hj ω'
            · simp [hA, hB, hLen, r_pre]
            · simp [hA, hB, r_pre]
        · exact le_rfl
    rw [μ.condExp_add ℱ j] at hLe; linarith
  · have hEq : (fun ω' => if stkBadThinStep (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r j hj ω' then (1 : ℝ) else 0) =
        fun ω' => if stkBadThinSingle (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r j hj ω' then (1 : ℝ) else 0 := by
      funext ω'; unfold stkBadThinStep; simp [hLen]
    rw [hEq]; linarith [Real.exp_pos (-((Real.log (n : ℝ)) ^ 2))]

end NoThreeInLine.Closure
