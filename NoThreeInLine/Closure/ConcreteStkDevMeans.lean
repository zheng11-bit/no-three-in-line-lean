import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteStkDevWindows

namespace NoThreeInLine.Closure

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

set_option maxHeartbeats 1600000 in
/-- **WEIGHTED `k₀ = 0` MEAN-MATCH LEMMA (`stkRes_weighted_k0_zero_mean_match`)**:
    For ANY nonnegative bounded weight `0 ≤ wt f ≤ W_max` on `G(r_tgt)`, bounds
    `|E_val - v_center|` in terms of `W_max * stkResVScaleFull r_tgt k`, `E_diag`, `E_bad`, and
    the deterministic join mismatch `|(∑ f ∈ G(r_tgt), wt f) * stkResFullPFac r_tgt k - v_center|`! -/
theorem stkRes_weighted_k0_zero_mean_match
    {n M_dir RB2 m_micro D₀ k : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hBase : Finset (Fin (2 * r.pathLen + 1) → Fin n × Fin n))
    (hBaseSub : hBase ⊆ stkGeoRealizationsRes (by omega) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r)
    (wt : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → ℝ)
    {W_max : ℝ} (hW0 : 0 ≤ W_max) (hWtB : ∀ f ∈ stkGeoRealizationsRes (by omega) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r, 0 ≤ wt f ∧ wt f ≤ W_max)
    {ε_m δ_b0 : ℝ} (hε0 : 0 ≤ ε_m) (hεSmall : (q.Mfac : ℝ) * ε_m ≤ 1 / 4)
    (hδ0 : 0 ≤ δ_b0) (hδSmall : ((2 * certScheduleBaseActual.Mstk + 1) * q.D + 2 * certScheduleBaseActual.Mstk + 1 : ℝ) * δ_b0 ≤ 1 / 4)
    (hB0Close : ∀ i ∈ r.template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0,
      r.template.sig i d = false →
      1 - δ_b0 ≤ band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region i)).band1Band d))
    (hQSlClose : ∀ i ∈ r.template.nonRootOpenSlots,
      1 - δ_b0 ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k (band3RegionResCell (r.template.region i)))
    (E_val E_diag E_bad v_center E_join : ℝ) (hEdiag0 : 0 ≤ E_diag) (hEbad0 : 0 ≤ E_bad) (hEjoin0 : 0 ≤ E_join)
    (hValSplit : ∃ (pF : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin (2 * r.pathLen + 1) → ℝ)
        (wF : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) →
          (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx certScheduleBaseActual.R0) → ℝ),
      let S1 := r.template.nonRootOpenSlots.sigma fun i =>
        Finset.univ.filter fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true
      E_val + E_diag = ∑ f ∈ hBase,
        wt f * ((∏ i ∈ r.template.nonRootPlacedSlots, pF f i) * (∏ e ∈ S1, wF f e)) ∧
      (∀ f ∈ hBase, ∀ i ∈ r.template.nonRootPlacedSlots,
        (1 - ε_m) * (concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) ≤ pF f i ∧
        pF f i ≤ (1 + ε_m) * (concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ))) ∧
      (∀ f ∈ hBase, ∀ e ∈ S1,
        (1 - ε_m) * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2 ≤ wF f e ∧
        wF f e ≤ (1 + ε_m) * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2))
    (hBadCard : W_max * (((stkGeoRealizationsRes (by omega) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r \ hBase).card : ℝ) *
      (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
      (∏ e ∈ r.template.nonRootOpenSlots.sigma (fun i =>
        Finset.univ.filter fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
        concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)) ≤ E_bad)
    (hJoinMatch : |(∑ f ∈ stkGeoRealizationsRes (by omega) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r, wt f) *
      stkResFullPFac (by omega) M_dir RB2 r k - v_center| ≤ E_join) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    |E_val - v_center| ≤
      (4 * (q.Mfac : ℝ) * ε_m +
        4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * δ_b0)) *
        (W_max * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k) + E_diag + E_bad + E_join := by
  intro hn p
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set Gset := stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r
  set S1 := r.template.nonRootOpenSlots.sigma fun i =>
    Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
  set S0 := r.template.nonRootOpenSlots.sigma fun i =>
    Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = false
  set idealProd : ℝ :=
    (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
    (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)
  set S0_prod : ℝ :=
    (∏ e ∈ S0, band1Beta0Step M_dir n k e.2.1 ((band3RegionResCell (r.template.region e.1)).band1Band e.2)) *
    (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))
  have hIdeal0 : 0 ≤ idealProd := mul_nonneg
    (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
    (Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _)
  have hFullEq : stkResFullPFac hn M_dir RB2 r k = idealProd * S0_prod := by
    unfold stkResFullPFac; dsimp only [idealProd, S0_prod]
    have hOpSplit : (∏ i ∈ r.template.nonRootOpenSlots,
          band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) =
        (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) *
        (∏ e ∈ S0, band1Beta0Step M_dir n k e.2.1 ((band3RegionResCell (r.template.region e.1)).band1Band e.2)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) := by
      rw [Finset.prod_mul_distrib]; congr 1
      dsimp only [S1, S0]; rw [Finset.prod_sigma, Finset.prod_sigma, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold band1SigProbStep band1SigProbStepGen concreteBeta1Cell
      have hPart : (Finset.univ : Finset (PaperBand1DirIdx p.R0)) =
          (Finset.univ.filter fun d => r.template.sig i d = true) ∪
          (Finset.univ.filter fun d => r.template.sig i d = false) := by
        ext d; simp
      have hDisj : Disjoint (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true)
          (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = false) :=
        Finset.disjoint_left.mpr fun d h1 h2 => Bool.false_ne_true ((Finset.mem_filter.mp h2).2.symm.trans (Finset.mem_filter.mp h1).2)
      conv_lhs => rw [hPart, Finset.prod_union hDisj]
      congr 1
      · exact Finset.prod_congr rfl fun d hd => if_pos (Finset.mem_filter.mp hd).2
      · exact Finset.prod_congr rfl fun d hd => if_neg (by rw [(Finset.mem_filter.mp hd).2]; decide)
    rw [hOpSplit]; ring
  have hCardPlS1 : r.template.nonRootPlacedSlots.card + S1.card ≤ q.Mfac := by
    have hPlLe : r.template.nonRootPlacedSlots.card ≤ p.Mstk := by
      rw [r.template.nonRootPlacedSlots_eq_placedSlots]
      exact le_trans r.template.placedSlots_card_le r.len.2
    have hOpLe : r.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r.len.2) 1)
    have hS1B : S1.card ≤ r.template.nonRootOpenSlots.card * q.D := by
      dsimp only [S1]; rw [Finset.card_sigma]
      calc _ ≤ ∑ _i ∈ r.template.nonRootOpenSlots, q.D := Finset.sum_le_sum fun _ _ => le_trans (Finset.card_le_univ _) hQD
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    unfold ScheduleBase.DEMParams.Mfac; have := Nat.mul_le_mul_right q.D hOpLe; nlinarith
  have hS0Card : S0.card + r.template.nonRootOpenSlots.card ≤ (2 * p.Mstk + 1) * q.D + (2 * p.Mstk + 1) := by
    have hOpLe : r.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r.len.2) 1)
    have hS0B : S0.card ≤ r.template.nonRootOpenSlots.card * q.D := by
      dsimp only [S0]; rw [Finset.card_sigma]
      calc _ ≤ ∑ _i ∈ r.template.nonRootOpenSlots, q.D := Finset.sum_le_sum fun _ _ => le_trans (Finset.card_le_univ _) hQD
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have := Nat.mul_le_mul_right q.D hOpLe; omega
  set M_s0 : ℕ := (2 * p.Mstk + 1) * q.D + (2 * p.Mstk + 1)
  have hS0Ge : 1 - 2 * (M_s0 : ℝ) * δ_b0 ≤ S0_prod ∧ S0_prod ≤ 1 := by
    have hδLe : δ_b0 ≤ 1 / 4 := by
      have hM1 : (1 : ℝ) ≤ (M_s0 : ℝ) := by dsimp [M_s0]; exact_mod_cast (by omega : 1 ≤ (2 * p.Mstk + 1) * q.D + (2 * p.Mstk + 1))
      have hS' : (M_s0 : ℝ) * δ_b0 ≤ 1 / 4 := by dsimp [M_s0]; push_cast; linarith
      nlinarith
    have hP1 : (1 - δ_b0) ^ S0.card ≤ ∏ e ∈ S0, band1Beta0Step M_dir n k e.2.1 ((band3RegionResCell (r.template.region e.1)).band1Band e.2) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by linarith) fun e he =>
        hB0Close e.1 (Finset.mem_sigma.mp he).1 e.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp he).2).2
    have hP2 : (1 - δ_b0) ^ r.template.nonRootOpenSlots.card ≤
        ∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := by
      rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => by linarith) hQSlClose
    have hLo : (1 - δ_b0) ^ M_s0 ≤ S0_prod := by
      calc (1 - δ_b0) ^ M_s0 ≤ (1 - δ_b0) ^ (S0.card + r.template.nonRootOpenSlots.card) :=
            pow_le_pow_of_le_one (by linarith) (by linarith) hS0Card
        _ = (1 - δ_b0) ^ S0.card * (1 - δ_b0) ^ r.template.nonRootOpenSlots.card := pow_add _ _ _
        _ ≤ S0_prod := mul_le_mul hP1 hP2 (pow_nonneg (by linarith) _) (Finset.prod_nonneg fun _ _ => by unfold band1Beta0Step band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)
    have hPert := one_pm_pow_pert (M := M_s0) hδ0 (by dsimp [M_s0]; push_cast; linarith)
    refine ⟨le_trans hPert.1 hLo, mul_le_one₀ ?_ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) ?_⟩
    · exact Finset.prod_le_one₀ (fun _ _ => by unfold band1Beta0Step band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)
        (fun _ _ => by unfold band1Beta0Step band1Beta0StepGen beta0Of; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _)))
    · exact Finset.prod_le_one₀ (fun _ _ => (Real.exp_pos _).le) fun _ _ => by
        rw [← concreteQSlCell_zero_eq_one hn M_dir RB2]; exact concreteQSlCell_anti hn (Nat.zero_le k) _
  -- Upper bound `(∑ f ∈ Gset, wt f) * idealProd ≤ 2 * W_max * stkResVScaleFull r k`!
  have hQOpGeHalf : (1 / 2 : ℝ) ≤ ∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := by
    have hB0Le1 : (∏ e ∈ S0, band1Beta0Step M_dir n k e.2.1 ((band3RegionResCell (r.template.region e.1)).band1Band e.2)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => by unfold band1Beta0Step band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)
        (fun _ _ => by unfold band1Beta0Step band1Beta0StepGen beta0Of; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _)))
    have hQ0 : 0 ≤ ∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) :=
      Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    have hS0Half : (1 / 2 : ℝ) ≤ S0_prod := by
      have : (M_s0 : ℝ) * δ_b0 ≤ 1 / 4 := by dsimp [M_s0]; push_cast; linarith
      linarith [hS0Ge.1]
    have hLe : S0_prod ≤ ∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) :=
      mul_le_of_le_one_left hQ0 hB0Le1
    linarith
  have hTotLeScale : (∑ f ∈ Gset, wt f) * idealProd ≤ 2 * (W_max * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k) := by
    have hWtSum : (∑ f ∈ Gset, wt f) ≤ (Gset.card : ℝ) * W_max := by
      calc ∑ f ∈ Gset, wt f ≤ ∑ _f ∈ Gset, W_max := Finset.sum_le_sum fun f hf => (hWtB f hf).2
        _ = (Gset.card : ℝ) * W_max := by rw [Finset.sum_const, nsmul_eq_mul]
    have hCardIdeal : (Gset.card : ℝ) * idealProd ≤ 2 * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k := by
      have h1 : (Gset.card : ℝ) * idealProd * (1 / 2 : ℝ) ≤
          (Gset.card : ℝ) * idealProd * (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) :=
        mul_le_mul_of_nonneg_left hQOpGeHalf (mul_nonneg (Nat.cast_nonneg _) hIdeal0)
      have h2 : (Gset.card : ℝ) * idealProd * (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) ≤
          stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k := by
        unfold stkResVScaleFull stkResVScale; dsimp only [idealProd, S1, Gset]
        rw [Finset.prod_sigma, show (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
            (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) by
            rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => by ring]
        have hEnv0 : 0 ≤ stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r :=
          stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk r
        have hFac0 : 0 ≤ (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
            (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
            (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
              concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) :=
          mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
            (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg _ _))
            (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _)
        have hM := mul_le_mul_of_nonneg_right (show ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) ≤
            ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) + stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r by linarith) hFac0
        linarith only [hM]
      linarith
    calc (∑ f ∈ Gset, wt f) * idealProd ≤ ((Gset.card : ℝ) * W_max) * idealProd := mul_le_mul_of_nonneg_right hWtSum hIdeal0
      _ = W_max * ((Gset.card : ℝ) * idealProd) := by ring
      _ ≤ W_max * (2 * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k) := mul_le_mul_of_nonneg_left hCardIdeal hW0
      _ = 2 * (W_max * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k) := by ring
  -- Perturbation on `hBase`:
  rcases hValSplit with ⟨pF, wF, hEqSum, hpFB, hwFB⟩
  have hPertE := one_pm_pow_pert (M := q.Mfac) hε0 (hεSmall.trans (by norm_num))
  have hεLe : ε_m ≤ 1 / 4 := by
    have h1 : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)
    nlinarith
  have hPerF : ∀ f ∈ hBase,
      (1 - 2 * (q.Mfac : ℝ) * ε_m) * idealProd ≤ (∏ i ∈ r.template.nonRootPlacedSlots, pF f i) * (∏ e ∈ S1, wF f e) ∧
      (∏ i ∈ r.template.nonRootPlacedSlots, pF f i) * (∏ e ∈ S1, wF f e) ≤ (1 + 2 * (q.Mfac : ℝ) * ε_m) * idealProd := fun f hf => by
    have hP1 : (1 - ε_m) ^ r.template.nonRootPlacedSlots.card *
          (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) ≤
        ∏ i ∈ r.template.nonRootPlacedSlots, pF f i := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (by linarith) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) fun i hi => (hpFB f hf i hi).1
    have hP2 : (∏ i ∈ r.template.nonRootPlacedSlots, pF f i) ≤
        (1 + ε_m) ^ r.template.nonRootPlacedSlots.card *
          (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun i hi => le_trans (mul_nonneg (by linarith) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) (hpFB f hf i hi).1)
        fun i hi => (hpFB f hf i hi).2
    have hW1 : (1 - ε_m) ^ S1.card * (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) ≤
        ∏ e ∈ S1, wF f e := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (by linarith) (concreteBeta1Cell_nonneg M_dir n k _ _)) fun e he => (hwFB f hf e he).1
    have hW2 : (∏ e ∈ S1, wF f e) ≤
        (1 + ε_m) ^ S1.card * (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun e he => le_trans (mul_nonneg (by linarith) (concreteBeta1Cell_nonneg M_dir n k _ _)) (hwFB f hf e he).1)
        fun e he => (hwFB f hf e he).2
    constructor
    · have hM := mul_le_mul hP1 hW1 (mul_nonneg (pow_nonneg (by linarith) _) (Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _))
        (le_trans (mul_nonneg (pow_nonneg (by linarith) _) (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) hP1)
      have hPow : (1 - ε_m) ^ q.Mfac ≤ (1 - ε_m) ^ r.template.nonRootPlacedSlots.card * (1 - ε_m) ^ S1.card := by
        rw [← pow_add]; exact pow_le_pow_of_le_one (by linarith) (by linarith) hCardPlS1
      have hM' := mul_le_mul_of_nonneg_right (le_trans hPertE.1 hPow) hIdeal0
      dsimp only [idealProd] at hM' ⊢; linarith only [hM, hM']
    · have hM := mul_le_mul hP2 hW2 (Finset.prod_nonneg fun e he => le_trans (mul_nonneg (by linarith) (concreteBeta1Cell_nonneg M_dir n k _ _)) (hwFB f hf e he).1)
        (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le))
      have hPow : (1 + ε_m) ^ r.template.nonRootPlacedSlots.card * (1 + ε_m) ^ S1.card ≤ (1 + ε_m) ^ q.Mfac := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) hCardPlS1
      have hM' := mul_le_mul_of_nonneg_right (le_trans hPow hPertE.2) hIdeal0
      dsimp only [idealProd] at hM' ⊢; linarith only [hM, hM']
  have hDiffBase : |(E_val + E_diag) - (∑ f ∈ hBase, wt f) * idealProd| ≤
      2 * (q.Mfac : ℝ) * ε_m * ((∑ f ∈ hBase, wt f) * idealProd) := by
    rw [hEqSum, abs_le]
    constructor
    · have hL : (∑ f ∈ hBase, wt f * ((1 - 2 * (q.Mfac : ℝ) * ε_m) * idealProd)) ≤
          ∑ f ∈ hBase, wt f * ((∏ i ∈ r.template.nonRootPlacedSlots, pF f i) * (∏ e ∈ S1, wF f e)) :=
        Finset.sum_le_sum fun f hf => mul_le_mul_of_nonneg_left (hPerF f hf).1 (hWtB f (hBaseSub hf)).1
      have hEqL : (∑ f ∈ hBase, wt f * ((1 - 2 * (q.Mfac : ℝ) * ε_m) * idealProd)) =
          (1 - 2 * (q.Mfac : ℝ) * ε_m) * ((∑ f ∈ hBase, wt f) * idealProd) := by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    · have hU : (∑ f ∈ hBase, wt f * ((∏ i ∈ r.template.nonRootPlacedSlots, pF f i) * (∏ e ∈ S1, wF f e))) ≤
          ∑ f ∈ hBase, wt f * ((1 + 2 * (q.Mfac : ℝ) * ε_m) * idealProd) :=
        Finset.sum_le_sum fun f hf => mul_le_mul_of_nonneg_left (hPerF f hf).2 (hWtB f (hBaseSub hf)).1
      have hEqU : (∑ f ∈ hBase, wt f * ((1 + 2 * (q.Mfac : ℝ) * ε_m) * idealProd)) =
          (1 + 2 * (q.Mfac : ℝ) * ε_m) * ((∑ f ∈ hBase, wt f) * idealProd) := by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
  have hSubBase : (∑ f ∈ hBase, wt f) * idealProd ≤ (∑ f ∈ Gset, wt f) * idealProd :=
    mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hBaseSub fun f hf _ => (hWtB f hf).1) hIdeal0
  have hBadDiff : |(∑ f ∈ Gset, wt f) * idealProd - (∑ f ∈ hBase, wt f) * idealProd| ≤ E_bad := by
    have hEqS : (∑ f ∈ Gset, wt f) - (∑ f ∈ hBase, wt f) = ∑ f ∈ Gset \ hBase, wt f := by
      have hU := Finset.sum_union (Finset.disjoint_sdiff (s := hBase) (t := Gset)) (f := wt)
      rw [Finset.union_sdiff_of_subset hBaseSub] at hU; exact sub_eq_iff_eq_add.mpr (hU.trans (add_comm _ _))
    have h0 : 0 ≤ (∑ f ∈ Gset, wt f) * idealProd - (∑ f ∈ hBase, wt f) * idealProd := by linarith
    rw [abs_of_nonneg h0, ← sub_mul, hEqS]
    calc (∑ f ∈ Gset \ hBase, wt f) * idealProd
        ≤ ((Gset \ hBase).card : ℝ) * W_max * idealProd :=
          mul_le_mul_of_nonneg_right (calc
            ∑ f ∈ Gset \ hBase, wt f ≤ ∑ _f ∈ Gset \ hBase, W_max :=
                Finset.sum_le_sum fun f hf => (hWtB f (Finset.mem_sdiff.mp hf).1).2
            _ = ((Gset \ hBase).card : ℝ) * W_max := by rw [Finset.sum_const, nsmul_eq_mul]) hIdeal0
      _ = W_max * (((Gset \ hBase).card : ℝ) * (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
          (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)) := by dsimp only [idealProd]; ring
      _ ≤ E_bad := hBadCard
  have hS0Diff : |(∑ f ∈ Gset, wt f) * idealProd - (∑ f ∈ Gset, wt f) * stkResFullPFac hn M_dir RB2 r k| ≤
      4 * ((M_s0 : ℝ) * δ_b0) * (W_max * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k) := by
    rw [hFullEq, show (∑ f ∈ Gset, wt f) * idealProd - (∑ f ∈ Gset, wt f) * (idealProd * S0_prod) =
      (1 - S0_prod) * ((∑ f ∈ Gset, wt f) * idealProd) by ring,
      abs_of_nonneg (mul_nonneg (by linarith [hS0Ge.2]) (mul_nonneg (Finset.sum_nonneg fun f hf => (hWtB f hf).1) hIdeal0))]
    have hM := mul_le_mul (show 1 - S0_prod ≤ 2 * (M_s0 : ℝ) * δ_b0 by linarith [hS0Ge.1]) hTotLeScale
      (mul_nonneg (Finset.sum_nonneg fun f hf => (hWtB f hf).1) hIdeal0) (by positivity)
    linarith only [hM]
  have h1 := le_trans hDiffBase (mul_le_mul_of_nonneg_left (le_trans hSubBase hTotLeScale) (by positivity))
  have hSplit : E_val - v_center =
      ((E_val + E_diag) - (∑ f ∈ hBase, wt f) * idealProd) - E_diag -
      ((∑ f ∈ Gset, wt f) * idealProd - (∑ f ∈ hBase, wt f) * idealProd) +
      ((∑ f ∈ Gset, wt f) * idealProd - (∑ f ∈ Gset, wt f) * stkResFullPFac hn M_dir RB2 r k) +
      ((∑ f ∈ Gset, wt f) * stkResFullPFac hn M_dir RB2 r k - v_center) := by ring
  have hTri5 : ∀ a b c d e : ℝ, |a - b - c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := fun a b c d e => by
    have hA := abs_add_le (a - b - c + d) e
    have hB := abs_add_le (a - b - c) d
    have hC := abs_sub (a - b) c
    have hD := abs_sub a b
    linarith
  have hBnd := hTri5 ((E_val + E_diag) - (∑ f ∈ hBase, wt f) * idealProd) E_diag
    ((∑ f ∈ Gset, wt f) * idealProd - (∑ f ∈ hBase, wt f) * idealProd)
    ((∑ f ∈ Gset, wt f) * idealProd - (∑ f ∈ Gset, wt f) * stkResFullPFac hn M_dir RB2 r k)
    ((∑ f ∈ Gset, wt f) * stkResFullPFac hn M_dir RB2 r k - v_center)
  rw [← hSplit, abs_of_nonneg hEdiag0] at hBnd
  dsimp only [M_s0] at hS0Diff; push_cast at hS0Diff
  linarith [hBnd, h1, hBadDiff, hS0Diff, hJoinMatch]

/-- **WEIGHTED `k₀ > 0` MEAN-MATCH LEMMA (`stkRes_weighted_k0_pos_mean_match`)**:
    When `v_center = (∑ f ∈ Base_k0, wt f) * ∏_{j ∈ P_new} stkResIdealFac r k₀ k j`, bounds
    `|E_val - v_center|` purely by `20 * q.Mfac * ε_win * (W_max * |Base_k0| * ∏ idealFac) + E_bad`
    with ZERO `hTrack0` needed (works identically for `P_new = ∅` and `P_new ≠ ∅`)! -/
theorem stkRes_weighted_k0_pos_mean_match
    {n M_dir RB2 m_micro D₀ k₀ k : ℕ} (hn : 0 < n)
    (q : certScheduleBaseActual.DEMParams)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (P_new : Finset (Fin r.pathLen))
    (Base_k0 hBase : Finset (Fin (2 * r.pathLen + 1) → Fin n × Fin n))
    (hBaseSub : hBase ⊆ Base_k0)
    (wt : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → ℝ)
    {W_max : ℝ} (hW0 : 0 ≤ W_max) (hWtB : ∀ f ∈ Base_k0, 0 ≤ wt f ∧ wt f ≤ W_max)
    {ε_win : ℝ} (hε0 : 0 ≤ ε_win) (hεSmall : (q.Mfac : ℝ) * (10 * ε_win) ≤ 1 / 4)
    (E_val E_bad v_center : ℝ) (hEbad0 : 0 ≤ E_bad)
    (hCenterEq : v_center = (∑ f ∈ Base_k0, wt f) * (∏ j ∈ P_new, stkResIdealFac hn M_dir RB2 r k₀ k j))
    (hValSplit : ∃ pF : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin r.pathLen → ℝ,
      E_val = ∑ f ∈ hBase, wt f * (∏ j ∈ P_new, pF f j) ∧
      (∀ f ∈ hBase, ∀ j ∈ P_new,
        (1 - 10 * ε_win) * stkResIdealFac hn M_dir RB2 r k₀ k j ≤ pF f j ∧
        pF f j ≤ (1 + 10 * ε_win) * stkResIdealFac hn M_dir RB2 r k₀ k j))
    (hBadBd : W_max * (((Base_k0 \ hBase).card : ℝ) * (∏ j ∈ P_new, stkResIdealFac hn M_dir RB2 r k₀ k j)) ≤ E_bad) :
    |E_val - v_center| ≤
      20 * (q.Mfac : ℝ) * ε_win *
        (W_max * ((Base_k0.card : ℝ) * (∏ j ∈ P_new, stkResIdealFac hn M_dir RB2 r k₀ k j))) + E_bad := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hIdealNN : ∀ j ∈ P_new, 0 ≤ stkResIdealFac hn M_dir RB2 r k₀ k j := fun j _ => by
    unfold stkResIdealFac
    exact div_nonneg (div_nonneg (concreteRhoCell_nonneg k _) hnPos.le)
      (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) (Real.exp_pos _).le)
  set prodI : ℝ := ∏ j ∈ P_new, stkResIdealFac hn M_dir RB2 r k₀ k j
  have hProdI0 : 0 ≤ prodI := Finset.prod_nonneg hIdealNN
  have hPNewLe : P_new.card ≤ q.Mfac := by
    have h1 : P_new.card ≤ r.pathLen := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin])
    have h2 : r.pathLen ≤ certScheduleBaseActual.Mstk := by unfold StkResIdx.pathLen; have := r.len.2; omega
    unfold ScheduleBase.DEMParams.Mfac
    exact le_trans (le_trans (le_trans h1 h2) (Nat.le_add_right _ 2)) (Nat.le_mul_of_pos_left _ (by omega))
  have hPert := one_pm_pow_pert (M := q.Mfac) (by linarith : 0 ≤ 10 * ε_win) (hεSmall.trans (by norm_num))
  have hεLe : 10 * ε_win ≤ 1 / 4 := by
    have h1 : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)
    nlinarith
  rcases hValSplit with ⟨pF, hEqSum, hpFB⟩
  have hPerF : ∀ f ∈ hBase,
      (1 - 20 * (q.Mfac : ℝ) * ε_win) * prodI ≤ ∏ j ∈ P_new, pF f j ∧
      (∏ j ∈ P_new, pF f j) ≤ (1 + 20 * (q.Mfac : ℝ) * ε_win) * prodI := fun f hf => by
    have h1 : (1 - 10 * ε_win) ^ P_new.card * prodI ≤ ∏ j ∈ P_new, pF f j := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun j hj => mul_nonneg (by linarith) (hIdealNN j hj)) fun j hj => (hpFB f hf j hj).1
    have h2 : (∏ j ∈ P_new, pF f j) ≤ (1 + 10 * ε_win) ^ P_new.card * prodI := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun j hj => le_trans (mul_nonneg (by linarith) (hIdealNN j hj)) (hpFB f hf j hj).1)
        fun j hj => (hpFB f hf j hj).2
    have hLo : 1 - 20 * (q.Mfac : ℝ) * ε_win ≤ (1 - 10 * ε_win) ^ P_new.card := by
      have hPow := pow_le_pow_of_le_one (by linarith : 0 ≤ 1 - 10 * ε_win) (by linarith : 1 - 10 * ε_win ≤ 1) hPNewLe
      linarith [hPert.1]
    have hHi : (1 + 10 * ε_win) ^ P_new.card ≤ 1 + 20 * (q.Mfac : ℝ) * ε_win := by
      have hPow := pow_le_pow_right₀ (by linarith : 1 ≤ 1 + 10 * ε_win) hPNewLe
      linarith [hPert.2]
    exact ⟨le_trans (mul_le_mul_of_nonneg_right hLo hProdI0) h1, le_trans h2 (mul_le_mul_of_nonneg_right hHi hProdI0)⟩
  have hDiffBase : |E_val - (∑ f ∈ hBase, wt f) * prodI| ≤ 20 * (q.Mfac : ℝ) * ε_win * ((∑ f ∈ hBase, wt f) * prodI) := by
    rw [hEqSum, abs_le]
    constructor
    · have hL : (∑ f ∈ hBase, wt f * ((1 - 20 * (q.Mfac : ℝ) * ε_win) * prodI)) ≤ ∑ f ∈ hBase, wt f * (∏ j ∈ P_new, pF f j) :=
        Finset.sum_le_sum fun f hf => mul_le_mul_of_nonneg_left (hPerF f hf).1 (hWtB f (hBaseSub hf)).1
      have hEqL : (∑ f ∈ hBase, wt f * ((1 - 20 * (q.Mfac : ℝ) * ε_win) * prodI)) =
          (1 - 20 * (q.Mfac : ℝ) * ε_win) * ((∑ f ∈ hBase, wt f) * prodI) := by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    · have hU : (∑ f ∈ hBase, wt f * (∏ j ∈ P_new, pF f j)) ≤ ∑ f ∈ hBase, wt f * ((1 + 20 * (q.Mfac : ℝ) * ε_win) * prodI) :=
        Finset.sum_le_sum fun f hf => mul_le_mul_of_nonneg_left (hPerF f hf).2 (hWtB f (hBaseSub hf)).1
      have hEqU : (∑ f ∈ hBase, wt f * ((1 + 20 * (q.Mfac : ℝ) * ε_win) * prodI)) =
          (1 + 20 * (q.Mfac : ℝ) * ε_win) * ((∑ f ∈ hBase, wt f) * prodI) := by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
  have hSumLe : (∑ f ∈ hBase, wt f) * prodI ≤ W_max * ((Base_k0.card : ℝ) * prodI) := by
    have h1 : (∑ f ∈ hBase, wt f) ≤ ∑ f ∈ Base_k0, wt f :=
      Finset.sum_le_sum_of_subset_of_nonneg hBaseSub fun f hf _ => (hWtB f hf).1
    have h2 : (∑ f ∈ Base_k0, wt f) ≤ (Base_k0.card : ℝ) * W_max := by
      calc ∑ f ∈ Base_k0, wt f ≤ ∑ _f ∈ Base_k0, W_max := Finset.sum_le_sum fun f hf => (hWtB f hf).2
        _ = (Base_k0.card : ℝ) * W_max := by rw [Finset.sum_const, nsmul_eq_mul]
    calc (∑ f ∈ hBase, wt f) * prodI ≤ ((Base_k0.card : ℝ) * W_max) * prodI := mul_le_mul_of_nonneg_right (le_trans h1 h2) hProdI0
      _ = W_max * ((Base_k0.card : ℝ) * prodI) := by ring
  have hBadDiff : |v_center - (∑ f ∈ hBase, wt f) * prodI| ≤ E_bad := by
    rw [hCenterEq]
    have hEqS : (∑ f ∈ Base_k0, wt f) - (∑ f ∈ hBase, wt f) = ∑ f ∈ Base_k0 \ hBase, wt f := by
      have hU := Finset.sum_union (Finset.disjoint_sdiff (s := hBase) (t := Base_k0)) (f := wt)
      rw [Finset.union_sdiff_of_subset hBaseSub] at hU; exact sub_eq_iff_eq_add.mpr (hU.trans (add_comm _ _))
    have hNN : 0 ≤ (∑ f ∈ Base_k0, wt f) * prodI - (∑ f ∈ hBase, wt f) * prodI :=
      sub_nonneg.mpr (mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hBaseSub fun f hf _ => (hWtB f hf).1) hProdI0)
    rw [abs_of_nonneg hNN, ← sub_mul, hEqS]
    calc (∑ f ∈ Base_k0 \ hBase, wt f) * prodI
        ≤ ((Base_k0 \ hBase).card : ℝ) * W_max * prodI :=
          mul_le_mul_of_nonneg_right (calc
            ∑ f ∈ Base_k0 \ hBase, wt f ≤ ∑ _f ∈ Base_k0 \ hBase, W_max :=
                Finset.sum_le_sum fun f hf => (hWtB f (Finset.mem_sdiff.mp hf).1).2
            _ = ((Base_k0 \ hBase).card : ℝ) * W_max := by rw [Finset.sum_const, nsmul_eq_mul]) hProdI0
      _ = W_max * (((Base_k0 \ hBase).card : ℝ) * prodI) := by ring
      _ ≤ E_bad := hBadBd
  have hSplit : E_val - v_center = (E_val - (∑ f ∈ hBase, wt f) * prodI) - (v_center - (∑ f ∈ hBase, wt f) * prodI) := by ring
  rw [hSplit]
  have hTri := abs_sub (E_val - (∑ f ∈ hBase, wt f) * prodI) (v_center - (∑ f ∈ hBase, wt f) * prodI)
  have h1 := le_trans hDiffBase (mul_le_mul_of_nonneg_left hSumLe (by positivity))
  linarith

end NoThreeInLine.Closure
