import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Analytic.PathArithSmoothMain
import NoThreeInLine.Closure.ConcreteConFinalDischarge
import NoThreeInLine.Closure.ConcreteStkSeqDischarge
import NoThreeInLine.Closure.ConcreteStkCharEnergyDischarge

/-!
# Post-Activation Drift, Lemma 6.5/6.6 Reductions, Jump Caps & Quadratic Variation for `E_stk` (`ConcreteStkDrift`)

Provides the complete post-activation martingale machinery for the rooted simple-path stacking
ensemble `E_stk` (`StkResIdx` across all depths `1 ≤ m ≤ p.Mstk`) directly on
`concretePaperSpecFull`, with **ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, strictly
standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Refined Polygon → `StripPoly` & Lemma 3.8(ii) `P₁₈` Bridge (`paperRefinedStripPoly`,
   `exists_D0_paperRefined_P18`)**:
   - Realizes every Section 4.1 polygon `paperRefinedPoly R0 M_dir c` verbatim as a `StripPoly`,
     instantiates `Analytic.exists_D0_path_arith_smooth_P18` on the finite family
     `(paperRefinedCellFinset p.R0 M_dir).image (paperRefinedStripPoly p.R0 M_dir hM)`, and
     produces the concrete `n`-independent arithmetic modulus `D₀ ≥ 1`!
2. **Exact Macro-Tail Prefix Tracking `stkResTV` & Deviation `stkResDev = V - T V` (Eq. (56))**:
   - For depth `m = 1`, `stkResTV r k st = stkResVRef r k` identically;
   - For depth `m ≥ 2` (`IsMacroTailStkIdx r`), `stkResTV r k st = ∑ f_pre ∈ stkResValidSet r_pre st,
     stkResVRef (stkResTail1 r (f_pre last)) k`, matching manuscript Eq. (56) so internal open
     vertices obey Lemma 6.5 (`O(c_Y c_U e(t)^2)`) and simple leaves telescope verbatim into
     `∑ D V(r_child)`!
3. **Exact `β₀`-Carrying Post-Activation Barrier, `stkCgeoMin` & One-Step Markov Drift**:
   - Defines `stkBeta0Prod`, `stkResVScaleExact`, `stkResPostGV`, `stkResWCrit`,
     `stkResBarrierExact`, `stkResPostZProc` reusing `conK1Post, conCstatePost, conK2Post,
     conBeta0Inv, conPostAmpRatio, conCg` from `ConcreteConDrift`;
   - Fixes explicit `Cgeo`-lower bound `stkCgeoMin` (depending strictly on `q.D`!) so `q.Bstk`
     crushes all child-stacking factors (`C_child / q.Bstk ≤ 0.05 * p.c0`) acyclically;
   - Proves `condExp_stkResPostZProc_le_zero` combining creation/promotion cancellation,
     Lemma 6.5 internal self-correction, child stacking (`m < p.Mstk`), and Lemma 6.6 outer-leaf
     `P₁₈` + Tier-0 `E_con` + `fourier_inversion_residue2D` + `E_glo` reduction (`m = p.Mstk`).
4. **Activation-Window `SeqGrid` Discharge for `stkResDev`, Jump Caps & Quadratic Variation**:
   - Proves `concretePaperSpecFull_seqGrid_frozenWindow_tail_active_prefRef` ($\mathcal{F}_{k_0}$-measurable
     center $M_0$), discharging `|stkResDev r k st| ≤ (1/2) * stkResGVVScaleFull` across `(k₀, k_act]`
     for ALL macro-tail `StkResIdx`;
   - Proves `stkResPostZProc_jump_cap_on_good` and `stkResPostZProc_quadVar_step_le` reusing
     `conBadBand1Lines` and `weighted_bern_chernoff_le` from `ConcreteConDrift`.
-/

namespace NoThreeInLine.Closure

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

private lemma stk_pow_sum {ι : Type*} [DecidableEq ι] (a : ℝ) (s : Finset ι) (f : ι → ℕ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, pow_add, ih]

private lemma stateLabeledOpenSet_disjoint {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (A : Finset (Fin n × Fin n))
    {σ₁ σ₂ : Band1StateSig R0} (hNe : σ₁ ≠ σ₂) :
    Disjoint (stateLabeledOpenSet st A σ₁) (stateLabeledOpenSet st A σ₂) := by
  rw [Finset.disjoint_left]; intro v h1 h2
  exact hNe ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma biUnion_stateLabeledOpenSet {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (A : Finset (Fin n × Fin n)) :
    Finset.univ.biUnion (fun σ : Band1StateSig R0 => stateLabeledOpenSet st A σ) = st.openSet ∩ A := by
  ext v; simp only [stateLabeledOpenSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ⟨siteStateSig st v, hv, rfl⟩⟩

lemma stk_mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hM := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hM
  nlinarith [Real.exp_pos (-u)]

lemma stk_condExp_sub {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω)
    (k : ℕ) (X Y : Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ k (fun x => X x - Y x) ω = μ.condExp ℱ k X ω - μ.condExp ℱ k Y ω := by
  have h1 : (fun x => X x - Y x) = (fun x => X x + (-1 : ℝ) * Y x) := by funext x; ring
  rw [h1, μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k]; ring

lemma stk_of_decide_eq_true {P : Prop} {inst : Decidable P} (h : @decide P inst = true) : P :=
  of_decide_eq_true h

lemma stk_sum_oneStepWeight_virt {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNE : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (g : (L_idx → Bool) → ℝ) :
    (∑ s : OneStepOutcome n L_idx, oneStepWeight spec k st s * g s.2.1) =
      ∑ v : L_idx → Bool, bernWeight (pVirtOfState spec k st) v * g v := by
  unfold oneStepWeight
  change ∑ x : (Fin n × Fin n) × ((L_idx → Bool) × ((Fin n × Fin n) → Bool)),
      oneStepPickProb spec k st x.1 * bernWeight (pVirtOfState spec k st) x.2.1 *
        bernWeight (pThinOfState spec k st) x.2.2 * g x.2.1 = _
  rw [Fintype.sum_prod_type]
  have hIn : ∀ w : Fin n × Fin n,
      (∑ vt : (L_idx → Bool) × ((Fin n × Fin n) → Bool),
        oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) vt.1 *
          bernWeight (pThinOfState spec k st) vt.2 * g vt.1) =
      oneStepPickProb spec k st w * ∑ v : L_idx → Bool, bernWeight (pVirtOfState spec k st) v * g v := fun w => by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hF : ∀ t : (Fin n × Fin n) → Bool,
        oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v *
          bernWeight (pThinOfState spec k st) t * g v =
        (oneStepPickProb spec k st w * (bernWeight (pVirtOfState spec k st) v * g v)) *
          bernWeight (pThinOfState spec k st) t := fun t => by ring
    simp_rw [hF, ← Finset.mul_sum, bernWeight_sum_one, mul_one]
  simp_rw [hIn, ← Finset.sum_mul, oneStepPickProb_sum_one spec k st hNE, one_mul]

lemma stk_sum_oneStepWeight_thin {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNE : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (g : ((Fin n × Fin n) → Bool) → ℝ) :
    (∑ s : OneStepOutcome n L_idx, oneStepWeight spec k st s * g s.2.2) =
      ∑ t : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) t * g t := by
  unfold oneStepWeight
  change ∑ x : (Fin n × Fin n) × ((L_idx → Bool) × ((Fin n × Fin n) → Bool)),
      oneStepPickProb spec k st x.1 * bernWeight (pVirtOfState spec k st) x.2.1 *
        bernWeight (pThinOfState spec k st) x.2.2 * g x.2.2 = _
  rw [Fintype.sum_prod_type]
  have hIn : ∀ w : Fin n × Fin n,
      (∑ vt : (L_idx → Bool) × ((Fin n × Fin n) → Bool),
        oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) vt.1 *
          bernWeight (pThinOfState spec k st) vt.2 * g vt.2) =
      oneStepPickProb spec k st w * ∑ t : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) t * g t := fun w => by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hF : ∀ v : L_idx → Bool,
        oneStepPickProb spec k st w * bernWeight (pVirtOfState spec k st) v *
          bernWeight (pThinOfState spec k st) t * g t =
        (oneStepPickProb spec k st w * (bernWeight (pThinOfState spec k st) t * g t)) *
          bernWeight (pVirtOfState spec k st) v := fun v => by ring
    simp_rw [hF, ← Finset.mul_sum, bernWeight_sum_one, mul_one]
  simp_rw [hIn, ← Finset.sum_mul, oneStepPickProb_sum_one spec k st hNE, one_mul]

lemma stk_oneStepWeight_prob_le_realHit_add {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    {P : OneStepOutcome n L_idx → Prop} {A B : Finset (Fin n × Fin n)}
    (hSub : ∀ s : OneStepOutcome n L_idx, P s → s.1 ∈ A ∨ s.1 ∈ B) :
    (∑ s : OneStepOutcome n L_idx, if P s then oneStepWeight spec k st s else 0) ≤
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) A +
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) B := by
  rw [← oneStepWeight_realHit spec k st A, ← oneStepWeight_realHit spec k st B, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have hNN := oneStepWeight_nonneg spec k st s
  by_cases hp : P s
  · rcases hSub s hp with ha | hb <;> by_cases ha' : s.1 ∈ A <;> by_cases hb' : s.1 ∈ B <;> simp_all <;> linarith
  · by_cases ha' : s.1 ∈ A <;> by_cases hb' : s.1 ∈ B <;> simp_all <;> linarith

lemma stk_finset_prod_lip {ι : Type*} [DecidableEq ι] (s : Finset ι) (x y : ι → ℝ) {B δ : ℝ}
    (hB1 : 1 ≤ B) (hδ0 : 0 ≤ δ) (hx : ∀ i ∈ s, |x i| ≤ B) (hy : ∀ i ∈ s, |y i| ≤ B)
    (hxy : ∀ i ∈ s, |y i - x i| ≤ δ) :
    |(∏ i ∈ s, y i) - (∏ i ∈ s, x i)| ≤ (s.card : ℝ) * B ^ s.card * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hId : y a * ∏ i ∈ s, y i - x a * ∏ i ∈ s, x i =
        (y a - x a) * ∏ i ∈ s, y i + x a * ((∏ i ∈ s, y i) - (∏ i ∈ s, x i)) := by ring
    rw [hId]
    have hPy : |∏ i ∈ s, y i| ≤ B ^ s.card := by
      rw [Finset.abs_prod]
      calc _ ≤ ∏ _i ∈ s, B := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => hy i (Finset.mem_insert_of_mem hi)
        _ = B ^ s.card := Finset.prod_const B
    have hIH := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
      (fun i hi => hy i (Finset.mem_insert_of_mem hi)) (fun i hi => hxy i (Finset.mem_insert_of_mem hi))
    have hT1 : |(y a - x a) * ∏ i ∈ s, y i| ≤ δ * B ^ s.card := by
      rw [abs_mul]; exact mul_le_mul (hxy a (Finset.mem_insert_self _ _)) hPy (abs_nonneg _) hδ0
    have hT2 : |x a * ((∏ i ∈ s, y i) - (∏ i ∈ s, x i))| ≤ B * ((s.card : ℝ) * B ^ s.card * δ) := by
      rw [abs_mul]; exact mul_le_mul (hx a (Finset.mem_insert_self _ _)) hIH (abs_nonneg _) (by linarith)
    have hBpow : B ^ s.card ≤ B ^ (s.card + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ B) s.card]
    have hTri := abs_add_le ((y a - x a) * ∏ i ∈ s, y i) (x a * ((∏ i ∈ s, y i) - (∏ i ∈ s, x i)))
    have hEq2 : B * ((s.card : ℝ) * B ^ s.card * δ) = (s.card : ℝ) * B ^ (s.card + 1) * δ := by rw [pow_succ]; ring
    have hT1' : δ * B ^ s.card ≤ B ^ (s.card + 1) * δ := by nlinarith
    have hRHS : ((s.card : ℝ) + 1) * B ^ (s.card + 1) * δ = B ^ (s.card + 1) * δ + (s.card : ℝ) * B ^ (s.card + 1) * δ := by ring
    linarith

lemma stk_sum5_sq_le (a b c d e : ℝ) : (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (d - e)]

lemma stk_sum3_sq_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

lemma stk_sum2_sq_le_3 (a b : ℝ) : (a + b) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]


lemma real_one_le_mul_stk {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by nlinarith

lemma real_one_le_prod_stk {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa [Finset.prod_const_one] using
    Finset.prod_le_prod₀ (fun _ _ => zero_le_one) hf

lemma real_prod_le_prod_of_subset_of_one_le_stk {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} {f : ι → ℝ} (hst : s ⊆ t)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have hRest : 1 ≤ ∏ i ∈ t \ s, f i :=
    real_one_le_prod_stk fun i hi => hf1 i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  have hS : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hf0
  nlinarith

lemma paperRefinedCellPts_empty_of_not_cons {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    {c : PaperRefinedCell R0}
    (hNot : ¬ (∀ s : Fin 10000, c.phase1Slice = some s → c.coarseCell.2.1 < 150)) :
    paperRefinedCellPts hn R0 M_dir c = ∅ := by
  by_contra hNE
  have hNon : (paperRefinedCellPts hn R0 M_dir c).Nonempty := Finset.nonempty_iff_ne_empty.mpr hNE
  exact hNot fun s hSl => paperRefinedCell_coarseY_lt_150_of_phase1_nonempty hn R0 M_dir hSl hNon

lemma fixedMacroCellPts_empty_of_not_cons {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    {K : FixedMacroKey}
    (hNot : ¬ (∀ s : Fin 10000, K.2 = some s → K.1.2.1 < 150)) :
    fixedMacroCellPts hn K = ∅ := by
  by_contra hNE
  rcases Finset.nonempty_iff_ne_empty.mpr hNE with ⟨v, hv⟩
  have hEqK := (mem_fixedMacroCellPts_iff hn K v).mp hv
  let c := paperRefinedCellOfPt hn R0 M_dir v
  have hcEq : refinedMacroKey c = K := by
    have hR := paperRefinedCellOfReal_eq_ofPt hn R0 M_dir v
    dsimp only [c]; rw [← hR]; exact hEqK
  have hvC : (paperRefinedCellPts hn R0 M_dir c).Nonempty :=
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  refine hNot fun s hSl => ?_
  have hSlC : c.phase1Slice = some s := by
    have := congrArg Prod.snd hcEq; dsimp only [refinedMacroKey] at this; rw [this, hSl]
  have hY := paperRefinedCell_coarseY_lt_150_of_phase1_nonempty hn R0 M_dir hSlC hvC
  have hC1 : c.coarseCell = K.1 := congrArg Prod.fst hcEq
  rwa [hC1] at hY

/-! ### 1. Refined Polygon → `StripPoly` & Concrete Lemma 3.8(ii) `P₁₈` Bridge -/

/-- Converts a single Band-1 direction `(d, b)` into its exact `HalfOpenStrip`
    `{ p | b ≤ M_dir * ξ_d(p) < b + 1 }` for `0 < M_dir`. -/
noncomputable def band1DirStrip {R0 M_dir : ℕ} (hM : 0 < M_dir)
    (d : PaperBand1DirIdx R0) (b : ℤ) : HalfOpenStrip :=
  if h1 : d.1 = (1, 0) then
    ⟨0, (M_dir : ℝ), (b : ℝ), (b : ℝ) + 1, by
      have hMp : (0 : ℝ) < (M_dir : ℝ) := Nat.cast_pos.mpr hM
      simp [abs_of_pos hMp, hMp]⟩
  else if h2 : d.1 = (0, 1) then
    ⟨(M_dir : ℝ), 0, (b : ℝ), (b : ℝ) + 1, by
      have hMp : (0 : ℝ) < (M_dir : ℝ) := Nat.cast_pos.mpr hM
      simp [abs_of_pos hMp, hMp]⟩
  else
    ⟨(M_dir : ℝ) * (d.1.2 : ℝ), -((M_dir : ℝ) * (d.1.1 : ℝ)), (b : ℝ), (b : ℝ) + 1, by
      have hMp : (0 : ℝ) < (M_dir : ℝ) := Nat.cast_pos.mpr hM
      have hNe0 : d.1 ≠ (0, 0) := by
        intro h0
        rcases (Finset.mem_filter.mp d.2).2 with ⟨_, hA | hB⟩ | ⟨_, hR0, _⟩
        · exact h1 hA
        · exact h2 hB
        · rw [h0] at hR0; simp [rInfVec] at hR0
      have hPosAbs : (0 : ℝ) < |(d.1.2 : ℝ)| + |(d.1.1 : ℝ)| := by
        by_contra hLe; push Not at hLe
        have h10 : |(d.1.2 : ℝ)| = 0 := le_antisymm (by linarith [abs_nonneg (d.1.1 : ℝ)]) (abs_nonneg _)
        have h20 : |(d.1.1 : ℝ)| = 0 := le_antisymm (by linarith [abs_nonneg (d.1.2 : ℝ)]) (abs_nonneg _)
        have hd1 : d.1.1 = 0 := by exact_mod_cast abs_eq_zero.mp h20
        have hd2 : d.1.2 = 0 := by exact_mod_cast abs_eq_zero.mp h10
        exact hNe0 (Prod.ext hd1 hd2)
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos hMp, ← mul_add]
      exact mul_pos hMp hPosAbs⟩

lemma band1DirStrip_mem_iff {R0 M_dir : ℕ} (hM : 0 < M_dir)
    (d : PaperBand1DirIdx R0) (b : ℤ) (p : ℝ × ℝ) :
    (band1DirStrip hM d b).mem p ↔
      (b : ℝ) ≤ (M_dir : ℝ) * paperBand1InterceptReal d.1 p.1 p.2 ∧
      (M_dir : ℝ) * paperBand1InterceptReal d.1 p.1 p.2 < (b : ℝ) + 1 := by
  unfold band1DirStrip HalfOpenStrip.mem paperBand1InterceptReal
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1, h2]
  · simp only [h1, h2, ↓reduceIte]
    have hEq : (M_dir : ℝ) * (d.1.2 : ℝ) * p.1 + -((M_dir : ℝ) * (d.1.1 : ℝ)) * p.2 =
        (M_dir : ℝ) * ((d.1.2 : ℝ) * p.1 - (d.1.1 : ℝ) * p.2) := by ring
    rw [hEq]

/-- Exact `StripPoly` representation of every Section 4.1 refined polygon `paperRefinedPoly R0 M_dir c`! -/
noncomputable def paperRefinedStripPoly (R0 M_dir : ℕ) (hM : 0 < M_dir)
    (c : PaperRefinedCell R0) : StripPoly where
  strips :=
    [⟨400, 0, (c.coarseCell.1.1 : ℝ), (c.coarseCell.1.1 : ℝ) + 1, by norm_num⟩,
     ⟨0, 400, (c.coarseCell.2.1 : ℝ), (c.coarseCell.2.1 : ℝ) + 1, by norm_num⟩] ++
    (match c.phase1Slice with
     | some j =>
       [⟨0, 1, 0, 3 / 8, by norm_num⟩,
        ⟨0, 80000 / 3, (j.1 : ℝ), (j.1 : ℝ) + 1, by norm_num⟩]
     | none =>
       [⟨0, 1, 3 / 8, 1, by norm_num⟩]) ++
    ((Finset.univ : Finset (PaperBand1DirIdx R0)).toList.map fun d =>
      band1DirStrip hM d (c.band1Band d))

/-- **EXACT SET EQUALITY**: `(paperRefinedStripPoly R0 M_dir hM c).toSet = paperRefinedPoly R0 M_dir c`! -/
theorem paperRefinedStripPoly_toSet_eq (R0 M_dir : ℕ) (hM : 0 < M_dir)
    (c : PaperRefinedCell R0) :
    (paperRefinedStripPoly R0 M_dir hM c).toSet = paperRefinedPoly R0 M_dir c := by
  ext p
  change (paperRefinedStripPoly R0 M_dir hM c).mem p ↔ p ∈ paperRefinedPoly R0 M_dir c
  rw [StripPoly.mem_iff]
  unfold paperRefinedStripPoly paperRefinedPoly
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, true_and, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hx0, hx1, hy0, hy1, hAll⟩
    refine ⟨hx0, hx1, hy0, hy1, ?_⟩
    have hX : (c.coarseCell.1.1 : ℝ) ≤ 400 * p.1 ∧ 400 * p.1 < (c.coarseCell.1.1 : ℝ) + 1 := by
      have h := hAll _ (Or.inl (Or.inl (Or.inl rfl)))
      simpa [HalfOpenStrip.mem] using h
    have hY : (c.coarseCell.2.1 : ℝ) ≤ 400 * p.2 ∧ 400 * p.2 < (c.coarseCell.2.1 : ℝ) + 1 := by
      have h := hAll _ (Or.inl (Or.inl (Or.inr rfl)))
      simpa [HalfOpenStrip.mem] using h
    have hFlX : Nat.floor (400 * p.1) = c.coarseCell.1.1 := (Nat.floor_eq_iff (by linarith)).mpr hX
    have hFlY : Nat.floor (400 * p.2) = c.coarseCell.2.1 := (Nat.floor_eq_iff (by linarith)).mpr hY
    have hSliceEq : phase1HorizSliceReal p.2 = c.phase1Slice := by
      cases hS : c.phase1Slice with
      | some j =>
        rw [hS] at hAll; simp only [List.mem_cons, List.not_mem_nil, or_false] at hAll
        have hLt : p.2 < 3 / 8 := by
          have h := hAll _ (Or.inl (Or.inr (Or.inl rfl)))
          simpa [HalfOpenStrip.mem] using h.2
        have hJ : (j.1 : ℝ) ≤ 80000 * p.2 / 3 ∧ 80000 * p.2 / 3 < (j.1 : ℝ) + 1 := by
          have h := hAll _ (Or.inl (Or.inr (Or.inr rfl)))
          have h1 : (j.1 : ℝ) ≤ (80000 / 3 : ℝ) * p.2 ∧ (80000 / 3 : ℝ) * p.2 < (j.1 : ℝ) + 1 := by
            simpa [HalfOpenStrip.mem] using h
          exact ⟨by linarith, by linarith⟩
        unfold phase1HorizSliceReal
        rw [dif_pos ⟨hy0, hLt⟩]
        congr 1; apply Fin.ext; dsimp only
        exact (Nat.floor_eq_iff (by linarith)).mpr hJ
      | none =>
        rw [hS] at hAll; simp only [List.mem_cons, List.not_mem_nil, or_false] at hAll
        have hGe : 3 / 8 ≤ p.2 := by
          have h := hAll _ (Or.inl (Or.inr rfl))
          simpa [HalfOpenStrip.mem] using h.1
        unfold phase1HorizSliceReal
        rw [dif_neg (fun h => by linarith [h.2])]
    have hBandEq : ∀ d : PaperBand1DirIdx R0,
        Int.floor ((M_dir : ℝ) * paperBand1InterceptReal d.1 p.1 p.2) = c.band1Band d := fun d => by
      have h := hAll _ (Or.inr ⟨d, rfl⟩)
      rw [band1DirStrip_mem_iff] at h
      exact Int.floor_eq_iff.mpr h
    cases c with
    | mk cc ps bb =>
      unfold paperRefinedCellOfReal
      dsimp only at hFlX hFlY hSliceEq hBandEq ⊢
      simp only [hx0, hx1, hy0, hy1, and_self, ↓reduceDIte, PaperRefinedCell.mk.injEq]
      exact ⟨Prod.ext (Fin.ext hFlX) (Fin.ext hFlY), hSliceEq, funext hBandEq⟩
  · rintro ⟨hx0, hx1, hy0, hy1, hCell⟩
    refine ⟨hx0, hx1, hy0, hy1, fun s hs => ?_⟩
    have hCoarse := congrArg PaperRefinedCell.coarseCell hCell
    have hSlice := congrArg PaperRefinedCell.phase1Slice hCell
    have hBand := congrArg PaperRefinedCell.band1Band hCell
    unfold paperRefinedCellOfReal at hCoarse hSlice hBand
    simp only [hx0, hx1, hy0, hy1, and_self, ↓reduceDIte] at hCoarse hSlice hBand
    rcases hs with (hXY | hPh) | ⟨d, rfl⟩
    · rcases hXY with rfl | rfl
      · have hFl : Nat.floor (400 * p.1) = c.coarseCell.1.1 := congrArg (fun q : M400Cell => q.1.1) hCoarse
        have hI := (Nat.floor_eq_iff (by linarith)).mp hFl
        simpa [HalfOpenStrip.mem] using hI
      · have hFl : Nat.floor (400 * p.2) = c.coarseCell.2.1 := congrArg (fun q : M400Cell => q.2.1) hCoarse
        have hI := (Nat.floor_eq_iff (by linarith)).mp hFl
        simpa [HalfOpenStrip.mem] using hI
    · cases hS : c.phase1Slice with
      | some j =>
        rw [hS] at hPh hSlice; simp only [List.mem_cons, List.not_mem_nil, or_false] at hPh
        unfold phase1HorizSliceReal at hSlice
        have hLt : p.2 < 3 / 8 := by
          by_contra hGe; rw [dif_neg (fun h => hGe h.2)] at hSlice; cases hSlice
        rw [dif_pos ⟨hy0, hLt⟩] at hSlice
        have hJ : Nat.floor (80000 * p.2 / 3) = j.1 := congrArg Fin.val (Option.some.inj hSlice)
        have hI := (Nat.floor_eq_iff (by linarith)).mp hJ
        rcases hPh with rfl | rfl
        · simpa [HalfOpenStrip.mem] using ⟨hy0, hLt⟩
        · simpa [HalfOpenStrip.mem] using ⟨show (j.1 : ℝ) ≤ (80000 / 3 : ℝ) * p.2 by linarith,
            show (80000 / 3 : ℝ) * p.2 < (j.1 : ℝ) + 1 by linarith⟩
      | none =>
        rw [hS] at hPh hSlice; simp only [List.mem_cons, List.not_mem_nil, or_false] at hPh
        unfold phase1HorizSliceReal at hSlice
        have hGe : 3 / 8 ≤ p.2 := by
          by_contra hLt; push Not at hLt; rw [dif_pos ⟨hy0, hLt⟩] at hSlice; cases hSlice
        rcases hPh with rfl
        simpa [HalfOpenStrip.mem] using ⟨hGe, hy1⟩
    · rw [band1DirStrip_mem_iff]
      have hFl : Int.floor ((M_dir : ℝ) * paperBand1InterceptReal d.1 p.1 p.2) = c.band1Band d :=
        congrFun hBand d
      exact Int.floor_eq_iff.mp hFl

/-- **CONCRETE LEMMA 3.8(ii) FOR SECTION 4.1 REFINED POLYGONS (`exists_D0_paperRefined_P18`)**:
    Instantiates `Analytic.exists_D0_path_arith_smooth_P18` on the finite family of all
    `paperRefinedStripPoly p.R0 M_dir hM c` (`c ∈ paperRefinedCellFinset p.R0 M_dir`),
    yielding an explicit `n`-independent modulus `D₀ ≥ 1` and threshold `N_arith ≥ 3`! -/
theorem exists_D0_paperRefined_P18 {M_dir : ℕ} (hM : 0 < M_dir)
    {ε_arith : ℝ} (hε : 0 < ε_arith) :
    let p := certScheduleBaseActual
    ∃ (D₀ N_arith : ℕ), 1 ≤ D₀ ∧ 3 ≤ N_arith ∧ ∀ n ≥ N_arith,
      ∀ (c_v : Fin 17 → PaperRefinedCell p.R0) (c_m : Fin 18 → PaperRefinedCell p.R0),
        (∀ j, c_v j ∈ paperRefinedCellFinset p.R0 M_dir) →
        (∀ j, c_m j ∈ paperRefinedCellFinset p.R0 M_dir) →
      ∀ (x z z' : Fin n × Fin n), x ≠ z → x ≠ z' →
        (D₀ : ℤ) ∣ (z.1.1 : ℤ) - (z'.1.1 : ℤ) → (D₀ : ℤ) ∣ (z.2.1 : ℤ) - (z'.2.1 : ℤ) →
        |(((z.1.1 : ℤ) - (z'.1.1 : ℤ) : ℤ) : ℝ)| ≤ 4 * (n : ℝ) ^ (1 - p.eta1 / 3) →
        |(((z.2.1 : ℤ) - (z'.2.1 : ℤ) : ℤ) : ℝ)| ≤ 4 * (n : ℝ) ^ (1 - p.eta1 / 3) →
      |stripPolyPathCount p.R0 ((n : ℝ) ^ p.eta1)
          (fun j => paperRefinedStripPoly p.R0 M_dir hM (c_v j))
          (fun j => paperRefinedStripPoly p.R0 M_dir hM (c_m j)) x z -
        stripPolyPathCount p.R0 ((n : ℝ) ^ p.eta1)
          (fun j => paperRefinedStripPoly p.R0 M_dir hM (c_v j))
          (fun j => paperRefinedStripPoly p.R0 M_dir hM (c_m j)) x z'| ≤
        ε_arith * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 18 / ((n : ℝ) ^ 2) := by
  intro p
  let ℱ : Finset StripPoly := (paperRefinedCellFinset p.R0 M_dir).image (paperRefinedStripPoly p.R0 M_dir hM)
  obtain ⟨D₀, N₀, hD0, hN0, hMain⟩ :=
    exists_D0_path_arith_smooth_P18 ℱ p.R0 (η₁ := p.eta1) (ε_arith := ε_arith)
      (c_shift := 4) (γ_shift := p.eta1 / 3) p.eta1_pos p.eta1_lt_one_div_seven hε
      (by norm_num) (div_pos p.eta1_pos (by norm_num))
  refine ⟨D₀, N₀, hD0, hN0, fun n hnGe c_v c_m hcv hcm x z z' hxz hxz' hM1 hM2 hD1 hD2 => ?_⟩
  exact hMain n hnGe (fun j => paperRefinedStripPoly p.R0 M_dir hM (c_v j))
    (fun j => paperRefinedStripPoly p.R0 M_dir hM (c_m j))
    (fun j => Finset.mem_image_of_mem _ (hcv j))
    (fun j => Finset.mem_image_of_mem _ (hcm j))
    x z z' hxz hxz' hM1 hM2 hD1 hD2

/-! ### 2. Macro-Tail Stacking Templates, Prefix Decomposition `stkResTV` & Deviation `stkResDev` -/

/-- A stacking index `r : StkResIdx` has a pure macro tail iff every slot `i ≥ 3` (i.e. all triples
    strictly beyond the depth-1 root triple `U₁`) carries a macro refined cell `(Sum.inl c, none)`.
    Every depth-1 template (`r.len = 0`) and every Band-3 stacking descendant of a depth-1 template
    satisfies `IsMacroTailStkIdx`! -/
def IsMacroTailStkIdx {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) : Prop :=
  ∀ i : Fin (2 * r.pathLen + 1), 3 ≤ i.1 →
    (r.template.region i).1.isLeft ∧ (r.template.region i).2 = none

/-- Root-and-tail admissible stacking index (`IsGoodStkIdx`): pure macro tail (`i ≥ 3`) PLUS
    if the depth-1 midpoint is placed (`midPlaced 0 = true`), then slot `1` is macro (preserving
    sharp `m_micro / RB2 = n^{-2η₁/3}` jump caps & quadratic variation across ALL `E_stk`!).
    Closed under `stkResPrefix`, `stkResTail1`, `stkResExtendChild`, `stkResUnplace`,
    `stkResDemoteSig`, `stkResSwapLastTwo`, and `stkResMacroize`! -/
def IsGoodStkIdx {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) : Prop :=
  IsMacroTailStkIdx r ∧
  (r.template.midPlaced ⟨0, by omega⟩ = true → (r.template.region ⟨1, by omega⟩).1.isLeft)

/-- Every depth-1 stacking index (`r.len = 0`) vacuously obeys `IsMacroTailStkIdx`. -/
lemma isMacroTailStkIdx_of_len_zero {n R0 M_dir m_micro D₀ M_stk : ℕ}
    {r : StkResIdx n R0 M_dir m_micro D₀ M_stk} (h0 : r.len.1 = 0) :
    IsMacroTailStkIdx r := fun i hi => by
  have := i.2; unfold StkResIdx.pathLen at this; omega

/-- Length-`(m - 1)` prefix of a stacking index `r` with `1 ≤ r.len.1` (`2 ≤ r.pathLen`). -/
def stkResPrefix {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) (hLen : 1 ≤ r.len.1) :
    StkResIdx n R0 M_dir m_micro D₀ M_stk where
  root := r.root
  len := ⟨r.len.1 - 1, by have := r.len.2; omega⟩
  template :=
    { midPlaced := fun j => r.template.midPlaced ⟨j.1, by have hj : j.1 < r.len.1 - 1 + 1 := j.2; omega⟩
      region := fun i => r.template.region ⟨i.1, by have hi : i.1 < 2 * (r.len.1 - 1 + 1) + 1 := i.2; omega⟩
      sig := fun i => r.template.sig ⟨i.1, by have hi : i.1 < 2 * (r.len.1 - 1 + 1) + 1 := i.2; omega⟩ }

/-- Depth-1 tail triple `U_m` of `r` (`1 ≤ r.len.1`) rooted at a given junction vertex `y`. -/
@[reducible] def stkResTail1 {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) (hLen : 1 ≤ r.len.1)
    (y : Fin n × Fin n) : StkResIdx n R0 M_dir m_micro D₀ M_stk where
  root := y
  len := ⟨0, by have := r.len.2; omega⟩
  template :=
    { midPlaced := fun _ => r.template.midPlaced ⟨r.len.1, by omega⟩
      region := fun i =>
        if i.1 = 0 then r.template.region ⟨2 * r.len.1, by omega⟩
        else if i.1 = 1 then r.template.region ⟨2 * r.len.1 + 1, by omega⟩
        else r.template.region ⟨2 * r.len.1 + 2, by omega⟩
      sig := fun i =>
        if i.1 = 0 then r.template.sig ⟨2 * r.len.1, by omega⟩
        else if i.1 = 1 then r.template.sig ⟨2 * r.len.1 + 1, by omega⟩
        else r.template.sig ⟨2 * r.len.1 + 2, by omega⟩ }

lemma stkResPrefix_isMacroTail {n R0 M_dir m_micro D₀ M_stk : ℕ}
    {r : StkResIdx n R0 M_dir m_micro D₀ M_stk} (hLen : 1 ≤ r.len.1)
    (hMT : IsMacroTailStkIdx r) :
    IsMacroTailStkIdx (stkResPrefix r hLen) := fun i hi =>
  hMT ⟨i.1, by have := i.2; unfold StkResIdx.pathLen stkResPrefix at *; dsimp at *; omega⟩ hi

lemma stkResPrefix_isGood {n R0 M_dir m_micro D₀ M_stk : ℕ}
    {r : StkResIdx n R0 M_dir m_micro D₀ M_stk} (hLen : 1 ≤ r.len.1)
    (hG : IsGoodStkIdx r) :
    IsGoodStkIdx (stkResPrefix r hLen) :=
  ⟨stkResPrefix_isMacroTail hLen hG.1, hG.2⟩

/-- Attaching a macro Band-3 child triple `(c₁, c₂, σ₂)` (placed midpoint in `c₁`, open endpoint in
    `c₂` with Band-1 signature `σ₂`) at the far leaf of `r` (`r.pathLen < M_stk`). -/
def stkResExtendChild {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) (hLt : r.len.1 + 1 < M_stk)
    (c₁ c₂ : {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir})
    (σ₂ : Band1StateSig R0) : StkResIdx n R0 M_dir m_micro D₀ M_stk where
  root := r.root
  len := ⟨r.len.1 + 1, hLt⟩
  template :=
    { midPlaced := fun j =>
        if hj : j.1 < r.len.1 + 1 then r.template.midPlaced ⟨j.1, hj⟩ else true
      region := fun i =>
        if hi : i.1 < 2 * (r.len.1 + 1) + 1 then r.template.region ⟨i.1, hi⟩
        else if i.1 = 2 * (r.len.1 + 1) + 1 then (Sum.inl c₁, none)
        else (Sum.inl c₂, none)
      sig := fun i =>
        if hi : i.1 < 2 * (r.len.1 + 1) + 1 then r.template.sig ⟨i.1, hi⟩
        else σ₂ }

lemma stkResExtendChild_isMacroTail {n R0 M_dir m_micro D₀ M_stk : ℕ}
    {r : StkResIdx n R0 M_dir m_micro D₀ M_stk} (hLt : r.len.1 + 1 < M_stk)
    (hMT : IsMacroTailStkIdx r)
    (c₁ c₂ : {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir})
    (σ₂ : Band1StateSig R0) :
    IsMacroTailStkIdx (stkResExtendChild r hLt c₁ c₂ σ₂) := fun i hi => by
  unfold stkResExtendChild; dsimp only
  split_ifs with h1 h2
  · exact hMT ⟨i.1, h1⟩ hi
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

lemma stkResExtendChild_isGood {n R0 M_dir m_micro D₀ M_stk : ℕ}
    {r : StkResIdx n R0 M_dir m_micro D₀ M_stk} (hLt : r.len.1 + 1 < M_stk)
    (hG : IsGoodStkIdx r)
    (c₁ c₂ : {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir})
    (σ₂ : Band1StateSig R0) :
    IsGoodStkIdx (stkResExtendChild r hLt c₁ c₂ σ₂) := by
  refine ⟨stkResExtendChild_isMacroTail hLt hG.1 c₁ c₂ σ₂, fun hPl => ?_⟩
  unfold stkResExtendChild at hPl ⊢; dsimp only at hPl ⊢
  rw [dif_pos (by omega : (0 : ℕ) < r.len.1 + 1)] at hPl
  rw [dif_pos (by omega : (1 : ℕ) < 2 * (r.len.1 + 1) + 1)]
  exact hG.2 hPl

/-- Valid state-realization finset `V_k(r)` of `r` at state `st`. -/
noncomputable def stkResValidSet {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) :
    Finset (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) :=
  (stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r).filter (IsStkStateValidRes r.template st)

lemma stkResRawCount_eq_card_validSet {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) :
    stkResRawCount hn R0 M_dir RB2 hm D₀ M_stk r st =
      ((stkResValidSet hn R0 M_dir RB2 hm D₀ M_stk r st).card : ℝ) := by
  unfold stkResRawCount stkResValidSet
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **EXACT MANUSCRIPT EQ. (56) STACKING TRACKING CENTER `stkResTV r k st` (`\mathcal{T} V_k`)**:
    - At depth `m = 1` (`r.len = 0`): `stkResTV r k st = stkResVRef r k` (purely deterministic!);
    - At depth `m ≥ 2` (`1 ≤ r.len`): sums the depth-1 reference count `stkResVRef (U_m(f_pre)) k`
      over all realized length-`(m - 1)` prefixes `f_pre ∈ V_k^-(r_pre)`! -/
noncomputable def stkResTV {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : ℝ :=
  if hLen : 1 ≤ r.len.1 then
    ∑ f_pre ∈ stkResValidSet hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk (stkResPrefix r hLen) st,
      stkResVRef hn M_dir RB2 hm D₀ M_stk
        (stkResTail1 r hLen (f_pre (Fin.last (2 * ((stkResPrefix r hLen).len.1 + 1))))) k
  else
    stkResVRef hn M_dir RB2 hm D₀ M_stk r k

/-- Exact stacking deviation `\mathcal{D} V_k = V_k - \mathcal{T} V_k`! -/
noncomputable def stkResDev {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : ℝ :=
  stkResRawCount hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r st -
    stkResTV hn M_dir RB2 hm D₀ M_stk r k st

lemma stkResTV_of_len_zero {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (h0 : r.len.1 = 0)
    (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) :
    stkResTV hn M_dir RB2 hm D₀ M_stk r k st = stkResVRef hn M_dir RB2 hm D₀ M_stk r k := by
  unfold stkResTV; rw [dif_neg (by omega)]

lemma stkResDev_of_len_zero {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (h0 : r.len.1 = 0)
    (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) :
    stkResDev hn M_dir RB2 hm D₀ M_stk r k st =
      stkResRawCount hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r st -
        stkResVRef hn M_dir RB2 hm D₀ M_stk r k := by
  unfold stkResDev; rw [stkResTV_of_len_zero hn M_dir RB2 hm D₀ M_stk r h0]

/-! ### 3. Exact `β₀`-Carrying Post-Activation Barrier, `stkCgeoMin` & Retired-Frozen Processes -/

/-- Product of `band1Beta0Step` factors over all non-root open slots and state-`0` Band-1 directions of `r`. -/
noncomputable def stkBeta0Prod {n M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) : ℝ :=
  ∏ i ∈ r.template.nonRootOpenSlots,
    ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = false),
      band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region i)).band1Band d)

/-- Exact two-sided bounds `1 / conBeta0Inv ≤ stkBeta0Prod r k ≤ 1` for EVERY `r : StkResIdx` and `k ≤ N`! -/
lemma stkBeta0Prod_bounds {n M_dir m_micro D₀ : ℕ}
    (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk) :
    let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
    conBeta0Lo ^ (D * (2 * certScheduleBaseActual.Mstk + 1)) ≤ stkBeta0Prod r k ∧
    stkBeta0Prod r k ≤ 1 := by
  intro D
  have hEach := fun i d => band1Beta0Step_bounds_all hn hM hDiv80k hMSize hnSize hkN d
    ((band3RegionResCell (r.template.region i)).band1Band d)
  have hB0Pos : 0 < conBeta0Lo := conBeta0Lo_pos
  have hB0Le1 : conBeta0Lo ≤ 1 := conBeta0Lo_le_one
  unfold stkBeta0Prod
  constructor
  · have hIn : ∀ i ∈ r.template.nonRootOpenSlots,
        conBeta0Lo ^ D ≤
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = false),
            band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region i)).band1Band d) := fun i _ => by
      have h1 : conBeta0Lo ^ (Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 =>
            r.template.sig i d = false)).card ≤
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = false),
            band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region i)).band1Band d) := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => hB0Pos.le) (fun d _ => (hEach i d).1)
      have hCLe : (Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 =>
            r.template.sig i d = false)).card ≤ D := le_trans (Finset.card_le_univ _) le_rfl
      exact le_trans (pow_le_pow_of_le_one hB0Pos.le hB0Le1 hCLe) h1
    have hOut : (conBeta0Lo ^ D) ^ r.template.nonRootOpenSlots.card ≤
        ∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = false),
          band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region i)).band1Band d) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hIn
    have hOpLe : r.template.nonRootOpenSlots.card ≤ 2 * certScheduleBaseActual.Mstk + 1 := by
      have hPL : r.len.1 + 1 ≤ certScheduleBaseActual.Mstk := r.len.2
      exact le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
    rw [pow_mul]
    exact le_trans (pow_le_pow_of_le_one (by positivity) (pow_le_one₀ hB0Pos.le hB0Le1) hOpLe) hOut
  · exact Finset.prod_le_one₀ (fun i _ => Finset.prod_nonneg fun d _ => le_trans hB0Pos.le (hEach i d).1)
      (fun i _ => Finset.prod_le_one₀ (fun d _ => le_trans hB0Pos.le (hEach i d).1) (fun d _ => (hEach i d).2))

/-- Exact `β₀`-carrying scale envelope `stkResVScaleExact r k = stkResVScaleFull r k * stkBeta0Prod r k`! -/
noncomputable def stkResVScaleExact {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) : ℝ :=
  stkResVScaleFull hn M_dir RB2 hm D₀ M_stk r k * stkBeta0Prod r k

/-- Exact post-activation turn-on amplifier `stkResPostGV` using `conK1Post, conK2Post` (`≥ stkResGV`). -/
noncomputable def stkResPostGV (q : certScheduleBaseActual.DEMParams)
    {n M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let L_n := egloL n
  let ln_n := Real.log (n : ℝ)
  let t_k := (k : ℝ) / (n : ℝ)
  let T := r.template
  stkCV q n r.pathLen * egloEClock p n k * L_n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * t_k) *
    (∏ i ∈ T.nonRootPlacedSlots,
      localAmp (conK1Post q) ln_n (concreteRhoCell n k (band3RegionResCell (T.region i))) *
        (1 + 1 / concreteRhoCell n k (band3RegionResCell (T.region i)))) *
    (∏ i ∈ T.nonRootOpenSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => T.sig i d = true),
        localAmp (conK1Post q) ln_n (concreteBeta1Cell M_dir n k (band3RegionResCell (T.region i)) d) *
          (1 + 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (T.region i)) d))

/-- Cancelled product `stkResPostGVVScaleExact = stkResPostGV * stkResVScaleExact` (well-defined even when `ρ = 0` or `β₁ = 0`). -/
noncomputable def stkResPostGVVScaleExact (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let L_n := egloL n
  let ln_n := Real.log (n : ℝ)
  let t_k := (k : ℝ) / (n : ℝ)
  let T := r.template
  stkCV q n r.pathLen * egloEClock p n k * L_n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * t_k) *
    (∏ i ∈ T.nonRootPlacedSlots,
      localAmp (conK1Post q) ln_n (concreteRhoCell n k (band3RegionResCell (T.region i))) *
        (concreteRhoCell n k (band3RegionResCell (T.region i)) + 1)) *
    (∏ i ∈ T.nonRootOpenSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => T.sig i d = true),
        localAmp (conK1Post q) ln_n (concreteBeta1Cell M_dir n k (band3RegionResCell (T.region i)) d) *
          (concreteBeta1Cell M_dir n k (band3RegionResCell (T.region i)) d + 1)) *
    stkResVScale hn M_dir RB2 hm D₀ M_stk r k *
    stkBeta0Prod r k

/-- Exact critical-window width `W_crit(r; k) = conBeta0Inv * stkResPostGVVScaleExact q r k`. -/
noncomputable def stkResWCrit (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) : ℝ :=
  conBeta0Inv * stkResPostGVVScaleExact q hn M_dir RB2 hm D₀ M_stk r k

/-- Exact post-activation barrier `stkResBarrierExact = stkResFV * stkResVScaleExact + 2 * stkResWCrit`! -/
noncomputable def stkResBarrierExact (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) : ℝ :=
  stkResFV q n r.pathLen k * stkResVScaleExact hn M_dir RB2 hm D₀ M_stk r k +
    2 * stkResWCrit q hn M_dir RB2 hm D₀ M_stk r k

/-- Raw signed excess `G_{r, sgn}(k, st) = (± stkResDev r k st) - stkResBarrierExact q r k`. -/
noncomputable def stkResPostRawG (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (sgn : Bool)
    (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : ℝ :=
  let dev := stkResDev hn M_dir RB2 hm D₀ M_stk r k st
  (if sgn then dev else -dev) - stkResBarrierExact q hn M_dir RB2 hm D₀ M_stk r k

/-- Prefix-adapted full retirement rule `J_V` for `StkResIdx` (matches `stkResRetired`). -/
def stkResFullRetireRule {n N M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N :=
  fun k pref => stkResRetired r k.1 (pref (Fin.last k.1))

/-- Retired-frozen post-activation critical-window prefix process `Z_{r, sgn}(k, pref)` for `StkResIdx`:
    if `r` is already retired at `k_act` (or `k < k_act`), stays at `-stkResWCrit q r k_act`
    (guaranteeing `hInit` unconditionally!); otherwise starts at `stkResPostRawG ... k_act` and
    accumulates increments `Δ G` while unretired! -/
noncomputable def stkResPostZProc (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (sgn : Bool) :
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) →
    (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) → ℝ :=
  let N := Nat.floor (certMass * (n : ℝ))
  let k_act := stkResKAct (N := N) q r
  fun k pref =>
    if hkAct : k_act ≤ k.1 then
      if stkResRetired r k_act (pref ⟨k_act, Nat.lt_succ_of_le hkAct⟩) then
        -stkResWCrit q hn M_dir RB2 hm D₀ M_stk r k_act
      else
        stkResPostRawG q hn M_dir RB2 hm D₀ M_stk r sgn k_act (pref ⟨k_act, Nat.lt_succ_of_le hkAct⟩) +
          retiredFrozenPrefProc k_act (stkResFullRetireRule (N := N) r)
            (fun j pj => stkResPostRawG q hn M_dir RB2 hm D₀ M_stk r sgn j.1 (pj (Fin.last j.1))) k pref
    else
      -stkResWCrit q hn M_dir RB2 hm D₀ M_stk r k_act

/-- **ACYCLIC `Cgeo` FLOOR FOR `I_stk` DRIFT (`stkCgeoMin`)**:
    Depends STRICTLY on `D : ℕ` (and `certScheduleBaseActual`), NEVER on `Cgeo`, `M_dir`, or `D₀`!
    Choosing `q.Cgeo ≥ stkCgeoMin q.D` forces `q.Bstk` to crush ALL simple-leaf child-stacking factors
    `K_ref² * (uMax / c_beta) * 320001 * (3 e^{K1})^{D+1}` with factor `> 1000x` margin! -/
noncomputable def stkCgeoMin (D : ℕ) (hD : 1 ≤ D) : ℝ :=
  let p := certScheduleBaseActual
  let q0 : p.DEMParams := ⟨D, 1, 1, hD, le_rfl, le_rfl⟩
  max 1 (100000000 * ((3 * Real.exp (conK1Post q0)) ^ (D + 1)) *
    (1 / ((0.225 * certEpsDir) ^ D)) * conCstatePost q0 * conBeta0Inv ^ 2 *
    (1 / p.c0) * (1 + conPsiEff))

lemma stkCgeoMin_ge_one (D : ℕ) (hD : 1 ≤ D) : 1 ≤ stkCgeoMin D hD :=
  le_max_left _ _

lemma conK1Post_eq_of_D_eq {q₁ q₂ : certScheduleBaseActual.DEMParams} (hD : q₁.D = q₂.D) :
    conK1Post q₁ = conK1Post q₂ := by
  unfold conK1Post ScheduleBase.DEMParams.Mfac; rw [hD]

lemma conCstatePost_eq_of_D_eq {q₁ q₂ : certScheduleBaseActual.DEMParams} (hD : q₁.D = q₂.D) :
    conCstatePost q₁ = conCstatePost q₂ := by
  unfold conCstatePost; rw [conK1Post_eq_of_D_eq hD, hD]

lemma conK2Post_eq_of_D_eq {q₁ q₂ : certScheduleBaseActual.DEMParams} (hD : q₁.D = q₂.D) :
    conK2Post q₁ = conK2Post q₂ := by
  unfold conK2Post ScheduleBase.DEMParams.Mfac; rw [conCstatePost_eq_of_D_eq hD, hD]


/-! ### 4. Scale/Barrier Identities, Two-Regime Drift, Child Constructors & `StkTrackAt` -/

/-! #### 4a. Basic Exact Identities & Comparisons for `stkResVScaleExact`, `stkResPostGVVScaleExact`, `stkResWCrit` -/

lemma stkResKAct_le_N (q : certScheduleBaseActual.DEMParams)
    {n N M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) :
    stkResKAct (N := N) q r ≤ N := by
  unfold stkResKAct
  split_ifs with h0
  · exact Nat.zero_le N
  · dsimp only
    split_ifs with hNE
    · exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hNE)).1)
    · exact le_rfl

lemma stkResGeoFloor_pos {n R0 M_dir m_micro D₀ M_stk : ℕ} (hn3 : 3 ≤ n)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) :
    0 < stkResGeoFloor R0 M_dir m_micro D₀ M_stk r := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  unfold stkResGeoFloor
  split_ifs
  · exact mul_pos (mul_pos (egloScaleB_pos n m_micro) hLogPos) (by positivity)
  · positivity

lemma stkResGeoEnv_pos {n R0 M_dir RB2 m_micro D₀ M_stk : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m_micro)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) :
    0 < stkResGeoEnv (by omega) R0 M_dir RB2 hm D₀ M_stk r :=
  lt_of_lt_of_le (stkResGeoFloor_pos hn3 r) (stkResGeoFloor_le_geoEnv (by omega) R0 M_dir RB2 hm D₀ M_stk r)

lemma stkResVScale_pos {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) :
    0 < stkResVScale (by omega) M_dir RB2 hm D₀ M_stk r k := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hEnv := stkResGeoEnv_pos (RB2 := RB2) hn3 hm r
  unfold stkResVScale
  exact mul_pos (mul_pos
    (by linarith [Nat.cast_nonneg (α := ℝ) (stkGeoRealizationsRes (by omega) certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card])
    (Finset.prod_pos fun _ _ => by positivity)) (Finset.prod_pos fun _ _ => Real.exp_pos _)

/-- Exact factorization of `stkResVScaleExact`: identical time-dependent weight as `stkResVRef`! -/
theorem stkResVScaleExact_eq_prod {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) :
    stkResVScaleExact hn M_dir RB2 hm D₀ M_stk r k =
      (((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) +
          stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r) *
        (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots,
          band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) := by
  unfold stkResVScaleExact stkResVScaleFull stkResVScale stkBeta0Prod
  have hPl : (∏ i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
      (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) =
      ∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
  have hSig : ∀ i ∈ r.template.nonRootOpenSlots,
      (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
        concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
      (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = false),
        band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) =
      band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) := fun i _ => by
    unfold band1SigProbStep band1SigProbStepGen concreteBeta1Cell band1Beta0Step
    have hPart : (Finset.univ : Finset (PaperBand1DirIdx certScheduleBaseActual.R0)) =
        (Finset.univ.filter fun d => r.template.sig i d = true) ∪
        (Finset.univ.filter fun d => r.template.sig i d = false) := by
      ext d; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      cases r.template.sig i d <;> simp
    have hDisj : Disjoint (Finset.univ.filter fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true)
        (Finset.univ.filter fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = false) :=
      Finset.disjoint_left.mpr fun d h1 h2 => by
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rw [h1'] at h2'; exact Bool.noConfusion h2'
    conv_rhs => rw [hPart, Finset.prod_union hDisj]
    congr 1
    · refine Finset.prod_congr rfl fun d hd => by rw [if_pos (Finset.mem_filter.mp hd).2]
    · refine Finset.prod_congr rfl fun d hd => by rw [if_neg (by rw [(Finset.mem_filter.mp hd).2]; decide)]
  have hOp : (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
      (∏ i ∈ r.template.nonRootOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
      (∏ i ∈ r.template.nonRootOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = false),
          band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) =
      ∏ i ∈ r.template.nonRootOpenSlots,
        band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := by
    rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => by rw [hSig i hi]; ring
  calc _ = (((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) +
            stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r) *
          ((∏ i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
           (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)))) *
          ((∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
           (∏ i ∈ r.template.nonRootOpenSlots,
             ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
               concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
           (∏ i ∈ r.template.nonRootOpenSlots,
             ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = false),
               band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region i)).band1Band d))) := by ring
    _ = _ := by rw [hPl, hOp]

lemma stkResVRef_le_vScaleExact {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) :
    0 ≤ stkResVRef (by omega) M_dir RB2 hm D₀ M_stk r k ∧
    stkResVRef (by omega) M_dir RB2 hm D₀ M_stk r k ≤
      stkResVScaleExact (by omega) M_dir RB2 hm D₀ M_stk r k := by
  have hn : 0 < n := by omega
  have hSigNN : ∀ (c : PaperRefinedCell certScheduleBaseActual.R0) (σ : Band1StateSig certScheduleBaseActual.R0),
      0 ≤ band1SigProbStep M_dir n k c σ := fun c σ => by
    unfold band1SigProbStep band1SigProbStepGen; refine Finset.prod_nonneg fun d _ => ?_
    split_ifs
    · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
    · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
  have hW0 : 0 ≤ (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
      (∏ i ∈ r.template.nonRootOpenSlots,
        band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg k _) (Nat.cast_nonneg _))
      (Finset.prod_nonneg fun _ _ => mul_nonneg (hSigNN _ _) (Real.exp_pos _).le)
  have hFl := stkResGeoEnv_pos (RB2 := RB2) hn3 hm r
  constructor
  · unfold stkResVRef; rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hW0
  · rw [stkResVScaleExact_eq_prod]; unfold stkResVRef; rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hW0

/-- Exact algebraic cancellation `stkResPostGVVScaleExact = stkResPostGV * stkResVScaleExact` whenever active `ρ, β₁ > 0`! -/
theorem stkResPostGVVScaleExact_eq_mul (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ)
    (hRhoPos : ∀ i ∈ r.template.nonRootPlacedSlots, 0 < concreteRhoCell n k (band3RegionResCell (r.template.region i)))
    (hBetaPos : ∀ i ∈ r.template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0,
      r.template.sig i d = true → 0 < concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) :
    stkResPostGVVScaleExact q hn M_dir RB2 hm D₀ M_stk r k =
      stkResPostGV q r k * stkResVScaleExact hn M_dir RB2 hm D₀ M_stk r k := by
  unfold stkResPostGVVScaleExact stkResPostGV stkResVScaleExact stkResVScaleFull
  have hP : (∏ i ∈ r.template.nonRootPlacedSlots,
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (1 + 1 / concreteRhoCell n k (band3RegionResCell (r.template.region i)))) *
      (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) =
      ∏ i ∈ r.template.nonRootPlacedSlots,
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => by have := hRhoPos i hi; field_simp [this.ne'] <;> ring
  have hB : (∏ i ∈ r.template.nonRootOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (1 + 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d)) *
      (∏ i ∈ r.template.nonRootOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) =
      ∏ i ∈ r.template.nonRootOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d hd => by
      have := hBetaPos i hi d (Finset.mem_filter.mp hd).2; field_simp [this.ne'] <;> ring
  dsimp only; rw [← hP, ← hB]; ring

set_option maxHeartbeats 1600000 in
/-- Exact two-sided comparison between `stkResGVVScaleFull` and `stkResWCrit`! -/
theorem stkResWCrit_compare_full (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {n M_dir RB2 m_micro D₀ : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hm : 0 < m_micro)
    {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk) :
    let hn : 0 < n := by omega
    0 < stkResWCrit q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k ∧
    stkResGVVScaleFull q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k ≤
      stkResWCrit q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k ∧
    stkResBarrierExact q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k ≤
      stkResFV q n r.pathLen k * stkResVScaleFull hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k +
      conCg q * stkResGVVScaleFull q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k := by
  intro hn
  let p := certScheduleBaseActual
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLPos : 0 < egloL n := egloL_pos (by omega)
  have hB0 := stkBeta0Prod_bounds hn hM hDiv80k hMSize hnSize hkN r
  have hInvGe : 1 ≤ conBeta0Inv * stkBeta0Prod r k := by
    have hPos : 0 < conBeta0Lo ^ (D * (2 * p.Mstk + 1)) := pow_pos conBeta0Lo_pos _
    have hInvEq : conBeta0Inv * conBeta0Lo ^ (D * (2 * p.Mstk + 1)) = 1 := by
      unfold conBeta0Inv; exact one_div_mul_cancel hPos.ne'
    have hMul := mul_le_mul_of_nonneg_left hB0.1 conBeta0Inv_pos.le
    linarith
  have hB0Pos : 0 < stkBeta0Prod r k := lt_of_lt_of_le (pow_pos conBeta0Lo_pos _) hB0.1
  have hVSPos : 0 < stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r k
  have hCVPos : 0 < stkCV q n r.pathLen := stkCV_pos q (n := n) (by omega) r.pathLen
  have hK1Ge : q.K1 ≤ conK1Post q := conK1Post_ge_K1 q
  have hK2Ge : q.K2 ≤ conK2Post q := conK2Post_ge_K2 q
  have hTkLe2 : (k : ℝ) / (n : ℝ) ≤ 2 := by
    have h1 : (k : ℝ) ≤ certMass * (n : ℝ) := le_trans (Nat.cast_le.mpr hkN) (Nat.floor_le (by unfold certMass; positivity))
    rw [div_le_iff₀ hnPos]; nlinarith [show certMass ≤ 2 by unfold certMass; norm_num]
  have hExpK2Le : Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) ≤ Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK2Ge (by positivity))
  have hExpK2Ratio : Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) ≤
      Real.exp (2 * (conK2Post q - q.K2)) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have hLocLeAll : ∀ x : ℝ, 0 ≤ x →
      localAmp q.K1 (Real.log (n : ℝ)) x ≤ localAmp (conK1Post q) (Real.log (n : ℝ)) x ∧
      localAmp (conK1Post q) (Real.log (n : ℝ)) x ≤ Real.exp (conK1Post q - q.K1) * localAmp q.K1 (Real.log (n : ℝ)) x := fun x hx => by
    unfold localAmp
    have hMin0 : 0 ≤ min x (1 / Real.log (n : ℝ)) := le_min hx (by positivity)
    have hMinLe : Real.log (n : ℝ) * min x (1 / Real.log (n : ℝ)) ≤ 1 := by
      calc Real.log (n : ℝ) * min x (1 / Real.log (n : ℝ))
          ≤ Real.log (n : ℝ) * (1 / Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hLogPos.le
        _ = 1 := by field_simp [hLogPos.ne']
    constructor
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1Ge hLogPos.le) hMin0)
    · rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hSub : (conK1Post q - q.K1) * (Real.log (n : ℝ) * min x (1 / Real.log (n : ℝ))) ≤ conK1Post q - q.K1 :=
        mul_le_of_le_one_right (sub_nonneg.mpr hK1Ge) hMinLe
      nlinarith
  have hP1 : (∏ i ∈ r.template.nonRootPlacedSlots,
        localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) ≤
      ∏ i ∈ r.template.nonRootPlacedSlots,
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1) :=
    Finset.prod_le_prod₀ (fun i _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))]))
      (fun i _ => mul_le_mul_of_nonneg_right (hLocLeAll _ (concreteRhoCell_nonneg k _)).1 (by linarith [concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))]))
  have hB1 : (∏ i ∈ r.template.nonRootOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) ≤
      ∏ i ∈ r.template.nonRootOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1) :=
    Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one))
      (fun i _ => Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one))
        (fun d _ => mul_le_mul_of_nonneg_right (hLocLeAll _ (concreteBeta1Cell_nonneg M_dir n k _ _)).1 (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one)))
  have hPPos : 0 < ∏ i ∈ r.template.nonRootPlacedSlots,
      localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
        (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1) :=
    Finset.prod_pos fun i _ => mul_pos (localAmp_pos _ _ _) (by linarith [concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))])
  have hBPos : 0 < ∏ i ∈ r.template.nonRootOpenSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
          (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1) :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => mul_pos (localAmp_pos _ _ _) (add_pos_of_nonneg_of_pos (concreteBeta1Cell_nonneg M_dir n k _ _) zero_lt_one)
  have hWCritPos : 0 < stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k := by
    unfold stkResWCrit stkResPostGVVScaleExact
    have := conBeta0Inv_pos; have := egloEClock_pos p n k; have := Real.rpow_pos_of_pos hLPos (-(3 * (q.Mfac : ℝ)))
    have := Real.exp_pos (conK2Post q * ((k : ℝ) / (n : ℝ))); positivity
  have hGLeW : stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r k ≤ stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k := by
    unfold stkResGVVScaleFull stkResWCrit stkResPostGVVScaleExact
    have hPre0 : 0 ≤ stkCV q n r.pathLen * egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) := by
      have := egloEClock_pos p n k; have := Real.rpow_pos_of_pos hLPos (-(3 * (q.Mfac : ℝ))); positivity
    have hCore : stkCV q n r.pathLen * egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) *
          Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
          (∏ i ∈ r.template.nonRootPlacedSlots, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
          (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) *
          stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k ≤
        stkCV q n r.pathLen * egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) *
          Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
          (∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
          (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) *
          stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by
      refine mul_le_mul_of_nonneg_right ?_ hVSPos.le
      refine mul_le_mul ?_ hB1 (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
        mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one)) (by positivity)
      refine mul_le_mul ?_ hP1 (Finset.prod_nonneg fun _ _ =>
        mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg k _) zero_le_one)) (by positivity)
      exact mul_le_mul_of_nonneg_left hExpK2Le hPre0
    have hRHS0 : 0 ≤ stkCV q n r.pathLen * egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) *
          Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
          (∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
          (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) *
          stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hPre0 (Real.exp_pos _).le) hPPos.le) hBPos.le) hVSPos.le
    calc _ ≤ _ := hCore
      _ ≤ _ * (conBeta0Inv * stkBeta0Prod r k) := le_mul_of_one_le_right hRHS0 hInvGe
      _ = _ := by ring
  refine ⟨hWCritPos, hGLeW, ?_⟩
  -- Upper bound `stkResBarrierExact ≤ stkResFV * stkResVScaleFull + conCg * stkResGVVScaleFull`:
  have hFVLe : stkResFV q n r.pathLen k * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k ≤
      stkResFV q n r.pathLen k * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k := by
    unfold stkResVScaleExact
    have hF0 : 0 ≤ stkResFV q n r.pathLen k := mul_nonneg hCVPos.le (egloEClock_pos p n k).le
    have hV0 : 0 ≤ stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k := by
      unfold stkResVScaleFull
      exact mul_nonneg (mul_nonneg hVSPos.le (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _))
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _)
    rw [← mul_assoc]; exact mul_le_of_le_one_right (mul_nonneg hF0 hV0) hB0.2
  have hCardLe : r.template.nonRootPlacedSlots.card + r.template.nonRootState1Count ≤ q.Mfac := by
    have hPlLe : r.template.nonRootPlacedSlots.card ≤ p.Mstk := by
      rw [Band3PathTemplateRes.nonRootPlacedSlots_eq_placedSlots]
      exact le_trans r.template.placedSlots_card_le r.len.2
    have hS1Le : r.template.nonRootState1Count ≤ (2 * p.Mstk + 1) * q.D := by
      unfold Band3PathTemplateRes.nonRootState1Count
      calc _ ≤ ∑ _i ∈ r.template.nonRootOpenSlots, q.D :=
            Finset.sum_le_sum fun _ _ => le_trans (Finset.card_le_univ _) hQD
        _ = r.template.nonRootOpenSlots.card * q.D := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * p.Mstk + 1) * q.D := Nat.mul_le_mul_right q.D
            (le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; have := r.len.2; dsimp only [p]; omega))
    unfold ScheduleBase.DEMParams.Mfac
    have hM : (2 * q.D + 1) * (certScheduleBaseActual.Mstk + 2) = (2 * certScheduleBaseActual.Mstk + 1) * q.D + (3 * q.D + certScheduleBaseActual.Mstk + 2) := by ring
    dsimp only [p] at hPlLe hS1Le; omega
  have hP2 : (∏ i ∈ r.template.nonRootPlacedSlots,
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) ≤
      Real.exp (conK1Post q - q.K1) ^ r.template.nonRootPlacedSlots.card *
      ∏ i ∈ r.template.nonRootPlacedSlots,
        localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg k _) zero_le_one)) fun i _ => ?_
    have h := (hLocLeAll _ (concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i)))).2
    have hR0 : 0 ≤ concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1 := by linarith [concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))]
    nlinarith
  have hB2 : (∏ i ∈ r.template.nonRootOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) ≤
      Real.exp (conK1Post q - q.K1) ^ r.template.nonRootState1Count *
      ∏ i ∈ r.template.nonRootOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1) := by
    unfold Band3PathTemplateRes.nonRootState1Count
    rw [stk_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one)) fun i _ => ?_
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one)) fun d _ => ?_
    have h := (hLocLeAll _ (concreteBeta1Cell_nonneg M_dir n k (band3RegionResCell (r.template.region i)) d)).2
    have hR0 : 0 ≤ concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1 := by linarith [concreteBeta1Cell_nonneg M_dir n k (band3RegionResCell (r.template.region i)) d]
    nlinarith
  have hPowLe : Real.exp (conK1Post q - q.K1) ^ r.template.nonRootPlacedSlots.card *
      Real.exp (conK1Post q - q.K1) ^ r.template.nonRootState1Count ≤
      Real.exp ((q.Mfac : ℝ) * (conK1Post q - q.K1)) := by
    rw [← pow_add, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCardLe) (sub_nonneg.mpr hK1Ge))
  have hWLe : 2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k ≤
      conCg q * stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r k := by
    unfold stkResWCrit stkResPostGVVScaleExact stkResGVVScaleFull conCg conPostAmpRatio
    have hRatio : Real.exp (2 * (conK2Post q - q.K2)) *
        (Real.exp (conK1Post q - q.K1) ^ r.template.nonRootPlacedSlots.card *
         Real.exp (conK1Post q - q.K1) ^ r.template.nonRootState1Count) ≤
        Real.exp (2 * (conK2Post q - q.K2) + (q.Mfac : ℝ) * (conK1Post q - q.K1)) := by
      rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left hPowLe (Real.exp_pos _).le
    have hC0 : 0 ≤ stkCV q n r.pathLen * egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) := by
      have := egloEClock_pos p n k; have := Real.rpow_pos_of_pos hLPos (-(3 * (q.Mfac : ℝ))); positivity
    have hP0 : 0 ≤ ∏ i ∈ r.template.nonRootPlacedSlots, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
        (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1) :=
      Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg k _) zero_le_one)
    have hB0' : 0 ≤ ∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
        localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
          (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1) :=
      Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one)
    have hStep1 : stkCV q n r.pathLen * egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) *
          Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
          (∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
          (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) *
          stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k * stkBeta0Prod r k ≤
        Real.exp (2 * (conK2Post q - q.K2) + (q.Mfac : ℝ) * (conK1Post q - q.K1)) *
          (stkCV q n r.pathLen * egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) *
            Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
            (∏ i ∈ r.template.nonRootPlacedSlots, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
              (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
            (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
              localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
                (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) *
            stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) := by
      refine le_trans (mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 (Real.exp_pos _).le) hPPos.le) hBPos.le) hVSPos.le) hB0.2) ?_
      have hMul3 : (Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
          (∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
          (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1))) ≤
          Real.exp (2 * (conK2Post q - q.K2) + (q.Mfac : ℝ) * (conK1Post q - q.K1)) *
          (Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
            (∏ i ∈ r.template.nonRootPlacedSlots, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
              (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
            (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
              localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
                (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1))) := by
        have hA := mul_le_mul (mul_le_mul hExpK2Ratio hP2 hPPos.le (by positivity)) hB2 hBPos.le (by positivity)
        have hB := mul_le_mul_of_nonneg_right hRatio (mul_nonneg (mul_nonneg (Real.exp_pos (q.K2 * ((k : ℝ) / (n : ℝ)))).le hP0) hB0')
        linarith [show (Real.exp (2 * (conK2Post q - q.K2)) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ)))) *
            (Real.exp (conK1Post q - q.K1) ^ r.template.nonRootPlacedSlots.card *
              ∏ i ∈ r.template.nonRootPlacedSlots, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
                (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
            (Real.exp (conK1Post q - q.K1) ^ r.template.nonRootState1Count *
              ∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
                localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
                  (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) =
            (Real.exp (2 * (conK2Post q - q.K2)) *
              (Real.exp (conK1Post q - q.K1) ^ r.template.nonRootPlacedSlots.card *
               Real.exp (conK1Post q - q.K1) ^ r.template.nonRootState1Count)) *
            (Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
              (∏ i ∈ r.template.nonRootPlacedSlots, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
                (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
              (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
                localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
                  (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1))) by ring]
      have hMul4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMul3 hVSPos.le) hC0
      linarith
    have hMul2 := mul_le_mul_of_nonneg_left hStep1 (show 0 ≤ 2 * conBeta0Inv by have := conBeta0Inv_pos; positivity)
    have hEqL : 2 * (conBeta0Inv * (stkCV q n r.pathLen * egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) *
          Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
          (∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
          (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) *
          stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k * stkBeta0Prod r k)) =
        (2 * conBeta0Inv) * (stkCV q n r.pathLen * egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) *
          Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
          (∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
          (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) *
          stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k * stkBeta0Prod r k) := by ring
    have hExpPost : Real.exp (2 * (conK2Post q - q.K2) + (q.Mfac : ℝ) * (conK1Post q - q.K1)) ≤
        Real.exp (2 * conK2Post q + (q.Mfac : ℝ) * conK1Post q) := by
      apply Real.exp_le_exp.mpr
      have hK1 : 0 ≤ q.K1 := q.K1_pos.le
      have hK2 : 0 ≤ q.K2 := by
        unfold ScheduleBase.DEMParams.K2
        have := q.Cstate_pos; have := p.huMax_ge1; have := p.Cdir_pos; positivity
      nlinarith only [hK1, hK2, Nat.cast_nonneg (α := ℝ) q.Mfac]
    have hBaseNN : 0 ≤ stkCV q n r.pathLen * egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) *
          Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
          (∏ i ∈ r.template.nonRootPlacedSlots, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
          (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) *
          stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 (Real.exp_pos _).le) hP0) hB0') hVSPos.le
    have hLift : (2 * conBeta0Inv) * (Real.exp (2 * (conK2Post q - q.K2) + (q.Mfac : ℝ) * (conK1Post q - q.K1)) *
          (stkCV q n r.pathLen * egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) *
            Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
            (∏ i ∈ r.template.nonRootPlacedSlots, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
              (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
            (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
              localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
                (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) *
            stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k)) ≤
        2 * conBeta0Inv * Real.exp (2 * conK2Post q + (q.Mfac : ℝ) * conK1Post q) *
          (stkCV q n r.pathLen * egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) *
            Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
            (∏ i ∈ r.template.nonRootPlacedSlots, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
              (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
            (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
              localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
                (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) *
            stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExpPost (by have := conBeta0Inv_pos; positivity)) hBaseNN
    exact le_trans (le_of_eq hEqL) (le_trans hMul2 hLift)
  unfold stkResBarrierExact; linarith only [hFVLe, hWLe]

/-- Exact lower bound `stkResWCrit q r k' ≥ c * n^{-η₁/4} * L_n^{-3 M_fac} * stkResVScale r k'`,
    for the Freedman jump/variance ratio `W_crit / vScale`! -/
theorem stkResVScale_le_wCrit_mul (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 m_micro D₀ : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hm : 0 < m_micro)
    {k' : ℕ} (hk'N : k' ≤ Nat.floor (certMass * (n : ℝ)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k' ≤
      ((n : ℝ) ^ (p.eta1 / 4) * (egloL n) ^ (3 * q.Mfac)) *
        stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k' := by
  intro p hn
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLPos : 0 < egloL n := egloL_pos (by omega)
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  have hB0 := stkBeta0Prod_bounds hn hM hDiv80k hMSize hnSize hk'N r
  have hInvGe : 1 ≤ conBeta0Inv * stkBeta0Prod r k' := by
    have hPos : 0 < conBeta0Lo ^ (Fintype.card (PaperBand1DirIdx p.R0) * (2 * p.Mstk + 1)) := pow_pos conBeta0Lo_pos _
    have hInvEq : conBeta0Inv * conBeta0Lo ^ (Fintype.card (PaperBand1DirIdx p.R0) * (2 * p.Mstk + 1)) = 1 := by
      unfold conBeta0Inv; exact one_div_mul_cancel hPos.ne'
    linarith [mul_le_mul_of_nonneg_left hB0.1 conBeta0Inv_pos.le]
  have hCVGe1 : 1 ≤ stkCV q n r.pathLen := by
    unfold stkCV
    have hB1 : (1 : ℝ) ≤ (q.Bstk : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp q.Bstk_pos)
    exact real_one_le_mul_stk (one_le_pow₀ hLGe1) (one_le_pow₀ hB1)
  have hClockGe : (n : ℝ) ^ (-(p.eta1 / 4)) ≤ egloEClock p n k' := by
    unfold egloEClock eClock egloPsiStep
    rw [Real.rpow_def_of_pos hnPos]
    apply Real.exp_le_exp.mpr
    have h1 : 0 ≤ p.c0 * ((k' : ℝ) / (n : ℝ)) * Real.log (n : ℝ) := by have := p.c0_pos; positivity
    nlinarith
  have hExpK2Ge1 : 1 ≤ Real.exp (conK2Post q * ((k' : ℝ) / (n : ℝ))) :=
    Real.one_le_exp (mul_nonneg (conK2Post_pos q).le (by positivity))
  have hPGe1 : 1 ≤ ∏ i ∈ r.template.nonRootPlacedSlots,
      localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k' (band3RegionResCell (r.template.region i))) *
        (concreteRhoCell n k' (band3RegionResCell (r.template.region i)) + 1) :=
    real_one_le_prod_stk fun i _ =>
      real_one_le_mul_stk (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteRhoCell_nonneg k' _)).1
        (by linarith [concreteRhoCell_nonneg (n := n) k' (band3RegionResCell (r.template.region i))])
  have hBGe1 : 1 ≤ ∏ i ∈ r.template.nonRootOpenSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k' (band3RegionResCell (r.template.region i)) d) *
          (concreteBeta1Cell M_dir n k' (band3RegionResCell (r.template.region i)) d + 1) :=
    real_one_le_prod_stk fun i _ => real_one_le_prod_stk fun d _ =>
      real_one_le_mul_stk (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteBeta1Cell_nonneg M_dir n k' _ _)).1
        (by linarith [concreteBeta1Cell_nonneg M_dir n k' (band3RegionResCell (r.template.region i)) d])
  have hVSPos := stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r k'
  have hWGe : (n : ℝ) ^ (-(p.eta1 / 4)) * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
      stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k' ≤ stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k' := by
    unfold stkResWCrit stkResPostGVVScaleExact
    have hProdGe : 1 ≤ stkCV q n r.pathLen * Real.exp (conK2Post q * ((k' : ℝ) / (n : ℝ))) *
        (∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k' (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k' (band3RegionResCell (r.template.region i)) + 1)) *
        (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k' (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k' (band3RegionResCell (r.template.region i)) d + 1)) *
        (conBeta0Inv * stkBeta0Prod r k') :=
      real_one_le_mul_stk
        (real_one_le_mul_stk (real_one_le_mul_stk (real_one_le_mul_stk hCVGe1 hExpK2Ge1) hPGe1) hBGe1)
        hInvGe
    have hCore : (n : ℝ) ^ (-(p.eta1 / 4)) * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
        stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k' ≤
        egloEClock p n k' * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hClockGe (Real.rpow_pos_of_pos hLPos _).le) hVSPos.le
    have hMid0 : 0 ≤ egloEClock p n k' * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k' :=
      mul_nonneg (mul_nonneg (egloEClock_pos p n k').le (Real.rpow_pos_of_pos hLPos _).le) hVSPos.le
    calc _ ≤ _ := hCore
      _ ≤ _ * (stkCV q n r.pathLen * Real.exp (conK2Post q * ((k' : ℝ) / (n : ℝ))) *
          (∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k' (band3RegionResCell (r.template.region i))) *
            (concreteRhoCell n k' (band3RegionResCell (r.template.region i)) + 1)) *
          (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k' (band3RegionResCell (r.template.region i)) d) *
              (concreteBeta1Cell M_dir n k' (band3RegionResCell (r.template.region i)) d + 1)) *
          (conBeta0Inv * stkBeta0Prod r k')) := le_mul_of_one_le_right hMid0 hProdGe
      _ = _ := by ring
  have hInv : ((n : ℝ) ^ (p.eta1 / 4) * (egloL n) ^ (3 * q.Mfac)) *
      ((n : ℝ) ^ (-(p.eta1 / 4)) * (egloL n) ^ (-(3 * (q.Mfac : ℝ)))) = 1 := by
    have h1 : (n : ℝ) ^ (p.eta1 / 4) * (n : ℝ) ^ (-(p.eta1 / 4)) = 1 := by rw [← Real.rpow_add hnPos]; simp
    have h2 : (egloL n) ^ (3 * q.Mfac) * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) = 1 := by
      rw [← Real.rpow_natCast (egloL n) (3 * q.Mfac), ← Real.rpow_add hLPos]
      have : ((3 * q.Mfac : ℕ) : ℝ) + -(3 * (q.Mfac : ℝ)) = 0 := by push_cast; ring
      rw [this, Real.rpow_zero]
    calc _ = ((n : ℝ) ^ (p.eta1 / 4) * (n : ℝ) ^ (-(p.eta1 / 4))) *
            ((egloL n) ^ (3 * q.Mfac) * (egloL n) ^ (-(3 * (q.Mfac : ℝ)))) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  calc stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k'
      = ((n : ℝ) ^ (p.eta1 / 4) * (egloL n) ^ (3 * q.Mfac)) *
          ((n : ℝ) ^ (-(p.eta1 / 4)) * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
            stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k') := by rw [← mul_assoc, hInv, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hWGe (by positivity)

/-- Exact `stkResPostZProc` value identities: at `k_act`, at any unretired `k ≥ k_act`, and one-step increment! -/
lemma stkResPostZProc_identities (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (sgn : Bool) :
    let N := Nat.floor (certMass * (n : ℝ))
    let k_act := stkResKAct (N := N) q r
    let Z := fun (_ : Unit) => stkResPostZProc q hn M_dir RB2 hm D₀ M_stk r sgn
    let G := fun k st => stkResPostRawG q hn M_dir RB2 hm D₀ M_stk r sgn k st
    (∀ ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0),
      liftPrefixProc Z () k_act ω =
        if stkResRetired r k_act (ω ⟨k_act, Nat.lt_succ_of_le (stkResKAct_le_N q r)⟩) then
          -stkResWCrit q hn M_dir RB2 hm D₀ M_stk r k_act
        else G k_act (ω ⟨k_act, Nat.lt_succ_of_le (stkResKAct_le_N q r)⟩)) ∧
    (∀ (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)),
      k_act ≤ k.1 →
      (∀ m : Fin (k.1 + 1), ¬ stkResRetired r m.1 (pref m)) →
      stkResPostZProc q hn M_dir RB2 hm D₀ M_stk r sgn k pref = G k.1 (pref (Fin.last k.1))) ∧
    (∀ (j : ℕ) (hj : j < N) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)),
      k_act ≤ j →
      liftPrefixProc Z () (j + 1) ω - liftPrefixProc Z () j ω =
        if ¬ stkResRetired r k_act (ω ⟨k_act, Nat.lt_succ_of_le (stkResKAct_le_N q r)⟩) ∧
            j + 1 < prefixStop (stkResFullRetireRule (N := N) r) ω then
          G (j + 1) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) - G j (ω ⟨j, Nat.lt_succ_of_lt hj⟩)
        else 0) := by
  intro N k_act Z G
  have hkActLeN : k_act ≤ N := stkResKAct_le_N q r
  refine ⟨?_, ?_, ?_⟩
  · intro ω
    unfold liftPrefixProc Z stkResPostZProc
    rw [dif_pos hkActLeN, dif_pos le_rfl]
    have hZero : retiredFrozenPrefProc k_act (stkResFullRetireRule (N := N) r)
        (fun j pj => G j.1 (pj (Fin.last j.1))) ⟨k_act, Nat.lt_succ_of_le hkActLeN⟩
        (pathPrefix ω ⟨k_act, Nat.lt_succ_of_le hkActLeN⟩) = 0 := by
      unfold retiredFrozenPrefProc
      exact Finset.sum_eq_zero fun i _ => if_neg (fun h => not_le_of_gt i.2 h.1)
    dsimp only [pathPrefix, k_act, G, N] at hZero ⊢; rw [hZero, add_zero]
    by_cases hR : stkResRetired r (stkResKAct (N := Nat.floor (certMass * (n : ℝ))) q r)
        (ω ⟨stkResKAct (N := Nat.floor (certMass * (n : ℝ))) q r, Nat.lt_succ_of_le hkActLeN⟩)
    · simp only [hR, ↓reduceIte]
    · simp only [hR, ↓reduceIte]
  · intro k pref hkAct hAllNotRet
    unfold stkResPostZProc
    rw [dif_pos hkAct, if_neg (hAllNotRet ⟨k_act, Nat.lt_succ_of_le hkAct⟩)]
    have hSumEq : retiredFrozenPrefProc k_act (stkResFullRetireRule (N := N) r)
        (fun j pj => G j.1 (pj (Fin.last j.1))) k pref =
        G k.1 (pref (Fin.last k.1)) - G k_act (pref ⟨k_act, Nat.lt_succ_of_le hkAct⟩) := by
      unfold retiredFrozenPrefProc
      have hTerm : ∀ i : Fin k.1,
          (if k_act ≤ i.1 ∧
              ¬ ∃ m : Fin (i.1 + 2),
                stkResFullRetireRule (N := N) r ⟨m.1, by have := m.2; have := i.2; have := k.2; omega⟩
                  (restrictPref pref (m := m.1) (by have := m.2; have := i.2; omega)) then
            G (i.1 + 1) (restrictPref pref (m := i.1 + 1) i.2 (Fin.last (i.1 + 1))) -
            G i.1 (restrictPref pref (m := i.1) i.2.le (Fin.last i.1))
          else 0) =
          if k_act ≤ i.1 then
            G (i.1 + 1) (pref ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) - G i.1 (pref ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          else 0 := fun i => by
        have hNoEx : ¬ ∃ m : Fin (i.1 + 2),
            stkResFullRetireRule (N := N) r ⟨m.1, by have := m.2; have := i.2; have := k.2; omega⟩
              (restrictPref pref (m := m.1) (by have := m.2; have := i.2; omega)) := by
          rintro ⟨m, hm⟩
          exact hAllNotRet ⟨m.1, by have := m.2; have := i.2; omega⟩ hm
        by_cases hge : k_act ≤ i.1
        · rw [if_pos ⟨hge, hNoEx⟩, if_pos hge]; rfl
        · rw [if_neg (fun h => hge h.1), if_neg hge]
      simp_rw [hTerm]
      let f : ℕ → ℝ := fun t => if ht : t ≤ k.1 then G t (pref ⟨t, Nat.lt_succ_of_le ht⟩) else 0
      have hRange : (∑ i : Fin k.1, if k_act ≤ i.1 then
            G (i.1 + 1) (pref ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) - G i.1 (pref ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          else 0) = ∑ i ∈ Finset.Ico k_act k.1, (f (i + 1) - f i) := by
        have hEqF : (∑ i : Fin k.1, if k_act ≤ i.1 then
              G (i.1 + 1) (pref ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) - G i.1 (pref ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
            else 0) = ∑ i : Fin k.1, if k_act ≤ i.1 then f (i.1 + 1) - f i.1 else 0 :=
          Finset.sum_congr rfl fun i _ => by dsimp only [f]; rw [dif_pos (Nat.succ_le_of_lt i.2), dif_pos i.2.le]
        rw [hEqF, Fin.sum_univ_eq_sum_range (fun i => if k_act ≤ i then f (i + 1) - f i else 0),
            ← Finset.sum_range_add_sum_Ico _ hkAct]
        have hHead0 : ∑ i ∈ Finset.range k_act, (if k_act ≤ i then f (i + 1) - f i else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => if_neg (not_le.mpr (Finset.mem_range.mp hi))
        rw [hHead0, zero_add]
        exact Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_Ico.mp hi).1
      rw [hRange]
      have hTele := Finset.sum_range_add_sum_Ico (fun i => f (i + 1) - f i) hkAct
      rw [Finset.sum_range_sub f k_act, Finset.sum_range_sub f k.1] at hTele
      have hEq1 : ∑ i ∈ Finset.Ico k_act k.1, (f (i + 1) - f i) = f k.1 - f k_act := by linarith
      rw [hEq1]; dsimp only [f]; rw [dif_pos le_rfl, dif_pos hkAct]; rfl
    rw [hSumEq]; ring
  · intro j hj ω hkActJ
    have hj1N : j + 1 ≤ N := hj
    have hjN : j ≤ N := hj.le
    unfold liftPrefixProc Z stkResPostZProc
    rw [dif_pos hj1N, dif_pos hjN, dif_pos (le_trans hkActJ (Nat.le_succ j)), dif_pos hkActJ]
    dsimp only [pathPrefix, k_act, N]
    by_cases hRetAct : stkResRetired r (stkResKAct (N := Nat.floor (certMass * (n : ℝ))) q r)
        (ω ⟨stkResKAct (N := Nat.floor (certMass * (n : ℝ))) q r, Nat.lt_succ_of_le hkActLeN⟩)
    · simp only [hRetAct, ↓reduceIte, sub_self, not_true_eq_false, false_and]
    · simp only [hRetAct, ↓reduceIte, not_false_eq_true, true_and]
      have hStep := liftPrefixProc_retiredFrozen_step k_act (stkResFullRetireRule (N := N) r)
        (fun t pt => G t.1 (pt (Fin.last t.1))) j hj ω
      unfold liftPrefixProc at hStep
      rw [dif_pos hj1N, dif_pos hjN] at hStep
      have hSubEq :
          (G k_act (ω ⟨k_act, Nat.lt_succ_of_le hkActLeN⟩) +
            retiredFrozenPrefProc k_act (stkResFullRetireRule (N := N) r)
              (fun t pt => G t.1 (pt (Fin.last t.1))) ⟨j + 1, Nat.succ_lt_succ hj⟩
              (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩)) -
          (G k_act (ω ⟨k_act, Nat.lt_succ_of_le hkActLeN⟩) +
            retiredFrozenPrefProc k_act (stkResFullRetireRule (N := N) r)
              (fun t pt => G t.1 (pt (Fin.last t.1))) ⟨j, Nat.lt_succ_of_lt hj⟩
              (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩)) =
          retiredFrozenPrefProc k_act (stkResFullRetireRule (N := N) r)
            (fun t pt => G t.1 (pt (Fin.last t.1))) ⟨j + 1, Nat.succ_lt_succ hj⟩
            (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) -
          retiredFrozenPrefProc k_act (stkResFullRetireRule (N := N) r)
            (fun t pt => G t.1 (pt (Fin.last t.1))) ⟨j, Nat.lt_succ_of_lt hj⟩
            (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) := by ring
      change _ = _
      rw [hSubEq, hStep]
      by_cases hLt : j + 1 < prefixStop (stkResFullRetireRule (N := N) r) ω
      · rw [if_pos ⟨hkActJ, hLt⟩, if_pos hLt]; rfl
      · rw [if_neg (fun h => hLt h.2), if_neg hLt]


/-! #### 4b. Two-Regime Drift, `stkResHExit`/`CreateLin`/`PromoLin`, `vRef` & Barrier Step Bounds -/

/-- Pure algebraic two-regime supermartingale drift inequality for `E_stk` (`P_V = 1`),
    with an explicit `-(conK2Post q) * W_crit / n` spare buffer! -/
theorem stkRes_two_regime_drift_nonpos (q : certScheduleBaseActual.DEMParams)
    {eV oV s1V : ℕ} (hES : eV + s1V ≤ q.Mfac) (hO : oV ≤ q.Mfac)
    {fV vScaleExact gEff ln_n θLogDeriv remF remW nR : ℝ}
    (hnR : 0 < nR) (hfV : 0 ≤ fV) (hvS : 0 ≤ vScaleExact) (hgEff : 0 ≤ gEff)
    (hln : 1 ≤ ln_n) (hθ0 : 0 ≤ θLogDeriv)
    (hRemF : remF ≤ 0.60 * certScheduleBaseActual.c0 * (ln_n / nR) * fV * vScaleExact)
    (hRemW : remW ≤ (conK2Post q / nR) * (gEff * vScaleExact))
    (hRegime :
      20 * (q.Mfac : ℝ) * (conPsiEff + certScheduleBaseActual.uMax + certScheduleBaseActual.Cdir) * ln_n ≤ θLogDeriv ∨
      ((oV : ℝ) + 1) * conPsiEff * gEff ≤ 0.25 * certScheduleBaseActual.c0 * fV) :
    let p := certScheduleBaseActual
    let W := gEff * vScaleExact;
    -(p.c0 * (ln_n / nR) * fV * vScaleExact) +
        (((oV : ℝ) * conPsiEff * ln_n / nR)
          - 2 * θLogDeriv / nR
          - (2 * conK2Post q - 2 * (s1V : ℝ) * p.Cdir) / nR
          + 2 * ((eV : ℝ) * conCstatePost q * p.uMax + (s1V : ℝ) * p.Cdir) / nR) * W +
        remF + remW ≤ 0 := by
  intro p W
  have hW0 : 0 ≤ W := mul_nonneg hgEff hvS
  have hc0 : 0 < p.c0 := p.c0_pos
  have huPos : 0 < p.uMax := lt_of_lt_of_le zero_lt_one p.huMax_ge1
  have hCPos : 0 < p.Cdir := p.Cdir_pos
  have hCstPos : 0 < conCstatePost q := conCstatePost_pos q
  have hMfac1 : (1 : ℝ) ≤ (q.Mfac : ℝ) := by have := q.Mfac_ge_66; exact_mod_cast (by omega : 1 ≤ q.Mfac)
  have hES_R : (eV : ℝ) + (s1V : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast hES
  have hO_R : (oV : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast hO
  have hK2Spare : -(2 * conK2Post q - 2 * (s1V : ℝ) * p.Cdir) +
      2 * ((eV : ℝ) * conCstatePost q * p.uMax + (s1V : ℝ) * p.Cdir) + conK2Post q ≤ 0 := by
    unfold conK2Post
    have h1 : (eV : ℝ) ≤ (q.Mfac : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s1V]
    have h2 : (s1V : ℝ) ≤ (q.Mfac : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) eV]
    nlinarith [mul_pos hCstPos huPos]
  have hK2Div : (-(2 * conK2Post q - 2 * (s1V : ℝ) * p.Cdir) / nR +
      2 * ((eV : ℝ) * conCstatePost q * p.uMax + (s1V : ℝ) * p.Cdir) / nR + conK2Post q / nR) * W ≤ 0 := by
    have hEq : -(2 * conK2Post q - 2 * (s1V : ℝ) * p.Cdir) / nR +
        2 * ((eV : ℝ) * conCstatePost q * p.uMax + (s1V : ℝ) * p.Cdir) / nR + conK2Post q / nR =
        (-(2 * conK2Post q - 2 * (s1V : ℝ) * p.Cdir) +
          2 * ((eV : ℝ) * conCstatePost q * p.uMax + (s1V : ℝ) * p.Cdir) + conK2Post q) / nR := by ring
    rw [hEq]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hK2Spare hnR.le) hW0
  rcases hRegime with hSmall | hBulk
  · have hCrush : ((oV : ℝ) * conPsiEff * ln_n / nR - 2 * θLogDeriv / nR) * W ≤ 0 := by
      have hNum : (oV : ℝ) * conPsiEff * ln_n - 2 * θLogDeriv ≤ 0 := by
        have hPsi : 0 ≤ conPsiEff := by linarith [conPsiEff_ge_two]
        have h1 : (oV : ℝ) * conPsiEff ≤ (q.Mfac : ℝ) * (conPsiEff + p.uMax + p.Cdir) := by nlinarith
        have h2 : (oV : ℝ) * conPsiEff * ln_n ≤ (q.Mfac : ℝ) * (conPsiEff + p.uMax + p.Cdir) * ln_n :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
        nlinarith
      have hEq : (oV : ℝ) * conPsiEff * ln_n / nR - 2 * θLogDeriv / nR =
          ((oV : ℝ) * conPsiEff * ln_n - 2 * θLogDeriv) / nR := by ring
      rw [hEq]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hNum hnR.le) hW0
    have hBuf : 0 ≤ 0.40 * p.c0 * (ln_n / nR) * fV * vScaleExact := by positivity
    have hAlg : -(p.c0 * (ln_n / nR) * fV * vScaleExact) +
        (((oV : ℝ) * conPsiEff * ln_n / nR) - 2 * θLogDeriv / nR
          - (2 * conK2Post q - 2 * (s1V : ℝ) * p.Cdir) / nR
          + 2 * ((eV : ℝ) * conCstatePost q * p.uMax + (s1V : ℝ) * p.Cdir) / nR) * W +
        remF + remW =
        (remF - 0.60 * p.c0 * (ln_n / nR) * fV * vScaleExact) - 0.40 * p.c0 * (ln_n / nR) * fV * vScaleExact +
        ((oV : ℝ) * conPsiEff * ln_n / nR - 2 * θLogDeriv / nR) * W +
        (-(2 * conK2Post q - 2 * (s1V : ℝ) * p.Cdir) / nR +
          2 * ((eV : ℝ) * conCstatePost q * p.uMax + (s1V : ℝ) * p.Cdir) / nR + conK2Post q / nR) * W +
        (remW - (conK2Post q / nR) * W) := by ring
    have hRemW' : remW ≤ (conK2Post q / nR) * W := hRemW
    linarith only [hAlg, hRemF, hBuf, hCrush, hK2Div, hRemW']
  · have hThetaNeg : -(2 * θLogDeriv / nR) * W ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by have : 0 ≤ 2 * θLogDeriv / nR := (by positivity); linarith) hW0
    have hPsiPos : 0 ≤ conPsiEff := by linarith [conPsiEff_ge_two]
    have hExitLe : ((oV : ℝ) * conPsiEff * ln_n / nR) * W ≤
        0.25 * p.c0 * (ln_n / nR) * fV * vScaleExact := by
      have h1 : (oV : ℝ) * conPsiEff * gEff ≤ ((oV : ℝ) + 1) * conPsiEff * gEff := by nlinarith
      have h2 : (oV : ℝ) * conPsiEff * gEff ≤ 0.25 * p.c0 * fV := le_trans h1 hBulk
      have hLn0 : 0 ≤ ln_n := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (div_nonneg hLn0 hnR.le) hvS)
      have hEqL : ((oV : ℝ) * conPsiEff * ln_n / nR) * W =
          ((oV : ℝ) * conPsiEff * gEff) * ((ln_n / nR) * vScaleExact) := by dsimp only [W]; ring
      have hEqR : 0.25 * p.c0 * (ln_n / nR) * fV * vScaleExact =
          (0.25 * p.c0 * fV) * ((ln_n / nR) * vScaleExact) := by ring
      rw [hEqL, hEqR]; exact h3
    have hBuf : 0 ≤ 0.15 * p.c0 * (ln_n / nR) * fV * vScaleExact := by positivity
    have hAlg : -(p.c0 * (ln_n / nR) * fV * vScaleExact) +
        (((oV : ℝ) * conPsiEff * ln_n / nR) - 2 * θLogDeriv / nR
          - (2 * conK2Post q - 2 * (s1V : ℝ) * p.Cdir) / nR
          + 2 * ((eV : ℝ) * conCstatePost q * p.uMax + (s1V : ℝ) * p.Cdir) / nR) * W +
        remF + remW =
        (remF - 0.60 * p.c0 * (ln_n / nR) * fV * vScaleExact) - 0.15 * p.c0 * (ln_n / nR) * fV * vScaleExact +
        (((oV : ℝ) * conPsiEff * ln_n / nR) * W - 0.25 * p.c0 * (ln_n / nR) * fV * vScaleExact) +
        -(2 * θLogDeriv / nR) * W +
        (-(2 * conK2Post q - 2 * (s1V : ℝ) * p.Cdir) / nR +
          2 * ((eV : ℝ) * conCstatePost q * p.uMax + (s1V : ℝ) * p.Cdir) / nR + conK2Post q / nR) * W +
        (remW - (conK2Post q / nR) * W) := by ring
    have hRemW' : remW ≤ (conK2Post q / nR) * W := hRemW
    linarith only [hAlg, hRemF, hBuf, hExitLe, hThetaNeg, hK2Div, hRemW']

/-- Exact per-`r` open-site exit rate `h_exit(r; j) = ∑_{nonRootOpen} (H_low_max + barAlphaRate + ∑_d r_{i,d})`. -/
noncomputable def stkResHExit {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro D₀ M_stk : ℕ} (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (j : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  ∑ i ∈ r.template.nonRootOpenSlots,
    let c := band3RegionResCell (r.template.region i)
    (concreteHLowMax p.C0 p.uMax p.eta1 n j +
     concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
       certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ)) +
     ∑ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d))

/-- Exact per-`r` creation linear rate sum `∑_{nonRootPlaced} u_i / (n * ρ_i)`. -/
noncomputable def stkResCreateLin {n M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (j : ℕ) : ℝ :=
  ∑ i ∈ r.template.nonRootPlacedSlots,
    let c := band3RegionResCell (r.template.region i)
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
      (certStageOfStep n j) c / ((n : ℝ) * concreteRhoCell n j c)

/-- Exact per-`r` Band-1 promotion linear rate sum `∑_{nonRootOpen, σ=1} r_{i,d} * (β₀ / β₁)`. -/
noncomputable def stkResPromoLin {n M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (j : ℕ) : ℝ :=
  ∑ i ∈ r.template.nonRootOpenSlots,
    let c := band3RegionResCell (r.template.region i)
    ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
      band1BlockTargetRate M_dir n j d.1 (c.band1Band d) *
        (band1Beta0Step M_dir n j d.1 (c.band1Band d) / concreteBeta1Cell M_dir n j c d)

lemma stkResHExit_bounds {n M_dir RB2 m_micro D₀ M_stk j : ℕ} (hn3 : 3 ≤ n)
    (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hjN : j ≤ Nat.floor (certMass * (n : ℝ)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) :
    0 ≤ stkResHExit (by omega) M_dir RB2 r j ∧
    stkResHExit (by omega) M_dir RB2 r j ≤
      (r.template.nonRootOpenSlots.card : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) := by
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  unfold stkResHExit
  constructor
  · refine Finset.sum_nonneg fun i _ => add_nonneg (add_nonneg ?_ ?_) (Finset.sum_nonneg fun d _ => band1BlockTargetRate_nonneg _ _ _ _ _)
    · unfold concreteHLowMax
      have := certScheduleBaseActual.C0_pos; have := certScheduleBaseActual.huMax_ge1; have := certScheduleBaseActual.eta1_pos
      positivity
    · exact mul_nonneg (concreteAlphaDiscDerivBarGen_nonneg _ _ _ _ _ _ _ _ _ _) (by positivity)
  · calc _ ≤ ∑ _i ∈ r.template.nonRootOpenSlots, conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          set c := band3RegionResCell (r.template.region i)
          have hA := concreteCellAlphaBarGen_le_const hn3 certScheduleBaseActual.R0 M_dir RB2 hjN c
          have hB : ∑ d : PaperBand1DirIdx certScheduleBaseActual.R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d) ≤
              (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * certScheduleBaseActual.Cdir / (n : ℝ) := by
            calc _ ≤ ∑ _d : PaperBand1DirIdx certScheduleBaseActual.R0, certScheduleBaseActual.Cdir / (n : ℝ) :=
                  Finset.sum_le_sum fun d _ => band1BlockTargetRate_le_Cdir_div_n hn hM hDiv80k hMSize hnSize hjN d _
              _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
          have hBLog : (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * certScheduleBaseActual.Cdir / (n : ℝ) ≤
              (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * certScheduleBaseActual.Cdir * (Real.log (n : ℝ) / (n : ℝ)) := by
            have hC0 : 0 ≤ (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * certScheduleBaseActual.Cdir := by
              have := certScheduleBaseActual.Cdir_pos; positivity
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith) hnPos.le
          have hAMul := mul_le_mul_of_nonneg_right hA (show 0 ≤ Real.log (n : ℝ) / (n : ℝ) by positivity)
          unfold concreteHLowMax conPsiEff
          have h2NN : 0 ≤ 2 * (Real.log (n : ℝ) / (n : ℝ)) := by positivity
          linarith [show 20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 * Real.log (n : ℝ) / (n : ℝ) =
            (20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1) * (Real.log (n : ℝ) / (n : ℝ)) by ring]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

set_option maxHeartbeats 1600000 in
/-- **POST-ACTIVATION TWO-REGIME DICHOTOMY FOR `StkResIdx` (`stkRes_postGV_two_regime_dichotomy`)**:
    Exact `E_stk` counterpart of `conRes_postGV_two_regime_dichotomy` (with `P_V = 1`, where
    `stkCV q n r.pathLen * egloEClock p n j` cancels identically on both sides in the bulk regime,
    and `L_n^{-3 M_fac} * (ln n)^{M_fac} = L_n^{-M_fac} → 0` crushes the bulk constant)! -/
theorem stkRes_postGV_two_regime_dichotomy (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (M_dir : ℕ) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ)) :
    ∃ N_reg : ℕ, 3 ≤ N_reg ∧ ∀ (n : ℕ), N_reg ≤ n →
      ∀ {m_micro D₀ j : ℕ}
        (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk),
        let N := Nat.floor (certMass * (n : ℝ))
        stkResKAct (N := N) q r < j → j < N →
        (∀ i ∈ r.template.nonRootPlacedSlots,
          paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) →
        (∀ i ∈ r.template.nonRootPlacedSlots, 0 < concreteRhoCell n j (band3RegionResCell (r.template.region i))) ∧
        (∀ i ∈ r.template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0,
          r.template.sig i d = true → 0 < concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) ∧
        ∃ θLogDeriv : ℝ, 0 ≤ θLogDeriv ∧
          Real.exp (θLogDeriv / (n : ℝ)) *
            ((∏ i ∈ r.template.nonRootPlacedSlots,
                localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i)))) *
             (∏ i ∈ r.template.nonRootOpenSlots,
                ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
                  localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d))) ≤
            ((∏ i ∈ r.template.nonRootPlacedSlots,
                localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i)))) *
             (∏ i ∈ r.template.nonRootOpenSlots,
                ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
                  localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d))) ∧
          (20 * (q.Mfac : ℝ) * (conPsiEff + certScheduleBaseActual.uMax + certScheduleBaseActual.Cdir) * Real.log (n : ℝ) ≤ θLogDeriv ∨
           ((r.template.nonRootOpenSlots.card : ℝ) + 1) * conPsiEff * (conBeta0Inv * stkResPostGV q r j) ≤
             0.25 * certScheduleBaseActual.c0 * stkResFV q n r.pathLen j) := by
  let p := certScheduleBaseActual
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  set C_bulk : ℝ := ((q.Mfac : ℝ) + 1) * conPsiEff * conBeta0Inv *
      Real.exp (2 * conK2Post q) * (3 * Real.exp (conK1Post q)) ^ q.Mfac / (0.25 * p.c0)
  have hLogNeed : ∃ N1 : ℕ, 3 ≤ N1 ∧ ∀ n ≥ N1,
      max (max 40000 (Real.exp (10 / (0.45 * certEpsDir)))) (C_bulk ^ 2 + 1) ≤ Real.log (n : ℝ) := by
    rcases exists_N_const_le_log_pow (max (max 40000 (Real.exp (10 / (0.45 * certEpsDir)))) (C_bulk ^ 2 + 1)) 1 with ⟨N1, hN1, h⟩
    exact ⟨N1, hN1, fun n hn => by simpa only [pow_one] using h n hn⟩
  have hN_lin : ∃ N2 : ℕ, 3 ≤ N2 ∧ ∀ n ≥ N2, 2 * (p.uMax + 1) * Real.log (n : ℝ) ≤ (n : ℝ) := by
    have hR : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun x => by simp
    have hT : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      hR.comp tendsto_natCast_atTop_atTop
    have hEps : 0 < 1 / (2 * (p.uMax + 1)) := by have := p.huMax_ge1; positivity
    rcases Metric.tendsto_atTop.mp hT _ hEps with ⟨Na, hNa⟩
    refine ⟨max 3 Na, le_max_left _ _, fun n hn => ?_⟩
    have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hD := hNa n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) hnPos.le)] at hD
    have h1 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / (2 * (p.uMax + 1)) := hD.le
    rw [div_le_div_iff₀ hnPos (by have := p.huMax_ge1; positivity)] at h1; linarith
  rcases hLogNeed with ⟨N1, hN1, hLog1⟩
  rcases hN_lin with ⟨N2, hN2, hLin2⟩
  let N_size : ℕ := max (2 * certMassDen)
    (max (Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)))
         (Nat.ceil (8 * (p.uMax + 1) / (0.225 * certEpsDir))))
  refine ⟨max (max N1 N2) N_size, le_trans hN1 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro n hnGe m_micro D₀ j r N hkActLt hjN hPlLive
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnGe
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnGe
  have hnS : N_size ≤ n := le_trans (le_max_right _ _) hnGe
  have hn3 : 3 ≤ n := le_trans hN1 hn1
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLogGe40k : (40000 : ℝ) ≤ Real.log (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hLog1 n hn1)
  have hLogGeExp : Real.exp (10 / (0.45 * certEpsDir)) ≤ Real.log (n : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hLog1 n hn1)
  have hLogGeBulk : C_bulk ^ 2 + 1 ≤ Real.log (n : ℝ) :=
    le_trans (le_max_right _ _) (hLog1 n hn1)
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hLPos : 0 < egloL n := egloL_pos (by omega)
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  have hnDen : 2 * certMassDen ≤ n := le_trans (le_max_left _ _) hnS
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have hDenPos : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir := by positivity
    have h1 := Nat.le_ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir))
    have h2 : (Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnS)
    have := (div_le_iff₀ hDenPos).mp (le_trans h1 h2); linarith
  have hSmall8 : 8 * (p.uMax + 1) ≤ (0.225 * certEpsDir) * (n : ℝ) := by
    have hDenPos : (0 : ℝ) < 0.225 * certEpsDir := by positivity
    have h1 := Nat.le_ceil (8 * (p.uMax + 1) / (0.225 * certEpsDir))
    have h2 : (Nat.ceil (8 * (p.uMax + 1) / (0.225 * certEpsDir)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnS)
    have := (div_le_iff₀ hDenPos).mp (le_trans h1 h2); linarith
  have hLinStep : 2 * (p.uMax + 1) * Real.log (n : ℝ) ≤ (n : ℝ) := hLin2 n hn2
  -- Step 1: `k₀ < j` whenever `nonRootPlacedSlots` nonempty (and `0 < j` always since `stkResKAct < j`):
  have hk0LtJ : ∀ i ∈ r.template.nonRootPlacedSlots,
      paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)) < j := fun i hi => by
    have hEntLeK0 : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)) ≤ stkResK0 r :=
      Finset.le_sup (f := fun i' => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i'))) hi
    have hk0LeAct : stkResK0 r ≤ stkResKAct (N := N) q r := by
      unfold stkResKAct
      split_ifs with h0
      · exact h0.1.le
      · dsimp only
        split_ifs with hNE
        · have hM := (Finset.mem_filter.mp (Finset.min'_mem _ hNE)).2.1; omega
        · unfold stkResK0
          refine Finset.sup_le fun i' hi' => ?_
          exact paperRefinedCellEntryTick_le_N (by unfold certMassDen at hnDen ⊢; omega) (hPlLive i' hi')
    omega
  have hRhoPos : ∀ i ∈ r.template.nonRootPlacedSlots, 0 < concreteRhoCell n j (band3RegionResCell (r.template.region i)) :=
    fun i hi => (concreteRhoCell_step_props hnDen hLogGe40k hjN _ (hPlLive i hi)).2.2.1 (hk0LtJ i hi)
  have hLogBig16 : max 16 (Real.exp (10 / (0.45 * certEpsDir))) ≤ Real.log (n : ℝ) :=
    max_le (by linarith) hLogGeExp
  have hjPos : 0 < j := by omega
  have hBetaPos : ∀ i ∈ r.template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx p.R0,
      r.template.sig i d = true → 0 < concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d :=
    fun i _ d _ => (band1Beta1_step_props q hn hM hDiv80k hMSize hnSize hLogBig16 hSmall8 hLinStep hjN _ d).1 hjPos
  refine ⟨hRhoPos, hBetaPos, ?_⟩
  -- Step 2: Per-slot `localAmp (conK1Post q)` monotonicity & logarithmic derivative lower bound!
  have hRhoStep : ∀ i ∈ r.template.nonRootPlacedSlots,
      localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i))) ≤
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))) := fun i hi => by
    unfold localAmp
    apply Real.exp_le_exp.mpr
    refine mul_le_mul_of_nonneg_left (min_le_min_right _ ?_) (mul_nonneg (conK1Post_pos q).le hLogPos.le)
    linarith [(concreteRhoCell_step_props hnDen hLogGe40k hjN _ (hPlLive i hi)).2.1.1]
  have hBetaStep : ∀ i ∈ r.template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx p.R0,
      localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) ≤
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d) :=
    fun i _ d => (band1Beta1_step_props q hn hM hDiv80k hMSize hnSize hLogBig16 hSmall8 hLinStep hjN _ d).2.2.1
  set thresh : ℝ := 1 / (2 * Real.log (n : ℝ))
  set θ_big : ℝ := 20 * (q.Mfac : ℝ) * (conPsiEff + p.uMax + p.Cdir) * Real.log (n : ℝ)
  have hK1MulGe : θ_big ≤ conK1Post q * Real.log (n : ℝ) * min p.uMin (0.005 * p.epsDir) := by
    unfold conK1Post
    have hDenPos : 0 < min p.uMin (0.005 * p.epsDir) := lt_min p.huMin_pos (by linarith [p.hepsDir_pos])
    have hCancel : 20 * (q.Mfac : ℝ) * (conPsiEff + p.uMax + p.Cdir) / min p.uMin (0.005 * p.epsDir) *
        Real.log (n : ℝ) * min p.uMin (0.005 * p.epsDir) = θ_big := by
      dsimp only [θ_big]; field_simp [hDenPos.ne'] <;> ring
    linarith
  by_cases hSmallP : ∃ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i)) < thresh
  · rcases hSmallP with ⟨i₀, hi₀, hLt⟩
    set c₀ := band3RegionResCell (r.template.region i₀)
    have hProps := concreteRhoCell_step_props hnDen hLogGe40k hjN c₀ (hPlLive i₀ hi₀)
    have hGrow := (hProps.2.2.2 (hk0LtJ i₀ hi₀).le hLt).2
    have hNextLt : concreteRhoCell n (j + 1) c₀ < 1 / Real.log (n : ℝ) := by
      have hHalf : p.uMax / (n : ℝ) ≤ 1 / (2 * Real.log (n : ℝ)) := by
        rw [div_le_div_iff₀ hnPos (by positivity)]; linarith
      have h2 : 1 / (2 * Real.log (n : ℝ)) + 1 / (2 * Real.log (n : ℝ)) = 1 / Real.log (n : ℝ) := by
        field_simp [hLogPos.ne'] <;> ring
      linarith [hProps.2.1.2]
    have hP0 : Real.exp (θ_big / (n : ℝ)) *
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j c₀) ≤
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n (j + 1) c₀) := by
      unfold localAmp
      have hLt1 : concreteRhoCell n j c₀ ≤ 1 / Real.log (n : ℝ) := by
        have : 1 / (2 * Real.log (n : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hLogPos]; linarith
        linarith
      rw [min_eq_left hLt1, min_eq_left hNextLt.le, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hDiffGe : min p.uMin (0.005 * p.epsDir) / (n : ℝ) ≤ concreteRhoCell n (j + 1) c₀ - concreteRhoCell n j c₀ :=
        le_trans (div_le_div_of_nonneg_right (min_le_left _ _) hnPos.le) hGrow
      have hM := mul_le_mul_of_nonneg_left hDiffGe (mul_nonneg (conK1Post_pos q).le hLogPos.le)
      have hT : θ_big / (n : ℝ) ≤ conK1Post q * Real.log (n : ℝ) * (min p.uMin (0.005 * p.epsDir) / (n : ℝ)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hK1MulGe hnPos.le
      linarith
    refine ⟨θ_big, by dsimp only [θ_big]; have := conPsiEff_ge_two; have := p.huMax_ge1; have := p.Cdir_pos; positivity, ?_, Or.inl le_rfl⟩
    have hPProd : Real.exp (θ_big / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i)))) ≤
        ∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))) := by
      rw [← Finset.mul_prod_erase _ _ hi₀, ← Finset.mul_prod_erase _ _ hi₀, ← mul_assoc]
      exact mul_le_mul hP0 (Finset.prod_le_prod₀ (fun _ _ => (localAmp_pos _ _ _).le) (fun i hi => hRhoStep i (Finset.mem_of_mem_erase hi)))
        (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le) (localAmp_pos _ _ _).le
    have hBProd : (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d)) ≤
        ∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d) :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le) fun i hi =>
        Finset.prod_le_prod₀ (fun _ _ => (localAmp_pos _ _ _).le) fun d _ => hBetaStep i hi d
    rw [← mul_assoc]
    exact mul_le_mul hPProd hBProd (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
      (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
  · push Not at hSmallP
    by_cases hSmallB : ∃ i ∈ r.template.nonRootOpenSlots, ∃ d : PaperBand1DirIdx p.R0,
        r.template.sig i d = true ∧ concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d < thresh
    · rcases hSmallB with ⟨i₀, hi₀, d₀, hd₀, hLt⟩
      set c₀ := band3RegionResCell (r.template.region i₀)
      have hProps := (band1Beta1_step_props q hn hM hDiv80k hMSize hnSize hLogBig16 hSmall8 hLinStep hjN c₀ d₀).2.2.2.2 hLt
      have hB0 : Real.exp (θ_big / (n : ℝ)) *
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c₀ d₀) ≤
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n (j + 1) c₀ d₀) := by
        unfold localAmp
        have hLt1 : concreteBeta1Cell M_dir n j c₀ d₀ ≤ 1 / Real.log (n : ℝ) := by
          have : 1 / (2 * Real.log (n : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hLogPos]; linarith
          linarith
        rw [min_eq_left hLt1, min_eq_left hProps.2.le, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hDiffGe : min p.uMin (0.005 * p.epsDir) / (n : ℝ) ≤
            concreteBeta1Cell M_dir n (j + 1) c₀ d₀ - concreteBeta1Cell M_dir n j c₀ d₀ :=
          le_trans (div_le_div_of_nonneg_right (min_le_right _ _) hnPos.le) hProps.1
        have hM := mul_le_mul_of_nonneg_left hDiffGe (mul_nonneg (conK1Post_pos q).le hLogPos.le)
        have hT : θ_big / (n : ℝ) ≤ conK1Post q * Real.log (n : ℝ) * (min p.uMin (0.005 * p.epsDir) / (n : ℝ)) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hK1MulGe hnPos.le
        linarith
      refine ⟨θ_big, by dsimp only [θ_big]; have := conPsiEff_ge_two; have := p.huMax_ge1; have := p.Cdir_pos; positivity, ?_, Or.inl le_rfl⟩
      have hd0Mem : d₀ ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i₀ d = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀⟩
      have hBIn : Real.exp (θ_big / (n : ℝ)) *
          (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i₀ d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i₀)) d)) ≤
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i₀ d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i₀)) d) := by
        rw [← Finset.mul_prod_erase _ _ hd0Mem, ← Finset.mul_prod_erase _ _ hd0Mem, ← mul_assoc]
        exact mul_le_mul hB0 (Finset.prod_le_prod₀ (fun _ _ => (localAmp_pos _ _ _).le)
          (fun d _ => hBetaStep i₀ hi₀ d))
          (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le) (localAmp_pos _ _ _).le
      have hBProd : Real.exp (θ_big / (n : ℝ)) *
          (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d)) ≤
          ∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d) := by
        rw [← Finset.mul_prod_erase _ _ hi₀, ← Finset.mul_prod_erase _ _ hi₀, ← mul_assoc]
        exact mul_le_mul hBIn (Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
          (fun i hi => Finset.prod_le_prod₀ (fun _ _ => (localAmp_pos _ _ _).le)
            (fun d _ => hBetaStep i (Finset.mem_of_mem_erase hi) d)))
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
          (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
      have hPProd : (∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i)))) ≤
          ∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))) :=
        Finset.prod_le_prod₀ (fun _ _ => (localAmp_pos _ _ _).le) (fun i hi => hRhoStep i hi)
      calc Real.exp (θ_big / (n : ℝ)) * ((∏ i ∈ r.template.nonRootPlacedSlots, _) * (∏ i ∈ r.template.nonRootOpenSlots, _))
          = (∏ i ∈ r.template.nonRootPlacedSlots, _) * (Real.exp (θ_big / (n : ℝ)) * (∏ i ∈ r.template.nonRootOpenSlots, _)) := by ring
        _ ≤ _ := mul_le_mul hPProd hBProd (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le))
            (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
    · -- **BULK REGIME**: every `ρ_i ≥ 1 / (2 * ln n)` and every `β₁ ≥ 1 / (2 * ln n)`!
      push Not at hSmallB
      refine ⟨0, le_rfl, ?_, Or.inr ?_⟩
      · rw [zero_div, Real.exp_zero, one_mul]
        exact mul_le_mul
          (Finset.prod_le_prod₀ (fun _ _ => (localAmp_pos _ _ _).le) fun i hi => hRhoStep i hi)
          (Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le) fun i hi =>
            Finset.prod_le_prod₀ (fun _ _ => (localAmp_pos _ _ _).le) fun d _ => hBetaStep i hi d)
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
          (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le)
      · have hTkLe2 : (j : ℝ) / (n : ℝ) ≤ 2 := by
          have h1 : (j : ℝ) ≤ certMass * (n : ℝ) := le_trans (Nat.cast_le.mpr hjN.le) (Nat.floor_le (by unfold certMass; positivity))
          rw [div_le_iff₀ hnPos]; nlinarith [show certMass ≤ 2 by unfold certMass; norm_num]
        have hExpK2 : Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) ≤ Real.exp (2 * conK2Post q) :=
          Real.exp_le_exp.mpr (by nlinarith [conK2Post_pos q])
        have hFacLe : r.template.nonRootPlacedSlots.card + r.template.nonRootState1Count ≤ q.Mfac := by
          have hPlLe : r.template.nonRootPlacedSlots.card ≤ p.Mstk := by
            rw [Band3PathTemplateRes.nonRootPlacedSlots_eq_placedSlots]
            exact le_trans r.template.placedSlots_card_le r.len.2
          have hS1Le : r.template.nonRootState1Count ≤ (2 * p.Mstk + 1) * q.D := by
            unfold Band3PathTemplateRes.nonRootState1Count
            calc _ ≤ ∑ _i ∈ r.template.nonRootOpenSlots, q.D := Finset.sum_le_sum fun _ _ => le_trans (Finset.card_le_univ _) hQD
              _ = r.template.nonRootOpenSlots.card * q.D := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ (2 * p.Mstk + 1) * q.D := Nat.mul_le_mul_right q.D
                  (le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; have := r.len.2; dsimp only [p] at this ⊢; omega))
          unfold ScheduleBase.DEMParams.Mfac
          have hM : (2 * q.D + 1) * (p.Mstk + 2) = (2 * p.Mstk + 1) * q.D + (3 * q.D + p.Mstk + 2) := by ring
          dsimp only [p] at *; omega
        have hOpLe : r.template.nonRootOpenSlots.card ≤ q.Mfac := by
          have h1 : r.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
            le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; have := r.len.2; dsimp only [p] at this ⊢; omega)
          unfold ScheduleBase.DEMParams.Mfac
          have hD1 : 1 ≤ q.D := q.hD_pos
          have hM : 2 * p.Mstk + 1 ≤ (2 * q.D + 1) * (p.Mstk + 2) := by nlinarith
          dsimp only [p] at *; omega
        have hPFac : (∏ i ∈ r.template.nonRootPlacedSlots,
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i))) *
                (1 + 1 / concreteRhoCell n j (band3RegionResCell (r.template.region i)))) ≤
            ((3 * Real.exp (conK1Post q)) * Real.log (n : ℝ)) ^ r.template.nonRootPlacedSlots.card := by
          rw [← Finset.prod_const]
          refine Finset.prod_le_prod₀ (fun i hi => mul_nonneg (localAmp_pos _ _ _).le (by have := hRhoPos i hi; positivity)) fun i hi => ?_
          have hLoc := (localAmp_bounds (conK1Post_pos q).le hLogPos (hRhoPos i hi).le).2
          have hInv : 1 / concreteRhoCell n j (band3RegionResCell (r.template.region i)) ≤ 2 * Real.log (n : ℝ) := by
            have := hSmallP i hi; dsimp only [thresh] at this
            rw [div_le_iff₀ (hRhoPos i hi)]; rw [div_le_iff₀ (by positivity)] at this; linarith
          have h1 : 1 + 1 / concreteRhoCell n j (band3RegionResCell (r.template.region i)) ≤ 3 * Real.log (n : ℝ) := by linarith
          have := mul_le_mul hLoc h1 (by have := hRhoPos i hi; positivity) (Real.exp_pos _).le; linarith
        have hBFac : (∏ i ∈ r.template.nonRootOpenSlots,
              ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
                localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) *
                  (1 + 1 / concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d)) ≤
            ((3 * Real.exp (conK1Post q)) * Real.log (n : ℝ)) ^ r.template.nonRootState1Count := by
          unfold Band3PathTemplateRes.nonRootState1Count
          rw [stk_pow_sum]
          refine Finset.prod_le_prod₀ (fun i hi => Finset.prod_nonneg fun d hd =>
              mul_nonneg (localAmp_pos _ _ _).le (by have := hBetaPos i hi d (Finset.mem_filter.mp hd).2; positivity)) fun i hi => ?_
          rw [← Finset.prod_const]
          refine Finset.prod_le_prod₀ (fun d hd => mul_nonneg (localAmp_pos _ _ _).le (by have := hBetaPos i hi d (Finset.mem_filter.mp hd).2; positivity)) fun d hd => ?_
          have hdT := (Finset.mem_filter.mp hd).2
          have hLoc := (localAmp_bounds (conK1Post_pos q).le hLogPos (hBetaPos i hi d hdT).le).2
          have hInv : 1 / concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d ≤ 2 * Real.log (n : ℝ) := by
            have := hSmallB i hi d hdT; dsimp only [thresh] at this
            rw [div_le_iff₀ (hBetaPos i hi d hdT)]; rw [div_le_iff₀ (by positivity)] at this; linarith
          have h1 : 1 + 1 / concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d ≤ 3 * Real.log (n : ℝ) := by linarith
          have := mul_le_mul hLoc h1 (by have := hBetaPos i hi d hdT; positivity) (Real.exp_pos _).le; linarith
        have hLogPowCancel : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (Real.log (n : ℝ)) ^ q.Mfac ≤ 1 / egloL n := by
          have hSq : (egloL n) ^ 2 = Real.log (n : ℝ) := egloL_sq_eq_log (by omega)
          have hPow : (Real.log (n : ℝ)) ^ q.Mfac = (egloL n) ^ (2 * q.Mfac) := by rw [← hSq, pow_mul]
          rw [hPow, ← Real.rpow_natCast (egloL n) (2 * q.Mfac), ← Real.rpow_add hLPos]
          have hExpEq : -(3 * (q.Mfac : ℝ)) + ((2 * q.Mfac : ℕ) : ℝ) = -(q.Mfac : ℝ) := by push_cast; ring
          rw [hExpEq, Real.rpow_neg hLPos.le, ← one_div]
          have hM1 : (1 : ℝ) ≤ (q.Mfac : ℝ) := by have := q.Mfac_ge_66; exact_mod_cast (by omega : 1 ≤ q.Mfac)
          exact one_div_le_one_div_of_le hLPos (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hLGe1 hM1)
        have hCbulkDiv : C_bulk * (1 / egloL n) ≤ 1 := by
          have hC0 : 0 ≤ C_bulk := by dsimp [C_bulk]; have := conPsiEff_ge_two; have := conBeta0Inv_pos; have := p.c0_pos; positivity
          have hCLeL : C_bulk ≤ egloL n := by
            have hSq : (egloL n) ^ 2 = Real.log (n : ℝ) := egloL_sq_eq_log (by omega)
            nlinarith [sq_nonneg (egloL n - C_bulk)]
          rw [mul_one_div, div_le_one hLPos]; exact hCLeL
        have hBase1 : 1 ≤ (3 * Real.exp (conK1Post q)) * Real.log (n : ℝ) := by
          have := Real.one_le_exp (conK1Post_pos q).le; nlinarith
        have hProdCombined :
            ((3 * Real.exp (conK1Post q)) * Real.log (n : ℝ)) ^ r.template.nonRootPlacedSlots.card *
            ((3 * Real.exp (conK1Post q)) * Real.log (n : ℝ)) ^ r.template.nonRootState1Count ≤
            (3 * Real.exp (conK1Post q)) ^ q.Mfac * (Real.log (n : ℝ)) ^ q.Mfac := by
          rw [← pow_add, ← mul_pow]; exact pow_le_pow_right₀ hBase1 hFacLe
        have hFVPos : 0 < stkResFV q n r.pathLen j := mul_pos (stkCV_pos q (n := n) (by omega) r.pathLen) (egloEClock_pos p n j)
        have hGVLe : stkResPostGV q r j ≤
            Real.exp (2 * conK2Post q) * (3 * Real.exp (conK1Post q)) ^ q.Mfac *
              (1 / egloL n) * stkResFV q n r.pathLen j := by
          unfold stkResPostGV stkResFV
          have h1 := mul_le_mul hPFac hBFac
            (Finset.prod_nonneg fun i hi => Finset.prod_nonneg fun d hd =>
              mul_nonneg (localAmp_pos _ _ _).le (by have := hBetaPos i hi d (Finset.mem_filter.mp hd).2; positivity))
            (by positivity)
          have h2 := le_trans h1 hProdCombined
          have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hExpK2
              (mul_nonneg (mul_nonneg (stkCV_pos q (n := n) (by omega) r.pathLen).le (egloEClock_pos p n j).le)
                (Real.rpow_pos_of_pos hLPos (-(3 * (q.Mfac : ℝ)))).le))
            h2 (mul_nonneg (Finset.prod_nonneg fun i hi => mul_nonneg (localAmp_pos _ _ _).le (by have := hRhoPos i hi; positivity))
              (Finset.prod_nonneg fun i hi => Finset.prod_nonneg fun d hd =>
                mul_nonneg (localAmp_pos _ _ _).le (by have := hBetaPos i hi d (Finset.mem_filter.mp hd).2; positivity)))
            (mul_nonneg (mul_nonneg (mul_nonneg (stkCV_pos q (n := n) (by omega) r.pathLen).le (egloEClock_pos p n j).le)
              (Real.rpow_pos_of_pos hLPos (-(3 * (q.Mfac : ℝ)))).le) (Real.exp_pos _).le)
          calc stkResPostGV q r j
              ≤ stkCV q n r.pathLen * egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (2 * conK2Post q) *
                  ((3 * Real.exp (conK1Post q)) ^ q.Mfac * (Real.log (n : ℝ)) ^ q.Mfac) := by
                unfold stkResPostGV; simpa [mul_assoc] using h3
            _ = (Real.exp (2 * conK2Post q) * (3 * Real.exp (conK1Post q)) ^ q.Mfac) *
                  ((egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (Real.log (n : ℝ)) ^ q.Mfac) *
                  (stkCV q n r.pathLen * egloEClock p n j) := by ring
            _ ≤ (Real.exp (2 * conK2Post q) * (3 * Real.exp (conK1Post q)) ^ q.Mfac) *
                  (1 / egloL n) * (stkCV q n r.pathLen * egloEClock p n j) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogPowCancel (by positivity))
                  (mul_nonneg (stkCV_pos q (n := n) (by omega) r.pathLen).le (egloEClock_pos p n j).le)
            _ = _ := by ring
        have hOpR : (r.template.nonRootOpenSlots.card : ℝ) + 1 ≤ (q.Mfac : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hOpLe 1
        have hDenPos : 0 < 0.25 * p.c0 := by have := p.c0_pos; positivity
        have hPsiPos : 0 ≤ conPsiEff := by linarith [conPsiEff_ge_two]
        calc ((r.template.nonRootOpenSlots.card : ℝ) + 1) * conPsiEff * (conBeta0Inv * stkResPostGV q r j)
            ≤ ((q.Mfac : ℝ) + 1) * conPsiEff * (conBeta0Inv *
                (Real.exp (2 * conK2Post q) * (3 * Real.exp (conK1Post q)) ^ q.Mfac *
                  (1 / egloL n) * stkResFV q n r.pathLen j)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hOpR hPsiPos)
                (mul_le_mul_of_nonneg_left hGVLe conBeta0Inv_pos.le)
                (mul_nonneg conBeta0Inv_pos.le (by
                  unfold stkResPostGV
                  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (stkCV_pos q (n := n) (by omega) _).le (egloEClock_pos _ _ _).le)
                    (Real.rpow_pos_of_pos hLPos _).le) (Real.exp_pos _).le)
                    (Finset.prod_nonneg fun i hi => mul_nonneg (localAmp_pos _ _ _).le (by have := hRhoPos i hi; positivity)))
                    (Finset.prod_nonneg fun i hi => Finset.prod_nonneg fun d hd =>
                      mul_nonneg (localAmp_pos _ _ _).le (by have := hBetaPos i hi d (Finset.mem_filter.mp hd).2; positivity))))
                (by positivity)
          _ = (C_bulk * (1 / egloL n)) * (0.25 * p.c0 * stkResFV q n r.pathLen j) := by
              dsimp only [C_bulk]
              have hCancel : ∀ x : ℝ, (x / (0.25 * p.c0) * (1 / egloL n)) * (0.25 * p.c0 * stkResFV q n r.pathLen j) =
                  x * (1 / egloL n) * stkResFV q n r.pathLen j := fun x => by
                rw [show (x / (0.25 * p.c0) * (1 / egloL n)) * (0.25 * p.c0 * stkResFV q n r.pathLen j) =
                    (x / (0.25 * p.c0) * (0.25 * p.c0)) * (1 / egloL n) * stkResFV q n r.pathLen j by ring,
                    div_mul_cancel₀ _ hDenPos.ne']
              rw [hCancel]; ring
          _ ≤ 1 * (0.25 * p.c0 * stkResFV q n r.pathLen j) :=
              mul_le_mul_of_nonneg_right hCbulkDiv (mul_nonneg hDenPos.le hFVPos.le)
          _ = _ := one_mul _

private lemma stk_exp_neg_quad_le_one_sub {y : ℝ} (hy0 : 0 ≤ y) (hyHalf : y ≤ 1 / 2) :
    Real.exp (-(y + 2 * y ^ 2)) ≤ 1 - y := by
  have h1 : 1 + y + 2 * y ^ 2 ≤ Real.exp (y + 2 * y ^ 2) := by
    linarith [Real.add_one_le_exp (y + 2 * y ^ 2)]
  have hDenPos : 0 < 1 + y + 2 * y ^ 2 := by positivity
  have hProd : 1 ≤ (1 - y) * (1 + y + 2 * y ^ 2) := by nlinarith
  rw [Real.exp_neg]
  exact le_trans (inv_anti₀ hDenPos h1) ((inv_le_iff_one_le_mul₀ hDenPos).mpr (by linarith))

set_option maxHeartbeats 3200000 in
/-- **PURE ONE-STEP `P_Q * B` LINEAR APPROXIMATION FOR `StkResIdx` (`stkRes_PQB_oneStep_approx`)**:
    Requires ONLY `hRhoPos` and `hBetaPos` (not `stkResKAct < j`), so it applies identically to BOTH
    `r` AND every depth-1 tail `stkResTail1 r hLen y` when time-stepping `stkResTV`! -/
theorem stkRes_PQB_oneStep_approx
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    {n RB2 m_micro D₀ j : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m_micro)
    (hCdeltaQ : (conPsiEff + certAlphaDiscStepLip + 1) * Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 4)
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hjN : j < Nat.floor (certMass * (n : ℝ)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hRhoPos : ∀ i ∈ r.template.nonRootPlacedSlots,
      0 < concreteRhoCell n j (band3RegionResCell (r.template.region i)))
    (hBetaPos : ∀ i ∈ r.template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0,
      r.template.sig i d = true →
      0 < concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let D_R : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
    let K_op : ℕ := 2 * p.Mstk + 1
    let K_tot : ℕ := 3 * p.Mstk + 1
    let c_cap : ℝ := 0.45 * certEpsDir
    let L_b1 : ℝ := p.uMax + 1
    let C_deltaQ : ℝ := conPsiEff + certAlphaDiscStepLip + 1
    let C_Q1 : ℝ := C_deltaQ ^ 2 / 2 + certAlphaDiscStepLip / 2
    let C_Qquad : ℝ := (K_op : ℝ) ^ 2 * C_deltaQ ^ 2 + (K_op : ℝ) * C_Q1
    let C_e1 : ℝ := 4 * L_b1 ^ 2 / c_cap
    let C_stepB : ℝ := 2 * L_b1 / c_cap + C_e1
    let C_metz : ℝ := D_R * C_e1 + (D_R * C_stepB) ^ 2
    let C_bStep : ℝ := max (160000 : ℝ) (D_R * p.Cdir + C_metz)
    let C_Bquad : ℝ := (K_tot : ℝ) ^ 2 * ((320000 : ℝ) ^ K_tot) * C_bStep ^ 2 +
      (K_op : ℝ) * ((320000 : ℝ) ^ K_tot) * C_metz
    let C_PQB : ℝ := C_Qquad * ((320000 : ℝ) ^ K_tot) + C_Bquad +
      ((K_op : ℝ) * C_deltaQ) * ((K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep)
    let P_Q0 := ∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))
    let P_Q1 := ∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i))
    let B0 := (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i))) *
      (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i))
    let B1 := (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))) *
      (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i))
    let hExit := stkResHExit hn M_dir RB2 r j
    let hCre := stkResCreateLin r j
    let hPro := stkResPromoLin r j
    |((P_Q1 / P_Q0) * B1) - B0 - (-hExit + hCre + hPro) * B0| ≤
      C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) ∧
    |(P_Q1 / P_Q0) * B1 - B0| ≤
      ((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * ((320000 : ℝ) ^ K_tot) * (Real.log (n : ℝ) / (n : ℝ)) ∧
    |stkResVRef hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j -
      (-hExit + hCre + hPro) * stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j| ≤
      C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
  intro p hn D_R K_op K_tot c_cap L_b1 C_deltaQ C_Q1 C_Qquad C_e1 C_stepB C_metz C_bStep C_Bquad C_PQB P_Q0 P_Q1 B0 B1 hExit hCre hPro
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hInvN : (1 : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hLogGe1 hnPos.le
  have hInvN2 : (1 : ℝ) / (n : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith only [hLogGe1]) (by positivity)
  have hPlCard : r.template.nonRootPlacedSlots.card ≤ p.Mstk := by
    rw [Band3PathTemplateRes.nonRootPlacedSlots_eq_placedSlots]
    exact le_trans r.template.placedSlots_card_le r.len.2
  have hOpCard : r.template.nonRootOpenSlots.card ≤ K_op := by
    exact le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; have := r.len.2; dsimp only [K_op, p]; omega)
  have hPQ0Pos : 0 < P_Q0 := Finset.prod_pos fun _ _ => Real.exp_pos _
  let δQ : Fin (2 * r.pathLen + 1) → ℝ := fun i =>
    let c := band3RegionResCell (r.template.region i)
    concreteHLowMax p.C0 p.uMax p.eta1 n j +
    concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ))
  let qRat : Fin (2 * r.pathLen + 1) → ℝ := fun i =>
    concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) /
    concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))
  have hPQRatEq : P_Q1 / P_Q0 = ∏ i ∈ r.template.nonRootOpenSlots, qRat i := by
    dsimp only [P_Q1, P_Q0, qRat]; rw [← Finset.prod_div_distrib]
  have hQRatBounds : ∀ i ∈ r.template.nonRootOpenSlots,
      0 ≤ δQ i ∧ δQ i ≤ conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) ∧
      |qRat i| ≤ 1 ∧ |(1 : ℝ) - qRat i - δQ i| ≤ C_Q1 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) ∧
      |qRat i - 1| ≤ C_deltaQ * Real.log (n : ℝ) / (n : ℝ) := fun i _ => by
    set c := band3RegionResCell (r.template.region i)
    have hδ0 : 0 ≤ δQ i := by
      dsimp only [δQ]; unfold concreteHLowMax
      have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos
      have := concreteAlphaDiscDerivBarGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c
      positivity
    have hδLe : δQ i ≤ conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp only [δQ]; unfold concreteHLowMax conPsiEff
      have hA := concreteCellAlphaBarGen_le_const hn3 p.R0 M_dir RB2 hjN.le c
      have hDC : 0 ≤ D_R * p.Cdir := mul_nonneg (Nat.cast_nonneg _) p.Cdir_pos.le
      have hAM := mul_le_mul_of_nonneg_right hA (div_nonneg hLogPos.le hnPos.le)
      linarith [show 20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ) / (n : ℝ) =
        (20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) by ring,
        show (0 : ℝ) ≤ (D_R * p.Cdir + 2) * (Real.log (n : ℝ) / (n : ℝ)) by positivity]
    have hApp := concreteQSlHat_step_ratio_sub_approx hn3 p.R0 M_dir RB2 p.C0_pos.le (le_trans zero_le_one p.huMax_ge1) p.eta1_pos.le j c
    set errQ := certAlphaDiscStepLip * Real.log (n : ℝ) / (2 * (n : ℝ) ^ 2)
    have hErrQ0 : 0 ≤ errQ := by unfold errQ certAlphaDiscStepLip; positivity
    have hErrQLe : errQ ≤ (certAlphaDiscStepLip / 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      dsimp only [errQ]
      have hLip0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
      have hLogSq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      calc certAlphaDiscStepLip * Real.log (n : ℝ) / (2 * (n : ℝ) ^ 2)
          = (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / (n : ℝ) ^ 2) := by ring
        _ ≤ (certAlphaDiscStepLip / 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLogSq (by positivity)) (by positivity)
    have hErr1 : errQ ≤ certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp only [errQ]
      have hLip0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
      have h2n : (n : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
      calc certAlphaDiscStepLip * Real.log (n : ℝ) / (2 * (n : ℝ) ^ 2)
          ≤ certAlphaDiscStepLip * Real.log (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_left (by positivity) hnPos h2n
        _ = certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) := by ring
    have hSumδErr : δQ i + errQ ≤ C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp only [C_deltaQ]; linarith [show 0 ≤ 1 * (Real.log (n : ℝ) / (n : ℝ)) by positivity]
    have hAppBound : |(1 : ℝ) - qRat i - δQ i| ≤ C_Q1 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      have hSq : (δQ i + errQ) ^ 2 / 2 ≤ (C_deltaQ ^ 2 / 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
        have hP := pow_le_pow_left₀ (by linarith) hSumδErr 2
        rw [mul_pow, div_pow] at hP; linarith
      have hApp' : |(1 : ℝ) - qRat i - δQ i| ≤ (δQ i + errQ) ^ 2 / 2 + errQ := hApp
      dsimp only [C_Q1]; linarith
    have hQPos : 0 < qRat i := div_pos (Real.exp_pos _) (Real.exp_pos _)
    have hQLe1 : qRat i ≤ 1 := by
      dsimp only [qRat]; unfold concreteQSlCell concreteQSlHatGen concreteAlphaTotGen
      rw [div_le_one (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have hInc : 0 ≤ (∫ x in (0 : ℝ)..(1 / (n : ℝ)),
            concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c x) +
            20 * p.C0 * p.uMax * p.eta1 / (n : ℝ) :=
        add_nonneg (intervalIntegral.integral_nonneg (by positivity) fun x hx =>
            concreteAlphaDiscDerivBarStepGen_nonneg _ _ _ _ hn _ _ _ j c hx.1)
          (by have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity)
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      have hMul := mul_nonneg hInc hLogPos.le
      set S_j : ℝ := ∑ s ∈ Finset.range j, ∫ x in (0 : ℝ)..(1 / (n : ℝ)),
        concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 s c x
      set I_j : ℝ := ∫ x in (0 : ℝ)..(1 / (n : ℝ)),
        concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c x
      linarith [show (S_j + I_j + 20 * p.C0 * p.uMax * p.eta1 * (((j : ℝ) + 1) / (n : ℝ))) * Real.log (n : ℝ) =
        (S_j + 20 * p.C0 * p.uMax * p.eta1 * ((j : ℝ) / (n : ℝ))) * Real.log (n : ℝ) +
          (I_j + 20 * p.C0 * p.uMax * p.eta1 / (n : ℝ)) * Real.log (n : ℝ) by ring]
    have hQDiff : |qRat i - 1| ≤ C_deltaQ * Real.log (n : ℝ) / (n : ℝ) := by
      rw [abs_of_nonpos (by linarith), neg_sub]
      have hDirect : 1 - qRat i ≤ δQ i + errQ := by
        set g : ℝ → ℝ := fun x => concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid)
          (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c x
        have hQuad := left_integral_error (g := g) (h := 1 / (n : ℝ)) (L := certAlphaDiscStepLip)
          (by positivity)
          ((concreteAlphaDiscDerivBarStepGen_continuous hn p.R0 M_dir RB2 j c).continuousOn)
          (fun x hx => concreteAlphaDiscDerivBarStepGen_bounds hn3 p.R0 M_dir RB2 j c hx.1)
        have hg0 : g 0 = concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c :=
          concreteAlphaDiscDerivBarStepGen_zero _ _ _ _ hn p.R0 M_dir RB2 j c
        set Δα : ℝ := ((∫ x in (0 : ℝ)..(1 / (n : ℝ)), g x) + 20 * p.C0 * p.uMax * p.eta1 / (n : ℝ)) * Real.log (n : ℝ)
        have hRatEq : qRat i = Real.exp (-Δα) := by
          dsimp only [qRat, Δα, g]; unfold concreteQSlCell concreteQSlHatGen concreteAlphaTotGen
          rw [← Real.exp_sub]; congr 1; rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; ring
        rw [hRatEq]
        have hExp1 : 1 - Real.exp (-Δα) ≤ Δα := by linarith [Real.add_one_le_exp (-Δα)]
        have hΔHi : Δα ≤ δQ i + errQ := by
          dsimp only [Δα, δQ, errQ]; unfold concreteHLowMax
          have hI := hQuad.2; rw [hg0] at hI
          have hMul := mul_le_mul_of_nonneg_right hI hLogPos.le
          have hE1 : (1 / (n : ℝ)) * concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c * Real.log (n : ℝ) +
              20 * p.C0 * p.uMax * p.eta1 / (n : ℝ) * Real.log (n : ℝ) =
              20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ) / (n : ℝ) +
              concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ)) := by ring
          have hE2 : certAlphaDiscStepLip * (1 / (n : ℝ)) ^ 2 / 2 * Real.log (n : ℝ) =
              certAlphaDiscStepLip * Real.log (n : ℝ) / (2 * (n : ℝ) ^ 2) := by field_simp [hnPos.ne']
          linarith
        linarith
      rw [mul_div_assoc]; exact le_trans hDirect hSumδErr
    exact ⟨hδ0, hδLe, by rwa [abs_of_pos hQPos], hAppBound, hQDiff⟩
  -- 1. Product ratio `P_Q1 / P_Q0`:
  have hPQLin : |(P_Q1 / P_Q0) - (1 - ∑ i ∈ r.template.nonRootOpenSlots, δQ i)| ≤
      C_Qquad * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
    rw [hPQRatEq]
    have hProd := prod_sub_prod_linear_err r.template.nonRootOpenSlots (fun _ => (1 : ℝ)) qRat le_rfl
      (by have : 0 ≤ C_deltaQ := (by unfold C_deltaQ certAlphaDiscStepLip; linarith [conPsiEff_ge_two]); positivity)
      (fun _ _ => by norm_num) (fun i hi => (hQRatBounds i hi).2.2.1) (fun i hi => (hQRatBounds i hi).2.2.2.2)
    simp only [Finset.prod_const_one, mul_one, one_pow] at hProd
    have hSumErr : |(∑ i ∈ r.template.nonRootOpenSlots, (qRat i - 1)) - (- ∑ i ∈ r.template.nonRootOpenSlots, δQ i)| ≤
        (r.template.nonRootOpenSlots.card : ℝ) * (C_Q1 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) := by
      have hEq : (∑ i ∈ r.template.nonRootOpenSlots, (qRat i - 1)) - (- ∑ i ∈ r.template.nonRootOpenSlots, δQ i) =
          ∑ i ∈ r.template.nonRootOpenSlots, -(1 - qRat i - δQ i) := by
        rw [sub_neg_eq_add, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hEq]
      calc |∑ i ∈ r.template.nonRootOpenSlots, -(1 - qRat i - δQ i)|
          ≤ ∑ i ∈ r.template.nonRootOpenSlots, |-(1 - qRat i - δQ i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ r.template.nonRootOpenSlots, C_Q1 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
            Finset.sum_le_sum fun i hi => by rw [abs_neg]; exact (hQRatBounds i hi).2.2.2.1
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hOpR : (r.template.nonRootOpenSlots.card : ℝ) ≤ (K_op : ℝ) := by exact_mod_cast hOpCard
    have hTri : |(∏ i ∈ r.template.nonRootOpenSlots, qRat i) - (1 - ∑ i ∈ r.template.nonRootOpenSlots, δQ i)| ≤
        |(∏ i ∈ r.template.nonRootOpenSlots, qRat i) - 1 - ∑ i ∈ r.template.nonRootOpenSlots, (qRat i - 1)| +
        |(∑ i ∈ r.template.nonRootOpenSlots, (qRat i - 1)) - (- ∑ i ∈ r.template.nonRootOpenSlots, δQ i)| := by
      have hSplit : (∏ i ∈ r.template.nonRootOpenSlots, qRat i) - (1 - ∑ i ∈ r.template.nonRootOpenSlots, δQ i) =
          ((∏ i ∈ r.template.nonRootOpenSlots, qRat i) - 1 - ∑ i ∈ r.template.nonRootOpenSlots, (qRat i - 1)) +
          ((∑ i ∈ r.template.nonRootOpenSlots, (qRat i - 1)) - (- ∑ i ∈ r.template.nonRootOpenSlots, δQ i)) := by ring
      rw [hSplit]; exact abs_add_le _ _
    have hQ1NN : 0 ≤ C_Q1 := by dsimp only [C_Q1]; unfold certAlphaDiscStepLip; positivity
    have hC1 := mul_le_mul_of_nonneg_right hOpR (mul_nonneg hQ1NN (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2))
    have hC2 : (r.template.nonRootOpenSlots.card : ℝ) ^ 2 * (C_deltaQ * Real.log (n : ℝ) / (n : ℝ)) ^ 2 ≤
        (K_op : ℝ) ^ 2 * C_deltaQ ^ 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      have hEq : (C_deltaQ * Real.log (n : ℝ) / (n : ℝ)) ^ 2 = C_deltaQ ^ 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by ring
      rw [hEq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hOpR 2) (sq_nonneg _)) (by positivity)
    dsimp only [C_Qquad]; linarith
  have hPQDiffBound : |P_Q1 / P_Q0 - 1| ≤ (K_op : ℝ) * C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) := by
    have hQPosAll : ∀ i, 0 < qRat i := fun i => div_pos (Real.exp_pos _) (Real.exp_pos _)
    rw [hPQRatEq]
    have hProdLe1 : ∏ i ∈ r.template.nonRootOpenSlots, qRat i ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (hQPosAll i).le) (fun i hi => by
        have := (hQRatBounds i hi).2.2.1; rwa [abs_of_pos (hQPosAll i)] at this)
    rw [abs_of_nonpos (by linarith), neg_sub]
    have hOneSubProd : ∀ (S : Finset (Fin (2 * r.pathLen + 1))),
        (∀ i ∈ S, 0 ≤ qRat i ∧ qRat i ≤ 1) → 1 - ∏ i ∈ S, qRat i ≤ ∑ i ∈ S, (1 - qRat i) := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hS; rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have haB := hS a (Finset.mem_insert_self _ _)
        have hsB := ih fun i hi => hS i (Finset.mem_insert_of_mem hi)
        have hPs : 0 ≤ ∏ i ∈ s, qRat i := Finset.prod_nonneg fun i hi => (hS i (Finset.mem_insert_of_mem hi)).1
        have hPs1 : ∏ i ∈ s, qRat i ≤ 1 := Finset.prod_le_one₀ (fun i hi => (hS i (Finset.mem_insert_of_mem hi)).1)
          (fun i hi => (hS i (Finset.mem_insert_of_mem hi)).2)
        nlinarith
    have h1 := hOneSubProd r.template.nonRootOpenSlots fun i hi =>
      ⟨(hQPosAll i).le, by
        have := (hQRatBounds i hi).2.2.1; rwa [abs_of_pos (hQPosAll i)] at this⟩
    have hSumLe : ∑ i ∈ r.template.nonRootOpenSlots, (1 - qRat i) ≤ (r.template.nonRootOpenSlots.card : ℝ) * (C_deltaQ * Real.log (n : ℝ) / (n : ℝ)) := by
      calc _ ≤ ∑ _i ∈ r.template.nonRootOpenSlots, (C_deltaQ * Real.log (n : ℝ) / (n : ℝ)) :=
            Finset.sum_le_sum fun i hi => by
              have hA := (hQRatBounds i hi).2.2.2.2
              have hP := (hQRatBounds i hi).2.2.1
              rw [abs_of_pos (hQPosAll i)] at hP
              rw [abs_of_nonpos (by linarith), neg_sub] at hA; exact hA
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hOpR : (r.template.nonRootOpenSlots.card : ℝ) ≤ (K_op : ℝ) := by exact_mod_cast hOpCard
    have hC0 : 0 ≤ C_deltaQ := by unfold C_deltaQ certAlphaDiscStepLip; linarith [conPsiEff_ge_two]
    calc 1 - ∏ i ∈ r.template.nonRootOpenSlots, qRat i
        ≤ (r.template.nonRootOpenSlots.card : ℝ) * (C_deltaQ * Real.log (n : ℝ) / (n : ℝ)) := le_trans h1 hSumLe
      _ ≤ (K_op : ℝ) * (C_deltaQ * Real.log (n : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right hOpR (by positivity)
      _ = (K_op : ℝ) * C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) := by ring
  -- 2. Bounded product `B(j)` over `SB = inl '' nonRootPlaced ∪ inr '' nonRootOpen`:
  let embL : Fin (2 * (r.len.1 + 1) + 1) ↪ Fin (2 * (r.len.1 + 1) + 1) ⊕ Fin (2 * (r.len.1 + 1) + 1) :=
    ⟨Sum.inl, Sum.inl_injective⟩
  let embR : Fin (2 * (r.len.1 + 1) + 1) ↪ Fin (2 * (r.len.1 + 1) + 1) ⊕ Fin (2 * (r.len.1 + 1) + 1) :=
    ⟨Sum.inr, Sum.inr_injective⟩
  let SB : Finset (Fin (2 * (r.len.1 + 1) + 1) ⊕ Fin (2 * (r.len.1 + 1) + 1)) :=
    r.template.nonRootPlacedSlots.map embL ∪ r.template.nonRootOpenSlots.map embR
  have hSBDisj : Disjoint (r.template.nonRootPlacedSlots.map embL)
      (r.template.nonRootOpenSlots.map embR) :=
    Finset.disjoint_left.mpr fun a h1 h2 => by
      rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨_, _, hEq⟩; cases hEq
  have hSBCard : SB.card ≤ K_tot := by
    dsimp only [SB]; rw [Finset.card_union_of_disjoint hSBDisj, Finset.card_map, Finset.card_map]; dsimp only [K_tot, K_op, p] at *; omega
  let bx0 : Fin (2 * (r.len.1 + 1) + 1) ⊕ Fin (2 * (r.len.1 + 1) + 1) → ℝ := fun s =>
    match s with
    | Sum.inl i => concreteRhoCell n j (band3RegionResCell (r.template.region i))
    | Sum.inr i => band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i)
  let bx1 : Fin (2 * (r.len.1 + 1) + 1) ⊕ Fin (2 * (r.len.1 + 1) + 1) → ℝ := fun s =>
    match s with
    | Sum.inl i => concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))
    | Sum.inr i => band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i)
  have hB0Eq : ∏ s ∈ SB, bx0 s = B0 := by
    dsimp only [SB]; rw [Finset.prod_union hSBDisj, Finset.prod_map, Finset.prod_map]; rfl
  have hB1Eq : ∏ s ∈ SB, bx1 s = B1 := by
    dsimp only [SB]; rw [Finset.prod_union hSBDisj, Finset.prod_map, Finset.prod_map]; rfl
  have hSigBounds : ∀ (k' : ℕ) (c : PaperRefinedCell p.R0) (σ : Band1StateSig p.R0),
      0 ≤ band1SigProbStep M_dir n k' c σ ∧ band1SigProbStep M_dir n k' c σ ≤ 1 := fun k' c σ => by
    unfold band1SigProbStep band1SigProbStepGen
    refine ⟨Finset.prod_nonneg fun d _ => ?_, Finset.prod_le_one₀ (fun d _ => ?_) (fun d _ => ?_)⟩
    · split_ifs
      · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
      · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
    · split_ifs
      · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
      · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
    · split_ifs
      · unfold band1Beta1StepGen beta1Of
        exact stk_mul_exp_neg_le_one _
      · unfold band1Beta0StepGen beta0Of; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _))
  have hSigEuler : ∀ i ∈ r.template.nonRootOpenSlots,
      let c := band3RegionResCell (r.template.region i)
      let σ := r.template.sig i
      let rC : PaperBand1DirIdx p.R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
      |band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ| ≤ C_metz / (n : ℝ) ^ 2 ∧
      |band1SigProbStep M_dir n (j + 1) c σ - band1SigProbStep M_dir n j c σ| ≤ (D_R * p.Cdir + C_metz) / (n : ℝ) := fun i _ => by
    intro c σ rC
    have hCapNext : ∀ d : PaperBand1DirIdx p.R0, band1CumLoadStep M_dir n (j + 1) d.1 (c.band1Band d) ≤ 2 - c_cap := fun d => by
      have hN := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k
        (fun d' hd' x y => (certM400_all_directions_pure d' hd' x y).1) hMSize hnSize d (c.band1Band d)
      have hSub : band1CumLoadStep M_dir n (j + 1) d.1 (c.band1Band d) ≤
          band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d.1 (c.band1Band d) := by
        unfold band1CumLoadStep band1CumLoadStepGen
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjN)
            fun _ _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (by positivity)
      dsimp only [c_cap]; linarith [show (45 / 100 : ℝ) * certEpsDir = 0.45 * certEpsDir by ring]
    have hEul := band1SigProbStep_euler_err hn c σ (by dsimp only [c_cap]; positivity)
      (by linarith [p.huMax_ge1]) hCapNext
      (fun d => (band1TildeLambda_le_uMax_add_one M_dir (certStageOfStep n j) d.1 (c.band1Band d)).2)
    have hEulSimp : |band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ| ≤ C_metz / (n : ℝ) ^ 2 := by
      have h1 : 4 * (L_b1 / (n : ℝ)) ^ 2 / c_cap = C_e1 / (n : ℝ) ^ 2 := by dsimp only [C_e1]; ring
      have h2 : 2 * L_b1 / (c_cap * (n : ℝ)) + C_e1 / (n : ℝ) ^ 2 ≤ C_stepB / (n : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hSq : C_e1 / (n : ℝ) ^ 2 ≤ C_e1 / (n : ℝ) :=
          div_le_div_of_nonneg_left (by dsimp only [C_e1, c_cap]; positivity) hnPos (by nlinarith)
        dsimp only [C_stepB]; linarith [show 2 * L_b1 / (c_cap * (n : ℝ)) = (2 * L_b1 / c_cap) / (n : ℝ) by ring,
          show (2 * L_b1 / c_cap + C_e1) / (n : ℝ) = (2 * L_b1 / c_cap) / (n : ℝ) + C_e1 / (n : ℝ) by ring]
      have h3 : (D_R * (2 * L_b1 / (c_cap * (n : ℝ)) + 4 * (L_b1 / (n : ℝ)) ^ 2 / c_cap)) ^ 2 ≤ (D_R * C_stepB) ^ 2 / (n : ℝ) ^ 2 := by
        rw [h1]
        have hM := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Fintype.card (PaperBand1DirIdx p.R0)))
        have hP := pow_le_pow_left₀ (by dsimp only [C_e1, c_cap, L_b1]; have := p.huMax_ge1; positivity) hM 2
        calc _ ≤ (D_R * (C_stepB / (n : ℝ))) ^ 2 := hP
          _ = (D_R * C_stepB) ^ 2 / (n : ℝ) ^ 2 := by ring
      have hEul' : |band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ| ≤
          D_R * (4 * (L_b1 / (n : ℝ)) ^ 2 / c_cap) + (D_R * (2 * L_b1 / (c_cap * (n : ℝ)) + 4 * (L_b1 / (n : ℝ)) ^ 2 / c_cap)) ^ 2 := hEul
      rw [h1] at h3 hEul'; dsimp only [C_metz]
      linarith [show D_R * (C_e1 / (n : ℝ) ^ 2) + (D_R * C_stepB) ^ 2 / (n : ℝ) ^ 2 = (D_R * C_e1 + (D_R * C_stepB) ^ 2) / (n : ℝ) ^ 2 by ring]
    have hMetzDiff : |metzlerOp rC (band1SigProbStep M_dir n j c) σ - band1SigProbStep M_dir n j c σ| ≤ D_R * p.Cdir / (n : ℝ) := by
      unfold metzlerOp
      have hEq : (1 - ∑ d : PaperBand1DirIdx p.R0, rC d) * band1SigProbStep M_dir n j c σ +
          (∑ d : PaperBand1DirIdx p.R0, if σ d = true then rC d * band1SigProbStep M_dir n j c (Function.update σ d false) else 0) -
          band1SigProbStep M_dir n j c σ =
          ∑ d : PaperBand1DirIdx p.R0,
            rC d * ((if σ d = true then band1SigProbStep M_dir n j c (Function.update σ d false) else 0) - band1SigProbStep M_dir n j c σ) := by
        have hCancel : ∀ x a b : ℝ, x - a + b - x = b - a := fun _ _ _ => by ring
        rw [sub_mul, one_mul, Finset.sum_mul, hCancel, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
      rw [hEq]
      calc |∑ d : PaperBand1DirIdx p.R0, _|
          ≤ ∑ d : PaperBand1DirIdx p.R0, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d : PaperBand1DirIdx p.R0, p.Cdir / (n : ℝ) := Finset.sum_le_sum fun d _ => by
            rw [abs_mul, abs_of_nonneg (band1BlockTargetRate_nonneg _ _ _ _ _)]
            have hR := band1BlockTargetRate_le_Cdir_div_n hn hM hDiv80k hMSize hnSize hjN.le d (c.band1Band d)
            have hD : |(if σ d = true then band1SigProbStep M_dir n j c (Function.update σ d false) else 0) - band1SigProbStep M_dir n j c σ| ≤ 1 := by
              have hS := hSigBounds j c σ
              split_ifs
              · have hU := hSigBounds j c (Function.update σ d false); rw [abs_le]; constructor <;> linarith
              · rw [zero_sub, abs_neg, abs_of_nonneg hS.1]; exact hS.2
            calc _ ≤ (p.Cdir / (n : ℝ)) * 1 := mul_le_mul hR hD (abs_nonneg _) (by have := p.Cdir_pos; positivity)
              _ = _ := mul_one _
        _ = D_R * p.Cdir / (n : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
    have hCmetzDiv : C_metz / (n : ℝ) ^ 2 ≤ C_metz / (n : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact div_le_div_of_nonneg_left (by dsimp only [C_metz, C_e1, c_cap]; positivity) hnPos (by nlinarith)
    refine ⟨hEulSimp, ?_⟩
    have hTri := abs_add_le (band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ)
      (metzlerOp rC (band1SigProbStep M_dir n j c) σ - band1SigProbStep M_dir n j c σ)
    have hSp : band1SigProbStep M_dir n (j + 1) c σ - band1SigProbStep M_dir n j c σ =
        (band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ) +
        (metzlerOp rC (band1SigProbStep M_dir n j c) σ - band1SigProbStep M_dir n j c σ) := by ring
    rw [hSp]; linarith [show (D_R * p.Cdir + C_metz) / (n : ℝ) = D_R * p.Cdir / (n : ℝ) + C_metz / (n : ℝ) by ring]
  have hBxProps : (∀ s ∈ SB, |bx0 s| ≤ 320000) ∧ (∀ s ∈ SB, |bx1 s| ≤ 320000) ∧
      (∀ s ∈ SB, |bx1 s - bx0 s| ≤ C_bStep / (n : ℝ)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs; rcases Finset.mem_union.mp hs with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩; dsimp only [bx0, embL, Function.Embedding.coeFn_mk]
        rw [abs_of_nonneg (concreteRhoCell_nonneg j _)]; exact unifiedStepCellDensity_le hn hjN.le _
      · rcases Finset.mem_map.mp h2 with ⟨i, _, rfl⟩; dsimp only [bx0, embR, Function.Embedding.coeFn_mk]
        have hS := hSigBounds j (band3RegionResCell (r.template.region i)) (r.template.sig i)
        rw [abs_of_nonneg hS.1]; linarith [hS.2]
    · intro s hs; rcases Finset.mem_union.mp hs with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩; dsimp only [bx1, embL, Function.Embedding.coeFn_mk]
        rw [abs_of_nonneg (concreteRhoCell_nonneg (j + 1) _)]; exact unifiedStepCellDensity_le hn hjN _
      · rcases Finset.mem_map.mp h2 with ⟨i, _, rfl⟩; dsimp only [bx1, embR, Function.Embedding.coeFn_mk]
        have hS := hSigBounds (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i)
        rw [abs_of_nonneg hS.1]; linarith [hS.2]
    · intro s hs; rcases Finset.mem_union.mp hs with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩; dsimp only [embL, Function.Embedding.coeFn_mk]
        have hDiff : bx1 (Sum.inl i) - bx0 (Sum.inl i) =
            unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
              (certStageOfStep n j) (band3RegionResCell (r.template.region i)) / (n : ℝ) := by
          dsimp only [bx1, bx0]; unfold concreteRhoCell unifiedStepCellDensityGen; rw [Finset.sum_range_succ]; ring
        rw [hDiff, abs_of_nonneg (div_nonneg (unifiedStageCellVel_nonneg _ _) hnPos.le)]
        exact le_trans (div_le_div_of_nonneg_right (stage_cell_velocity_le _ _) hnPos.le)
          (div_le_div_of_nonneg_right (le_max_left _ _) hnPos.le)
      · rcases Finset.mem_map.mp h2 with ⟨i, hi, rfl⟩; dsimp only [bx1, bx0, embR, Function.Embedding.coeFn_mk]
        exact le_trans (hSigEuler i hi).2 (div_le_div_of_nonneg_right (le_max_right _ _) hnPos.le)
  have hB0Le : |B0| ≤ (320000 : ℝ) ^ K_tot := by
    rw [← hB0Eq, Finset.abs_prod]
    calc ∏ s ∈ SB, |bx0 s| ≤ ∏ _s ∈ SB, (320000 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hBxProps.1
      _ = (320000 : ℝ) ^ SB.card := Finset.prod_const _
      _ ≤ (320000 : ℝ) ^ K_tot := pow_le_pow_right₀ (by norm_num) hSBCard
  have hB1Le : |B1| ≤ (320000 : ℝ) ^ K_tot := by
    rw [← hB1Eq, Finset.abs_prod]
    calc ∏ s ∈ SB, |bx1 s| ≤ ∏ _s ∈ SB, (320000 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hBxProps.2.1
      _ = (320000 : ℝ) ^ SB.card := Finset.prod_const _
      _ ≤ (320000 : ℝ) ^ K_tot := pow_le_pow_right₀ (by norm_num) hSBCard
  have hBProdLin := prod_sub_prod_linear_err SB bx0 bx1 (by norm_num : (1 : ℝ) ≤ 320000)
    (by have : 0 ≤ C_bStep := le_trans (by norm_num) (le_max_left _ _); positivity)
    hBxProps.1 hBxProps.2.1 hBxProps.2.2
  rw [hB0Eq, hB1Eq] at hBProdLin
  set sumR : ℝ := ∑ i ∈ r.template.nonRootOpenSlots, ∑ d : PaperBand1DirIdx p.R0,
      band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)
  have hBLinEq : |B1 - B0 - (hCre + hPro - sumR) * B0| ≤ C_Bquad / (n : ℝ) ^ 2 := by
    have hBx0Pos : ∀ s ∈ SB, 0 < bx0 s := fun s hs => by
      rcases Finset.mem_union.mp hs with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨i, hi, rfl⟩; exact hRhoPos i hi
      · rcases Finset.mem_map.mp h2 with ⟨i, hi, rfl⟩; dsimp only [bx0, embR, Function.Embedding.coeFn_mk]
        unfold band1SigProbStep band1SigProbStepGen; refine Finset.prod_pos fun d _ => ?_
        split_ifs with hd
        · exact hBetaPos i hi d hd
        · unfold band1Beta0StepGen beta0Of; exact Real.exp_pos _
    have hSumSplit : (∑ s ∈ SB, (bx1 s - bx0 s) * ∏ t ∈ SB.erase s, bx0 t) - (hCre + hPro - sumR) * B0 =
        ∑ i ∈ r.template.nonRootOpenSlots,
          (band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i) -
           metzlerOp (fun d => band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d))
             (band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i))) (r.template.sig i)) *
          (∏ t ∈ SB.erase (Sum.inr i), bx0 t) := by
      have hEraseMul : ∀ s ∈ SB, ∏ t ∈ SB.erase s, bx0 t = B0 / bx0 s := fun s hs => by
        rw [eq_div_iff (hBx0Pos s hs).ne', mul_comm, Finset.mul_prod_erase SB bx0 hs, hB0Eq]
      dsimp only [SB]; rw [Finset.sum_union hSBDisj, Finset.sum_map, Finset.sum_map]
      dsimp only [embL, embR, Function.Embedding.coeFn_mk]
      have hLeft : ∑ i ∈ r.template.nonRootPlacedSlots,
          (bx1 (Sum.inl i) - bx0 (Sum.inl i)) * ∏ t ∈ SB.erase (Sum.inl i), bx0 t = hCre * B0 := by
        dsimp only [hCre, stkResCreateLin]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hMem : Sum.inl i ∈ SB := Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
        rw [hEraseMul _ hMem]
        have hDiff : bx1 (Sum.inl i) - bx0 (Sum.inl i) =
            unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
              (certStageOfStep n j) (band3RegionResCell (r.template.region i)) / (n : ℝ) := by
          dsimp only [bx1, bx0]; unfold concreteRhoCell unifiedStepCellDensityGen; rw [Finset.sum_range_succ]; ring
        rw [hDiff]; dsimp only [bx0]; field_simp [hnPos.ne', (hRhoPos i hi).ne'] <;> ring
      have hRight : (∑ i ∈ r.template.nonRootOpenSlots,
            (bx1 (Sum.inr i) - bx0 (Sum.inr i)) * ∏ t ∈ SB.erase (Sum.inr i), bx0 t) - (hPro - sumR) * B0 =
          ∑ i ∈ r.template.nonRootOpenSlots,
            (band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i) -
             metzlerOp (fun d => band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d))
               (band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i))) (r.template.sig i)) *
            (∏ t ∈ SB.erase (Sum.inr i), bx0 t) := by
        have hPS : (hPro - sumR) * B0 = ∑ i ∈ r.template.nonRootOpenSlots,
            (metzlerOp (fun d => band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d))
               (band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i))) (r.template.sig i) -
             band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i)) *
            (∏ t ∈ SB.erase (Sum.inr i), bx0 t) := by
          dsimp only [hPro, stkResPromoLin, sumR]
          rw [← Finset.sum_sub_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hMem : Sum.inr i ∈ SB := Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
          have hSigPos : band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i) ≠ 0 := by
            simpa only [bx0] using (hBx0Pos _ hMem).ne'
          rw [hEraseMul _ hMem, metzlerOp_band1SigProbStep_sub_eq _ _ (hBetaPos i hi)]
          dsimp only [bx0]; field_simp [hSigPos] <;> ring
        rw [hPS, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp only [bx1, bx0]; ring
      have hDistB0 : (hCre + hPro - sumR) * B0 = hCre * B0 + (hPro - sumR) * B0 := by ring
      linarith only [hLeft, hRight, hDistB0]
    have hRightBound : |(∑ s ∈ SB, (bx1 s - bx0 s) * ∏ t ∈ SB.erase s, bx0 t) - (hCre + hPro - sumR) * B0| ≤
        (K_op : ℝ) * ((320000 : ℝ) ^ K_tot) * C_metz / (n : ℝ) ^ 2 := by
      rw [hSumSplit]
      calc |∑ i ∈ r.template.nonRootOpenSlots, _|
          ≤ ∑ i ∈ r.template.nonRootOpenSlots, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ r.template.nonRootOpenSlots, (C_metz / (n : ℝ) ^ 2) * (320000 : ℝ) ^ K_tot := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [abs_mul]
            have hEraseB : |∏ t ∈ SB.erase (Sum.inr i), bx0 t| ≤ (320000 : ℝ) ^ K_tot := by
              rw [Finset.abs_prod]
              calc ∏ t ∈ SB.erase (Sum.inr i), |bx0 t|
                  ≤ ∏ _t ∈ SB.erase (Sum.inr i), (320000 : ℝ) :=
                    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t ht => hBxProps.1 t (Finset.mem_of_mem_erase ht)
                _ = (320000 : ℝ) ^ (SB.erase (Sum.inr i)).card := Finset.prod_const _
                _ ≤ (320000 : ℝ) ^ K_tot := pow_le_pow_right₀ (by norm_num) (le_trans Finset.card_erase_le hSBCard)
            exact mul_le_mul (hSigEuler i hi).1 hEraseB (abs_nonneg _) (by dsimp only [C_metz, C_e1, c_cap]; positivity)
        _ = (r.template.nonRootOpenSlots.card : ℝ) * ((C_metz / (n : ℝ) ^ 2) * (320000 : ℝ) ^ K_tot) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K_op : ℝ) * ((C_metz / (n : ℝ) ^ 2) * (320000 : ℝ) ^ K_tot) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hOpCard) (by dsimp only [C_metz, C_e1, c_cap]; positivity)
        _ = _ := by ring
    have hQuadB : (SB.card : ℝ) ^ 2 * (320000 : ℝ) ^ SB.card * (C_bStep / (n : ℝ)) ^ 2 ≤
        ((K_tot : ℝ) ^ 2) * ((320000 : ℝ) ^ K_tot) * (C_bStep ^ 2) / (n : ℝ) ^ 2 := by
      rw [div_pow, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hSBCard) 2)
        (pow_le_pow_right₀ (by norm_num) hSBCard) (by positivity) (by positivity)
    have hTri : |B1 - B0 - (hCre + hPro - sumR) * B0| ≤
        |B1 - B0 - ∑ s ∈ SB, (bx1 s - bx0 s) * ∏ t ∈ SB.erase s, bx0 t| +
        |(∑ s ∈ SB, (bx1 s - bx0 s) * ∏ t ∈ SB.erase s, bx0 t) - (hCre + hPro - sumR) * B0| := by
      have hSp : B1 - B0 - (hCre + hPro - sumR) * B0 =
          (B1 - B0 - ∑ s ∈ SB, (bx1 s - bx0 s) * ∏ t ∈ SB.erase s, bx0 t) +
          ((∑ s ∈ SB, (bx1 s - bx0 s) * ∏ t ∈ SB.erase s, bx0 t) - (hCre + hPro - sumR) * B0) := by ring
      rw [hSp]; exact abs_add_le _ _
    dsimp only [C_Bquad]
    linarith [show (((K_tot : ℝ) ^ 2 * 320000 ^ K_tot * C_bStep ^ 2) + (K_op : ℝ) * 320000 ^ K_tot * C_metz) / (n : ℝ) ^ 2 =
      ((K_tot : ℝ) ^ 2 * 320000 ^ K_tot * C_bStep ^ 2) / (n : ℝ) ^ 2 + ((K_op : ℝ) * 320000 ^ K_tot * C_metz) / (n : ℝ) ^ 2 by ring]
  have hBDiffBound : |B1 - B0| ≤ (K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep / (n : ℝ) := by
    have hTele : ∀ (S : Finset (Fin (2 * (r.len.1 + 1) + 1) ⊕ Fin (2 * (r.len.1 + 1) + 1))),
        S ⊆ SB → |(∏ s ∈ S, bx1 s) - (∏ s ∈ S, bx0 s)| ≤ (S.card : ℝ) * (320000 : ℝ) ^ S.card * (C_bStep / (n : ℝ)) := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hSub
        have haM : a ∈ SB := hSub (Finset.mem_insert_self _ _)
        have hsSub : s ⊆ SB := Finset.Subset.trans (Finset.subset_insert _ _) hSub
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        have hSp : bx1 a * (∏ x ∈ s, bx1 x) - bx0 a * (∏ x ∈ s, bx0 x) =
            (bx1 a - bx0 a) * (∏ x ∈ s, bx1 x) + bx0 a * ((∏ x ∈ s, bx1 x) - (∏ x ∈ s, bx0 x)) := by ring
        rw [hSp]
        have hP1 : |∏ x ∈ s, bx1 x| ≤ (320000 : ℝ) ^ s.card := by
          rw [Finset.abs_prod]
          calc ∏ x ∈ s, |bx1 x| ≤ ∏ _x ∈ s, (320000 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun x hx => hBxProps.2.1 x (hsSub hx)
            _ = _ := Finset.prod_const _
        have hT1 : |(bx1 a - bx0 a) * (∏ x ∈ s, bx1 x)| ≤ (320000 : ℝ) ^ s.card * (C_bStep / (n : ℝ)) := by
          rw [abs_mul]; linarith [mul_le_mul (hBxProps.2.2 a haM) hP1 (abs_nonneg _) (by have : 0 ≤ C_bStep := le_trans (by norm_num) (le_max_left _ _); positivity)]
        have hT2 : |bx0 a * ((∏ x ∈ s, bx1 x) - (∏ x ∈ s, bx0 x))| ≤
            (s.card : ℝ) * (320000 : ℝ) ^ (s.card + 1) * (C_bStep / (n : ℝ)) := by
          rw [abs_mul, pow_succ]
          have hM := mul_le_mul (hBxProps.1 a haM) (ih hsSub) (abs_nonneg _) (by norm_num)
          linarith [show (320000 : ℝ) * ((s.card : ℝ) * 320000 ^ s.card * (C_bStep / (n : ℝ))) =
            (s.card : ℝ) * (320000 ^ s.card * 320000) * (C_bStep / (n : ℝ)) by ring]
        have hPow1 : (320000 : ℝ) ^ s.card ≤ (320000 : ℝ) ^ (s.card + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
        have hCb0 : 0 ≤ C_bStep / (n : ℝ) := div_nonneg (le_trans (by norm_num) (le_max_left _ _)) hnPos.le
        have hTri := abs_add_le ((bx1 a - bx0 a) * (∏ x ∈ s, bx1 x)) (bx0 a * ((∏ x ∈ s, bx1 x) - (∏ x ∈ s, bx0 x)))
        push_cast; nlinarith
    have h1 := hTele SB (Finset.Subset.rfl); rw [hB0Eq, hB1Eq] at h1
    have hCb0 : 0 ≤ C_bStep / (n : ℝ) := div_nonneg (le_trans (by norm_num) (le_max_left _ _)) hnPos.le
    calc |B1 - B0| ≤ (SB.card : ℝ) * (320000 : ℝ) ^ SB.card * (C_bStep / (n : ℝ)) := h1
      _ ≤ (K_tot : ℝ) * (320000 : ℝ) ^ K_tot * (C_bStep / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast hSBCard) (pow_le_pow_right₀ (by norm_num) hSBCard) (by positivity) (by positivity)) hCb0
      _ = _ := by ring
  have hHExitEq : hExit = (∑ i ∈ r.template.nonRootOpenSlots, δQ i) + sumR := by
    dsimp only [hExit, stkResHExit, δQ, sumR]; rw [← Finset.sum_add_distrib]
  have hPQBStep : |(P_Q1 / P_Q0) * B1 - B0 - (-hExit + hCre + hPro) * B0| ≤ C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
    have hId : (P_Q1 / P_Q0) * B1 - B0 - (-hExit + hCre + hPro) * B0 =
        ((P_Q1 / P_Q0) - (1 - ∑ i ∈ r.template.nonRootOpenSlots, δQ i)) * B0 +
        (B1 - B0 - (hCre + hPro - sumR) * B0) +
        ((P_Q1 / P_Q0) - 1) * (B1 - B0) := by rw [hHExitEq]; ring
    rw [hId]
    have h1 : |((P_Q1 / P_Q0) - (1 - ∑ i ∈ r.template.nonRootOpenSlots, δQ i)) * B0| ≤
        C_Qquad * ((320000 : ℝ) ^ K_tot) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      rw [abs_mul]
      have hM := mul_le_mul hPQLin hB0Le (abs_nonneg _) (by dsimp only [C_Qquad, C_Q1]; unfold certAlphaDiscStepLip; positivity)
      linarith
    have h2 : |B1 - B0 - (hCre + hPro - sumR) * B0| ≤ C_Bquad * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      have hC0 : 0 ≤ C_Bquad := by dsimp only [C_Bquad, C_metz, C_e1, c_cap]; positivity
      calc |B1 - B0 - (hCre + hPro - sumR) * B0| ≤ C_Bquad * (1 / (n : ℝ) ^ 2) := by rw [mul_one_div]; exact hBLinEq
        _ ≤ _ := mul_le_mul_of_nonneg_left hInvN2 hC0
    have h3 : |((P_Q1 / P_Q0) - 1) * (B1 - B0)| ≤
        ((K_op : ℝ) * C_deltaQ) * ((K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      rw [abs_mul]
      have hM := mul_le_mul hPQDiffBound hBDiffBound (abs_nonneg _) (by have : 0 ≤ C_deltaQ := (by unfold C_deltaQ certAlphaDiscStepLip; linarith [conPsiEff_ge_two]); positivity)
      have hLn1 : Real.log (n : ℝ) / (n : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by nlinarith only [hLogGe1]) (by positivity)
      have hCoeffNN : 0 ≤ ((K_op : ℝ) * C_deltaQ) * ((K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep) := by
        have : 0 ≤ C_deltaQ := by unfold C_deltaQ certAlphaDiscStepLip; linarith [conPsiEff_ge_two]
        have : 0 ≤ C_bStep := le_trans (by norm_num) (le_max_left _ _); positivity
      calc _ ≤ ((K_op : ℝ) * C_deltaQ) * ((K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep) * (Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
              linarith [show ((K_op : ℝ) * C_deltaQ * (Real.log (n : ℝ) / (n : ℝ))) * ((K_tot : ℝ) * (320000 : ℝ) ^ K_tot * C_bStep / (n : ℝ)) =
                ((K_op : ℝ) * C_deltaQ) * ((K_tot : ℝ) * (320000 : ℝ) ^ K_tot * C_bStep) * (Real.log (n : ℝ) / (n : ℝ) ^ 2) by ring]
        _ ≤ _ := mul_le_mul_of_nonneg_left hLn1 hCoeffNN
    have hTri1 := abs_add_le (((P_Q1 / P_Q0) - (1 - ∑ i ∈ r.template.nonRootOpenSlots, δQ i)) * B0 + (B1 - B0 - (hCre + hPro - sumR) * B0))
      (((P_Q1 / P_Q0) - 1) * (B1 - B0))
    have hTri2 := abs_add_le (((P_Q1 / P_Q0) - (1 - ∑ i ∈ r.template.nonRootOpenSlots, δQ i)) * B0) (B1 - B0 - (hCre + hPro - sumR) * B0)
    dsimp only [C_PQB]; linarith
  have hPQBDiff : |(P_Q1 / P_Q0) * B1 - B0| ≤
      ((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * ((320000 : ℝ) ^ K_tot) * (Real.log (n : ℝ) / (n : ℝ)) := by
    have hId : (P_Q1 / P_Q0) * B1 - B0 = ((P_Q1 / P_Q0) - 1) * B1 + (B1 - B0) := by ring
    rw [hId]
    have h1 : |((P_Q1 / P_Q0) - 1) * B1| ≤ ((K_op : ℝ) * C_deltaQ) * (Real.log (n : ℝ) / (n : ℝ)) * (320000 : ℝ) ^ K_tot := by
      rw [abs_mul]; exact mul_le_mul hPQDiffBound hB1Le (abs_nonneg _)
        (by have : 0 ≤ C_deltaQ := (by unfold C_deltaQ certAlphaDiscStepLip; linarith [conPsiEff_ge_two]); positivity)
    have h2 : |B1 - B0| ≤ (K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep * (Real.log (n : ℝ) / (n : ℝ)) := by
      have hCb : 0 ≤ C_bStep := le_trans (by norm_num) (le_max_left _ _)
      calc |B1 - B0| ≤ (K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep * (1 / (n : ℝ)) := by
              linarith [show (K_tot : ℝ) * (320000 : ℝ) ^ K_tot * C_bStep / (n : ℝ) = (K_tot : ℝ) * (320000 : ℝ) ^ K_tot * C_bStep * (1 / (n : ℝ)) by ring]
        _ ≤ _ := mul_le_mul_of_nonneg_left hInvN (by positivity)
    have hTri := abs_add_le (((P_Q1 / P_Q0) - 1) * B1) (B1 - B0)
    linarith
  refine ⟨hPQBStep, hPQBDiff, ?_⟩
  set scalePref : ℝ := ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) *
      (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) * P_Q0
  have hScalePrefNN : 0 ≤ scalePref := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)) hPQ0Pos.le
  have hScalePrefLe : scalePref ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
    dsimp only [scalePref, P_Q0]; unfold stkResVScale
    have hFl := (stkResGeoEnv_pos (RB2 := RB2) hn3 hm r).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Finset.prod_nonneg fun _ _ => by positivity)) hPQ0Pos.le
  have hVRef0Eq : stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j = scalePref * B0 := by
    dsimp only [scalePref, P_Q0, B0]; unfold stkResVRef
    have hPl : (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
        (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) * (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i))) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
    have hOp : (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) =
        (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) := Finset.prod_mul_distrib
    rw [hPl, hOp]; ring
  have hVRef1Eq : stkResVRef hn M_dir RB2 hm D₀ p.Mstk r (j + 1) = scalePref * ((P_Q1 / P_Q0) * B1) := by
    dsimp only [scalePref, B1]; unfold stkResVRef
    have hPl : (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
        (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) * (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
    have hOp : (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i))) =
        (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i)) * P_Q1 := Finset.prod_mul_distrib
    rw [hPl, hOp]; field_simp [hPQ0Pos.ne'] <;> ring
  rw [hVRef1Eq, hVRef0Eq,
    show scalePref * ((P_Q1 / P_Q0) * B1) - scalePref * B0 - (-hExit + hCre + hPro) * (scalePref * B0) =
      scalePref * ((P_Q1 / P_Q0) * B1 - B0 - (-hExit + hCre + hPro) * B0) by ring,
    abs_mul, abs_of_nonneg hScalePrefNN]
  calc scalePref * |(P_Q1 / P_Q0) * B1 - B0 - (-hExit + hCre + hPro) * B0|
      ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j * (C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) :=
        mul_le_mul hScalePrefLe hPQBStep (abs_nonneg _) (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r j).le
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
/-- Exact one-step linear approximation of `stkResVRef` and exact one-step lower bound on `stkResBarrierExact`! -/
theorem stkResBarrierExact_and_vRef_step_bounds (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (M_dir : ℕ) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ)) :
    ∃ (C_step : ℝ) (N_step : ℕ), 0 ≤ C_step ∧ ∃ (_hN3 : 3 ≤ N_step),
      ∀ (n : ℕ) (_hnGe : N_step ≤ n),
        ∀ (RB2 m_micro D₀ j : ℕ) (hm : 0 < m_micro)
          (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk),
          let hn : 0 < n := by omega
          let N := Nat.floor (certMass * (n : ℝ))
          stkResKAct (N := N) q r < j → j < N →
          (∀ i ∈ r.template.nonRootPlacedSlots,
            paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) →
          let hExit := stkResHExit hn M_dir RB2 r j
          let hCre := stkResCreateLin r j
          let hPro := stkResPromoLin r j
          let vRef0 := stkResVRef hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j
          let vRef1 := stkResVRef hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r (j + 1)
          let vSc0 := stkResVScale hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j
          let vScEx0 := stkResVScaleExact hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j
          let fV0 := stkResFV q n r.pathLen j
          let W0 := stkResWCrit q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j
          (∀ i ∈ r.template.nonRootPlacedSlots, 0 < concreteRhoCell n j (band3RegionResCell (r.template.region i))) ∧
          (∀ i ∈ r.template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0,
            r.template.sig i d = true → 0 < concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) ∧
          |vRef1 - vRef0 - (-hExit + hCre + hPro) * vRef0| ≤
            C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0 ∧
          ∃ θLogDeriv : ℝ, 0 ≤ θLogDeriv ∧
            (20 * (q.Mfac : ℝ) * (conPsiEff + certScheduleBaseActual.uMax + certScheduleBaseActual.Cdir) * Real.log (n : ℝ) ≤ θLogDeriv ∨
             ((r.template.nonRootOpenSlots.card : ℝ) + 1) * conPsiEff * (conBeta0Inv * stkResPostGV q r j) ≤
               0.25 * certScheduleBaseActual.c0 * fV0) ∧
            (certScheduleBaseActual.c0 * (Real.log (n : ℝ) / (n : ℝ)) - hExit + hCre + hPro) * (fV0 * vScEx0) +
              (2 * (certScheduleBaseActual.c0 * Real.log (n : ℝ) + θLogDeriv + conK2Post q -
                    (r.template.nonRootState1Count : ℝ) * certScheduleBaseActual.Cdir) / (n : ℝ) - 2 * hExit) * W0 -
              C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (vSc0 + W0) ≤
              stkResBarrierExact q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r (j + 1) -
                stkResBarrierExact q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j := by
  let p := certScheduleBaseActual
  set D_nat := Fintype.card (PaperBand1DirIdx p.R0)
  set D_R : ℝ := (D_nat : ℝ)
  set K_op : ℕ := 2 * p.Mstk + 1
  set K_tot : ℕ := 3 * p.Mstk + 1
  set c_cap : ℝ := 0.45 * certEpsDir
  set L_b1 : ℝ := p.uMax + 1
  set C_deltaQ : ℝ := conPsiEff + certAlphaDiscStepLip + 1
  set C_Q1 : ℝ := C_deltaQ ^ 2 / 2 + certAlphaDiscStepLip / 2
  set C_Qquad : ℝ := (K_op : ℝ) ^ 2 * C_deltaQ ^ 2 + (K_op : ℝ) * C_Q1
  set C_e1 : ℝ := 4 * L_b1 ^ 2 / c_cap
  set C_stepB : ℝ := 2 * L_b1 / c_cap + C_e1
  set C_metz : ℝ := D_R * C_e1 + (D_R * C_stepB) ^ 2
  set C_bStep : ℝ := max (160000 : ℝ) (D_R * p.Cdir + C_metz)
  set C_Bquad : ℝ := (K_tot : ℝ) ^ 2 * ((320000 : ℝ) ^ K_tot) * C_bStep ^ 2 + (K_op : ℝ) * ((320000 : ℝ) ^ K_tot) * C_metz
  set C_PQB : ℝ := C_Qquad * ((320000 : ℝ) ^ K_tot) + C_Bquad +
      ((K_op : ℝ) * C_deltaQ) * ((K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep)
  set C_T1extra : ℝ := p.c0 * (((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * ((320000 : ℝ) ^ K_tot))
  set C_W : ℝ := 2 * ((K_op : ℝ) * (C_Q1 + 2 * C_deltaQ ^ 2) + (K_op : ℝ) * D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3))
  set C_step : ℝ := C_PQB + C_T1extra + C_W
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  rcases stkRes_postGV_two_regime_dichotomy q hQD M_dir hM hDiv80k hMSize with ⟨N_reg, hNreg3, hDich⟩
  -- Thresholds for `stkResFV ≤ 1` (`(egloL n)^15 * Bstk^Mstk * n^{-eta1/8} ≤ 1`) and step smallness:
  have hN_fv : ∃ N_fv : ℕ, 3 ≤ N_fv ∧ ∀ n ≥ N_fv,
      (egloL n) ^ 15 * (q.Bstk : ℝ) ^ p.Mstk * (n : ℝ) ^ (-(p.eta1 / 8)) ≤ 1 := by
    have hExpPos : 0 < p.eta1 / 8 := by have := p.eta1_pos; positivity
    have hLim := (isLittleO_log_rpow_atTop (show (0 : ℝ) < p.eta1 / 120 by have := p.eta1_pos; positivity)).bound
      (show (0 : ℝ) < 1 / ((q.Bstk : ℝ) ^ p.Mstk + 1) by have : (0 : ℝ) < (q.Bstk : ℝ) := (by exact_mod_cast q.Bstk_pos); positivity)
    obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp hLim
    refine ⟨max 3 (Nat.ceil M0 + 1), le_max_left _ _, fun n hn => ?_⟩
    have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hB := hM0 (n : ℝ) (le_trans (Nat.le_ceil M0) (by exact_mod_cast (by omega : Nat.ceil M0 ≤ n)))
    simp only [Real.norm_eq_abs, abs_of_nonneg hLogPos.le, abs_of_nonneg (Real.rpow_nonneg hnPos.le _)] at hB
    have hSq : (egloL n) ^ 15 ≤ (Real.log (n : ℝ)) ^ 8 := by
      have hL1 : 1 ≤ egloL n := egloL_ge_one (by omega)
      have hSqE : (egloL n) ^ 2 = Real.log (n : ℝ) := egloL_sq_eq_log (by omega)
      calc (egloL n) ^ 15 ≤ (egloL n) ^ 16 := pow_le_pow_right₀ hL1 (by decide)
        _ = ((egloL n) ^ 2) ^ 8 := by ring
        _ = (Real.log (n : ℝ)) ^ 8 := by rw [hSqE]
    have hPow8 : (Real.log (n : ℝ)) ^ 8 ≤ (1 / ((q.Bstk : ℝ) ^ p.Mstk + 1)) ^ 8 * (n : ℝ) ^ (p.eta1 / 15) := by
      have hP := pow_le_pow_left₀ hLogPos.le hB 8
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (p.eta1 / 120)) 8, ← Real.rpow_mul hnPos.le,
          show p.eta1 / 120 * (8 : ℕ) = p.eta1 / 15 by ring] at hP
      exact hP
    have hInv8 : (1 / ((q.Bstk : ℝ) ^ p.Mstk + 1)) ^ 8 * (q.Bstk : ℝ) ^ p.Mstk ≤ 1 := by
      have hB0 : (0 : ℝ) < (q.Bstk : ℝ) ^ p.Mstk := by have : (0 : ℝ) < (q.Bstk : ℝ) := (by exact_mod_cast q.Bstk_pos); positivity
      have hLe1 : 1 / ((q.Bstk : ℝ) ^ p.Mstk + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hP : (1 / ((q.Bstk : ℝ) ^ p.Mstk + 1)) ^ 8 ≤ 1 / ((q.Bstk : ℝ) ^ p.Mstk + 1) := by
        simpa [pow_one] using pow_le_pow_of_le_one (by positivity) hLe1 (by decide : 1 ≤ 8)
      calc _ ≤ (1 / ((q.Bstk : ℝ) ^ p.Mstk + 1)) * (q.Bstk : ℝ) ^ p.Mstk := mul_le_mul_of_nonneg_right hP hB0.le
        _ = (q.Bstk : ℝ) ^ p.Mstk / ((q.Bstk : ℝ) ^ p.Mstk + 1) := by ring
        _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hRpow : (n : ℝ) ^ (p.eta1 / 15) * (n : ℝ) ^ (-(p.eta1 / 8)) ≤ 1 := by
      rw [← Real.rpow_add hnPos]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by have := p.eta1_pos; linarith)
    have hB0 : 0 ≤ (q.Bstk : ℝ) ^ p.Mstk := by positivity
    calc (egloL n) ^ 15 * (q.Bstk : ℝ) ^ p.Mstk * (n : ℝ) ^ (-(p.eta1 / 8))
        ≤ ((1 / ((q.Bstk : ℝ) ^ p.Mstk + 1)) ^ 8 * (n : ℝ) ^ (p.eta1 / 15)) * (q.Bstk : ℝ) ^ p.Mstk * (n : ℝ) ^ (-(p.eta1 / 8)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans hSq hPow8) hB0) (Real.rpow_pos_of_pos hnPos _).le
      _ = ((1 / ((q.Bstk : ℝ) ^ p.Mstk + 1)) ^ 8 * (q.Bstk : ℝ) ^ p.Mstk) * ((n : ℝ) ^ (p.eta1 / 15) * (n : ℝ) ^ (-(p.eta1 / 8))) := by ring
      _ ≤ 1 * 1 := mul_le_mul hInv8 hRpow (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hN_small : ∃ N_sm : ℕ, 3 ≤ N_sm ∧ ∀ n ≥ N_sm,
      C_deltaQ * Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 4 ∧
      (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) ∧
      8 * (p.uMax + 1) ≤ (0.225 * certEpsDir) * (n : ℝ) ∧
      2 * (p.uMax + 1) * Real.log (n : ℝ) ≤ (n : ℝ) ∧
      max 40000 (Real.exp (10 / (0.45 * certEpsDir))) ≤ Real.log (n : ℝ) ∧
      2 * certMassDen ≤ n := by
    have hR : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun x => by simp
    have hT : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      hR.comp tendsto_natCast_atTop_atTop
    have hCpos : 0 < C_deltaQ := by unfold C_deltaQ certAlphaDiscStepLip; linarith [conPsiEff_ge_two]
    have hEps1 : 0 < min (1 / (4 * C_deltaQ)) (1 / (2 * (p.uMax + 1))) := by have : 0 < p.uMax + 1 := (by linarith [p.huMax_ge1]); positivity
    rcases Metric.tendsto_atTop.mp hT _ hEps1 with ⟨Na, hNa⟩
    rcases exists_N_const_le_log_pow (max 40000 (Real.exp (10 / (0.45 * certEpsDir)))) 1 with ⟨Nb, hNb, hLogB⟩
    let Nc : ℕ := max (2 * certMassDen)
      (max (Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)))
           (Nat.ceil (8 * (p.uMax + 1) / (0.225 * certEpsDir))))
    refine ⟨max (max Na Nb) (max 3 Nc), le_trans (le_max_left _ _) (le_max_right _ _), fun n hn => ?_⟩
    have hn3 : 3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hDist := hNa n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) hnPos.le)] at hDist
    have h1 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / (4 * C_deltaQ) := le_trans hDist.le (min_le_left _ _)
    have h2 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / (2 * (p.uMax + 1)) := le_trans hDist.le (min_le_right _ _)
    refine ⟨?_, ?_, ?_, ?_, by simpa only [pow_one] using hLogB n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))⟩
    · rw [mul_div_assoc]
      calc C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) ≤ C_deltaQ * (1 / (4 * C_deltaQ)) := mul_le_mul_of_nonneg_left h1 hCpos.le
        _ = 1 / 4 := by field_simp [hCpos.ne']
    · have hDenPos : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir := by positivity
      have hCeil : ((Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))))
      have := (div_le_iff₀ hDenPos).mp (le_trans (Nat.le_ceil _) hCeil); linarith
    · have hDenPos : (0 : ℝ) < 0.225 * certEpsDir := by positivity
      have hCeil : ((Nat.ceil (8 * (p.uMax + 1) / (0.225 * certEpsDir)) : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))))
      have := (div_le_iff₀ hDenPos).mp (le_trans (Nat.le_ceil _) hCeil); linarith
    · rw [div_le_div_iff₀ hnPos (by have := p.huMax_ge1; positivity)] at h2; linarith
  rcases hN_fv with ⟨N_fv, _, hFvLe1⟩
  rcases hN_small with ⟨N_sm, hNsm3, hSmall⟩
  have hCstep0 : 0 ≤ C_step := by
    dsimp only [C_step, C_PQB, C_T1extra, C_W, C_Qquad, C_Bquad, C_Q1, C_metz, C_e1, c_cap]
    have : 0 ≤ C_deltaQ := by unfold C_deltaQ certAlphaDiscStepLip; linarith [conPsiEff_ge_two]
    have : 0 ≤ C_bStep := le_trans (by norm_num) (le_max_left _ _)
    have : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
    have := p.c0_pos; positivity
  refine ⟨C_step, max (max N_reg N_sm) N_fv, hCstep0, le_trans hNreg3 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro n hnGe RB2 m_micro D₀ j hm r hn N hkActLt hjN hPlLive hExit hCre hPro vRef0 vRef1 vSc0 vScEx0 fV0 W0
  have hnReg : N_reg ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnGe
  have hnSm : N_sm ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnGe
  have hnFv : N_fv ≤ n := le_trans (le_max_right _ _) hnGe
  have hn3 : 3 ≤ n := le_trans hNreg3 hnReg
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hSm := hSmall n hnSm
  have hLogBig16 : max 16 (Real.exp (10 / (0.45 * certEpsDir))) ≤ Real.log (n : ℝ) :=
    max_le (by linarith [le_trans (le_max_left _ _) hSm.2.2.2.2.1]) (le_trans (le_max_right _ _) hSm.2.2.2.2.1)
  have hInvN2 : (1 : ℝ) / (n : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith only [hLogGe1]) (by positivity)
  have hOpCard : r.template.nonRootOpenSlots.card ≤ K_op :=
    le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; have := r.len.2; dsimp only [K_op, p] at this ⊢; omega)
  rcases hDich n hnReg r hkActLt hjN hPlLive with ⟨hRhoPos, hBetaPos, θLogDeriv, hθ0, hAmpStep, hRegime⟩
  have hPQB := stkRes_PQB_oneStep_approx (RB2 := RB2) hM hDiv80k hMSize hn3 hm hSm.1 hSm.2.1 hjN r hRhoPos hBetaPos
  set P_Q0 := ∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))
  set P_Q1 := ∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i))
  set B0 := (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i))) *
    (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i))
  set B1 := (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))) *
    (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i))
  have hPQB1 : |(P_Q1 / P_Q0) * B1 - B0 - (-hExit + hCre + hPro) * B0| ≤
      C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := hPQB.1
  have hPQB2 : |(P_Q1 / P_Q0) * B1 - B0| ≤
      ((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * ((320000 : ℝ) ^ K_tot) * (Real.log (n : ℝ) / (n : ℝ)) := hPQB.2.1
  have hPQ0Pos : 0 < P_Q0 := Finset.prod_pos fun _ _ => Real.exp_pos _
  have hVSc0Pos := stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r j
  have hVRefBound : |vRef1 - vRef0 - (-hExit + hCre + hPro) * vRef0| ≤ C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0 := by
    have hCLe : C_PQB ≤ C_step := by
      have hT1W : 0 ≤ C_T1extra + C_W := by
        dsimp only [C_T1extra, C_W, C_Q1]
        have : 0 ≤ C_deltaQ := by unfold C_deltaQ certAlphaDiscStepLip; linarith [conPsiEff_ge_two]
        have : 0 ≤ C_bStep := le_trans (by norm_num) (le_max_left _ _)
        have : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
        have := p.c0_pos; positivity
      dsimp only [C_step]; linarith only [hT1W]
    exact le_trans hPQB.2.2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (by positivity)) hVSc0Pos.le)
  -- Step 1: Lower bound on `fV1 * vScEx1 - fV0 * vScEx0`:
  set fV1 := stkResFV q n r.pathLen (j + 1)
  set vScEx1 := stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r (j + 1)
  have hFV0Pos : 0 < fV0 := mul_pos (stkCV_pos q (n := n) (by omega) r.pathLen) (egloEClock_pos p n j)
  have hFV0Le1 : fV0 ≤ 1 := by
    dsimp only [fV0]; unfold stkResFV stkCV
    have hB1 : (1 : ℝ) ≤ (q.Bstk : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp q.Bstk_pos)
    have hPowLe : (q.Bstk : ℝ) ^ (p.Mstk - r.pathLen) ≤ (q.Bstk : ℝ) ^ p.Mstk := pow_le_pow_right₀ hB1 (Nat.sub_le _ _)
    have hEHi : egloEClock p n j ≤ (n : ℝ) ^ (-(p.eta1 / 8)) :=
      (egloEClock_bounds p (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hjN.le)).2.1
    have hL15 : 0 ≤ (egloL n) ^ 15 := pow_nonneg (egloL_pos (by omega : 2 ≤ n)).le 15
    have hBpow : 0 ≤ (q.Bstk : ℝ) ^ p.Mstk := by positivity
    exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hPowLe hL15) hEHi (egloEClock_pos _ _ _).le (mul_nonneg hL15 hBpow)) (hFvLe1 n hnFv)
  have hFVRat : fV1 / fV0 = Real.exp (p.c0 * (Real.log (n : ℝ) / (n : ℝ))) := by
    dsimp only [fV1, fV0]; unfold stkResFV egloEClock eClock egloPsiStep
    have hCVne : stkCV q n r.pathLen ≠ 0 := (stkCV_pos q (n := n) (by omega) r.pathLen).ne'
    rw [mul_div_mul_left _ _ hCVne, ← Real.exp_sub]; congr 1; push_cast; field_simp [hnPos.ne'] <;> ring
  have hFVRatGe : 1 + p.c0 * (Real.log (n : ℝ) / (n : ℝ)) ≤ fV1 / fV0 := by
    rw [hFVRat]; linarith [Real.add_one_le_exp (p.c0 * (Real.log (n : ℝ) / (n : ℝ)))]
  have hVScEx0Eq : vScEx0 = vSc0 * B0 := by
    dsimp only [vScEx0, vSc0, B0]; rw [stkResVScaleExact_eq_prod]; unfold stkResVScale
    have hPl : (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
        (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) * (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i))) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
    have hOp : (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) =
        (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i)) * P_Q0 := Finset.prod_mul_distrib
    rw [hPl, hOp]; dsimp only [P_Q0]; ring
  have hVScEx1Eq : vScEx1 = vSc0 * ((P_Q1 / P_Q0) * B1) := by
    dsimp only [vScEx1, vSc0, B1]; rw [stkResVScaleExact_eq_prod]; unfold stkResVScale
    have hPl : (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
        (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) * (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
    have hOp : (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i))) =
        (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i)) * P_Q1 := Finset.prod_mul_distrib
    rw [hPl, hOp]
    change _ = ((((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
      stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r) *
      (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) * P_Q0) * ((P_Q1 / P_Q0) * _)
    field_simp [hPQ0Pos.ne'] <;> ring
  have hT1Lower : (p.c0 * (Real.log (n : ℝ) / (n : ℝ)) - hExit + hCre + hPro) * (fV0 * vScEx0) -
      (C_PQB + C_T1extra) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0 ≤ fV1 * vScEx1 - fV0 * vScEx0 := by
    have hVScEx1NN : 0 ≤ vScEx1 := by
      rw [hVScEx1Eq]; refine mul_nonneg hVSc0Pos.le (mul_nonneg (div_nonneg (Finset.prod_pos fun _ _ => Real.exp_pos _).le hPQ0Pos.le) ?_)
      refine mul_nonneg (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg _ _) (Finset.prod_nonneg fun _ _ => ?_)
      unfold band1SigProbStep band1SigProbStepGen; refine Finset.prod_nonneg fun _ _ => ?_
      split_ifs
      · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
      · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
    have hF1Ge : fV0 * (1 + p.c0 * (Real.log (n : ℝ) / (n : ℝ))) ≤ fV1 := by rw [← le_div_iff₀' hFV0Pos]; exact hFVRatGe
    have hStep1 : fV0 * (1 + p.c0 * (Real.log (n : ℝ) / (n : ℝ))) * vScEx1 - fV0 * vScEx0 ≤ fV1 * vScEx1 - fV0 * vScEx0 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_right hF1Ge hVScEx1NN) _
    have hDiffLo : (-hExit + hCre + hPro) * B0 - C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) ≤ (P_Q1 / P_Q0) * B1 - B0 := by
      linarith only [(abs_le.mp hPQB1).1]
    have hCrossLo : -(C_T1extra * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) ≤
        (p.c0 * (Real.log (n : ℝ) / (n : ℝ))) * ((P_Q1 / P_Q0) * B1 - B0) := by
      have hM := mul_le_mul_of_nonneg_left (abs_le.mp hPQB2).1 (show 0 ≤ p.c0 * (Real.log (n : ℝ) / (n : ℝ)) by have := p.c0_pos; positivity)
      dsimp only [C_T1extra]
      linarith only [hM, show p.c0 * (Real.log (n : ℝ) / (n : ℝ)) *
          (-(((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * (320000 : ℝ) ^ K_tot * (Real.log (n : ℝ) / (n : ℝ)))) =
        -(p.c0 * (((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * (320000 : ℝ) ^ K_tot) *
          ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) by ring]
    have hDecomp : fV0 * (1 + p.c0 * (Real.log (n : ℝ) / (n : ℝ))) * vScEx1 - fV0 * vScEx0 =
        p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (fV0 * vScEx0) +
        fV0 * vSc0 * (((P_Q1 / P_Q0) * B1 - B0) + (p.c0 * (Real.log (n : ℝ) / (n : ℝ))) * ((P_Q1 / P_Q0) * B1 - B0)) := by
      rw [hVScEx1Eq, hVScEx0Eq]; ring
    rw [hDecomp] at hStep1
    have hErrFV : fV0 * vSc0 * ((C_PQB + C_T1extra) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) ≤
        (C_PQB + C_T1extra) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0 := by
      have hNN : 0 ≤ (C_PQB + C_T1extra) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0 := by
        dsimp only [C_T1extra, C_PQB, C_Qquad, C_Bquad, C_metz, C_e1, c_cap, C_Q1]
        have : 0 ≤ C_deltaQ := by unfold C_deltaQ certAlphaDiscStepLip; linarith [conPsiEff_ge_two]
        have : 0 ≤ C_bStep := le_trans (by norm_num) (le_max_left _ _)
        have : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
        have := p.c0_pos; positivity
      have hM := mul_le_mul_of_nonneg_right hFV0Le1 hNN
      linarith only [hM]
    have hMulInner := mul_le_mul_of_nonneg_left (add_le_add hDiffLo hCrossLo) (mul_nonneg hFV0Pos.le hVSc0Pos.le)
    have hMainEq : fV0 * vSc0 * ((-hExit + hCre + hPro) * B0) = (-hExit + hCre + hPro) * (fV0 * vScEx0) := by
      rw [hVScEx0Eq]; ring
    linarith only [hStep1, hErrFV, hMulInner, hMainEq]
  -- Step 2: Exponential lower bound on `2 * W_crit(j+1) - 2 * W_crit(j)`:
  set W1 := stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r (j + 1)
  have hW0Pos : 0 < W0 := (stkResWCrit_compare_full (RB2 := RB2) q hQD hn3 hM hDiv80k hMSize hSm.2.1 hm hjN.le r).1
  let δQ : Fin (2 * r.pathLen + 1) → ℝ := fun i =>
    let c := band3RegionResCell (r.template.region i)
    concreteHLowMax p.C0 p.uMax p.eta1 n j +
    concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ))
  let sumR : ℝ := ∑ i ∈ r.template.nonRootOpenSlots, ∑ d : PaperBand1DirIdx p.R0,
      band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)
  have hHExitEq : hExit = (∑ i ∈ r.template.nonRootOpenSlots, δQ i) + sumR := by
    dsimp only [hExit, stkResHExit, δQ, sumR]; rw [← Finset.sum_add_distrib]
  have hWLower : (2 * (p.c0 * Real.log (n : ℝ) + θLogDeriv + conK2Post q - (r.template.nonRootState1Count : ℝ) * p.Cdir) / (n : ℝ) -
      2 * hExit - C_W * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) * W0 ≤ 2 * W1 - 2 * W0 := by
    have hEClk : egloEClock p n (j + 1) = Real.exp (p.c0 * Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j := by
      unfold egloEClock eClock egloPsiStep; rw [← Real.exp_add]; congr 1; push_cast; field_simp [hnPos.ne'] <;> ring
    have hExpK2 : Real.exp (conK2Post q * (((j + 1 : ℕ) : ℝ) / (n : ℝ))) =
        Real.exp (conK2Post q / (n : ℝ)) * Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) := by
      rw [← Real.exp_add]; congr 1; push_cast; field_simp [hnPos.ne'] <;> ring
    have hRhoAdd : (∏ i ∈ r.template.nonRootPlacedSlots, (concreteRhoCell n j (band3RegionResCell (r.template.region i)) + 1)) ≤
        (∏ i ∈ r.template.nonRootPlacedSlots, (concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i)) + 1)) :=
      Finset.prod_le_prod₀ (fun i _ => by linarith [concreteRhoCell_nonneg (n := n) j (band3RegionResCell (r.template.region i))]) fun i hi => by
        linarith [(concreteRhoCell_step_props hSm.2.2.2.2.2 (le_trans (le_max_left _ _) hSm.2.2.2.2.1) hjN _ (hPlLive i hi)).2.1.1]
    have hBetaAdd : Real.exp (-((r.template.nonRootState1Count : ℝ) * p.Cdir / (n : ℝ))) *
        (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d + 1)) ≤
        (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          (concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d + 1)) := by
      have hOne : ∀ i ∈ r.template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx p.R0,
          Real.exp (-(p.Cdir / (n : ℝ))) * (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d + 1) ≤
          concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d + 1 := fun i _ d => by
        have hStep := (band1Beta1_step_props q hn hM hDiv80k hMSize hSm.2.1 hLogBig16 hSm.2.2.1 hSm.2.2.2.1 hjN
          (band3RegionResCell (r.template.region i)) d).2.1.1
        set y := (p.uMax + 1) / (n : ℝ)
        have huPos : 0 ≤ p.uMax + 1 := by linarith only [p.huMax_ge1]
        have hy0 : 0 ≤ y := div_nonneg huPos hnPos.le
        have hyHalf : y ≤ 1 / 2 := by
          dsimp only [y]; rw [div_le_iff₀ hnPos]
          have h1 := mul_le_mul_of_nonneg_left hLogGe1 (show 0 ≤ 2 * (p.uMax + 1) by linarith only [huPos])
          linarith only [h1, hSm.2.2.2.1]
        have h2yLe : y + 2 * y ^ 2 ≤ p.Cdir / (n : ℝ) := by
          have hsq : y * y ≤ y * (1 / 2) := mul_le_mul_of_nonneg_left hyHalf hy0
          have h1 : y + 2 * y ^ 2 ≤ 2 * y := by linarith only [hsq, show y ^ 2 = y * y by ring]
          have h2 : 2 * (p.uMax + 1) ≤ p.Cdir := by
            unfold ScheduleBase.Cdir; rw [le_div_iff₀ p.hepsDir_pos]
            have h3 := mul_le_mul_of_nonneg_left p.hepsDir_le1 (show 0 ≤ 2 * (p.uMax + 1) by linarith only [huPos])
            linarith only [h3, huPos]
          exact le_trans h1 (by dsimp only [y]; rw [show 2 * ((p.uMax + 1) / (n : ℝ)) = 2 * (p.uMax + 1) / (n : ℝ) by ring]; exact div_le_div_of_nonneg_right h2 hnPos.le)
        have hExpLe : Real.exp (-(p.Cdir / (n : ℝ))) ≤ 1 - y :=
          le_trans (Real.exp_le_exp.mpr (by linarith only [h2yLe])) (stk_exp_neg_quad_le_one_sub hy0 hyHalf)
        have hB0NN : 0 ≤ concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d := concreteBeta1Cell_nonneg M_dir n j _ _
        have hM := mul_le_mul_of_nonneg_right hExpLe (add_nonneg hB0NN zero_le_one)
        have hNegY : -(certScheduleBaseActual.uMax + 1) / (n : ℝ) = -y := by dsimp only [y, p]; ring
        rw [hNegY] at hStep
        have hyB0 : 0 ≤ y * concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d := mul_nonneg hy0 hB0NN
        have hAlg : (1 - y) * (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d + 1) =
            concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d -
            y * concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d + 1 - y := by ring
        linarith only [hStep, hM, hAlg, hyB0]
      unfold Band3PathTemplateRes.nonRootState1Count
      rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (Real.exp_pos _).le
          (Finset.prod_nonneg fun d _ => by linarith [concreteBeta1Cell_nonneg M_dir n j (band3RegionResCell (r.template.region i)) d])) fun i hi => ?_
      have hExpC : Real.exp (-((Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true).card * p.Cdir / (n : ℝ))) =
          ∏ _d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true), Real.exp (-(p.Cdir / (n : ℝ))) := by
        rw [← Real.exp_sum, Finset.sum_const, nsmul_eq_mul]; congr 1; ring
      rw [hExpC, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun d _ => mul_nonneg (Real.exp_pos _).le
          (by linarith [concreteBeta1Cell_nonneg M_dir n j (band3RegionResCell (r.template.region i)) d])) fun d _ => hOne i hi d
    have hPQExp : Real.exp (-(∑ i ∈ r.template.nonRootOpenSlots, δQ i) -
        (K_op : ℝ) * (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) * P_Q0 ≤ P_Q1 := by
      have hEachQ : ∀ i ∈ r.template.nonRootOpenSlots,
          Real.exp (-(δQ i + (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2))) ≤
          concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) /
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i)) := fun i _ => by
        set c := band3RegionResCell (r.template.region i)
        set qR := concreteQSlCell hn M_dir RB2 (j + 1) c / concreteQSlCell hn M_dir RB2 j c
        set errQ := certAlphaDiscStepLip * Real.log (n : ℝ) / (2 * (n : ℝ) ^ 2)
        have hApp := concreteQSlHat_step_ratio_sub_approx hn3 p.R0 M_dir RB2 p.C0_pos.le (le_trans zero_le_one p.huMax_ge1) p.eta1_pos.le j c
        have hδ0 : 0 ≤ δQ i := by
          dsimp only [δQ]; unfold concreteHLowMax
          have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos
          have := concreteAlphaDiscDerivBarGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c; positivity
        have hδLe : δQ i ≤ conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) := by
          dsimp only [δQ]; unfold concreteHLowMax conPsiEff
          have hA := concreteCellAlphaBarGen_le_const hn3 p.R0 M_dir RB2 hjN.le c
          have hDC : 0 ≤ D_R * p.Cdir := mul_nonneg (Nat.cast_nonneg _) p.Cdir_pos.le
          have hAM := mul_le_mul_of_nonneg_right hA (div_nonneg hLogPos.le hnPos.le)
          linarith [show 20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ) / (n : ℝ) =
            (20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) by ring,
            show (0 : ℝ) ≤ (D_R * p.Cdir + 2) * (Real.log (n : ℝ) / (n : ℝ)) by positivity]
        have hErr1 : errQ ≤ certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) := by
          dsimp only [errQ]; have hLip0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
          have h2n : (n : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
            have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            nlinarith only [h1]
          calc _ ≤ certAlphaDiscStepLip * Real.log (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_left (by positivity) hnPos h2n
            _ = _ := by ring
        have hErrQLe : errQ ≤ (certAlphaDiscStepLip / 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
          dsimp only [errQ]; have hLip0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
          have hLogSq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe1]
          calc _ = (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / (n : ℝ) ^ 2) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLogSq (by positivity)) (by positivity)
        have hSumδErr : δQ i + errQ ≤ C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) := by
          dsimp only [C_deltaQ]; linarith only [hδLe, hErr1, show 0 ≤ 1 * (Real.log (n : ℝ) / (n : ℝ)) by positivity]
        have hAppB : |(1 : ℝ) - qR - δQ i| ≤ C_Q1 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
          have hSq : (δQ i + errQ) ^ 2 / 2 ≤ (C_deltaQ ^ 2 / 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
            have hErr0 : 0 ≤ errQ := by unfold errQ certAlphaDiscStepLip; positivity
            have hP := pow_le_pow_left₀ (add_nonneg hδ0 hErr0) hSumδErr 2
            rw [mul_pow, div_pow] at hP; linarith only [hP]
          dsimp only [C_Q1]
          exact le_trans hApp (by linarith only [hErrQLe, hSq])
        set g : ℝ → ℝ := fun x => concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid)
          (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c x
        have hQuad := left_integral_error (g := g) (h := 1 / (n : ℝ)) (L := certAlphaDiscStepLip) (by positivity)
          ((concreteAlphaDiscDerivBarStepGen_continuous hn p.R0 M_dir RB2 j c).continuousOn)
          (fun x hx => concreteAlphaDiscDerivBarStepGen_bounds hn3 p.R0 M_dir RB2 j c hx.1)
        have hg0 : g 0 = concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c :=
          concreteAlphaDiscDerivBarStepGen_zero _ _ _ _ hn p.R0 M_dir RB2 j c
        set Δα : ℝ := ((∫ x in (0 : ℝ)..(1 / (n : ℝ)), g x) + 20 * p.C0 * p.uMax * p.eta1 / (n : ℝ)) * Real.log (n : ℝ)
        have hRatEq : qR = Real.exp (-Δα) := by
          dsimp only [qR, Δα, g]; unfold concreteQSlCell concreteQSlHatGen concreteAlphaTotGen
          rw [← Real.exp_sub]; congr 1; rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; ring
        have hΔ0 : 0 ≤ Δα := mul_nonneg (add_nonneg (intervalIntegral.integral_nonneg (by positivity) fun x hx =>
            concreteAlphaDiscDerivBarStepGen_nonneg _ _ _ _ hn _ _ _ j c hx.1)
          (by have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity)) hLogPos.le
        have hΔHi : Δα ≤ δQ i + errQ := by
          dsimp only [Δα, δQ, errQ]; unfold concreteHLowMax
          have hI := hQuad.2; rw [hg0] at hI
          have hMul := mul_le_mul_of_nonneg_right hI hLogPos.le
          have hE1 : (1 / (n : ℝ)) * concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c * Real.log (n : ℝ) +
              20 * p.C0 * p.uMax * p.eta1 / (n : ℝ) * Real.log (n : ℝ) =
              20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ) / (n : ℝ) +
              concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ)) := by ring
          have hE2 : certAlphaDiscStepLip * (1 / (n : ℝ)) ^ 2 / 2 * Real.log (n : ℝ) =
              certAlphaDiscStepLip * Real.log (n : ℝ) / (2 * (n : ℝ) ^ 2) := by field_simp [hnPos.ne']
          linarith
        have hE1 : (certAlphaDiscStepLip / 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) ≤ (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); dsimp only [C_Q1]; linarith [sq_nonneg C_deltaQ]
        rw [hRatEq]; apply Real.exp_le_exp.mpr; linarith
      rw [← le_div_iff₀ hPQ0Pos, show P_Q1 / P_Q0 = ∏ i ∈ r.template.nonRootOpenSlots,
          (concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) /
           concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) from by dsimp [P_Q1, P_Q0]; rw [← Finset.prod_div_distrib]]
      have hProdExp : Real.exp (-(∑ i ∈ r.template.nonRootOpenSlots, δQ i) -
            (r.template.nonRootOpenSlots.card : ℝ) * (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) =
          ∏ i ∈ r.template.nonRootOpenSlots, Real.exp (-(δQ i + (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2))) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
        have hS : ∑ i ∈ r.template.nonRootOpenSlots, (δQ i + (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) =
            (∑ i ∈ r.template.nonRootOpenSlots, δQ i) +
            (r.template.nonRootOpenSlots.card : ℝ) * ((C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [hS]; exact congrArg Real.exp (by ring)
      have hMonoExp : Real.exp (-(∑ i ∈ r.template.nonRootOpenSlots, δQ i) -
            (K_op : ℝ) * (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) ≤
          Real.exp (-(∑ i ∈ r.template.nonRootOpenSlots, δQ i) -
            (r.template.nonRootOpenSlots.card : ℝ) * (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have hNN : 0 ≤ (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by dsimp only [C_Q1]; unfold certAlphaDiscStepLip; positivity
        have hM := mul_le_mul_of_nonneg_right (show (r.template.nonRootOpenSlots.card : ℝ) ≤ (K_op : ℝ) by exact_mod_cast hOpCard) hNN
        linarith only [hM, show (r.template.nonRootOpenSlots.card : ℝ) * ((C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) = (r.template.nonRootOpenSlots.card : ℝ) * (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) by ring, show (K_op : ℝ) * ((C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) = (K_op : ℝ) * (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) by ring]
      exact le_trans hMonoExp (by rw [hProdExp]; exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hEachQ)
    have hB0Exp : Real.exp (-sumR - (K_op : ℝ) * D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) *
        stkBeta0Prod r j ≤ stkBeta0Prod r (j + 1) := by
      have hEachB0 : ∀ i ∈ r.template.nonRootOpenSlots,
          Real.exp (-(∑ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) -
            D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) *
          (∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = false),
            band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) ≤
          ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = false),
            band1Beta0Step M_dir n (j + 1) d.1 ((band3RegionResCell (r.template.region i)).band1Band d) := fun i _ => by
        set S0 := Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = false)
        have hS0Le : ∑ d ∈ S0, band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) ≤
            ∑ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => band1BlockTargetRate_nonneg _ _ _ _ _
        have hCardS0 : (S0.card : ℝ) ≤ D_R := by dsimp only [D_R, D_nat]; exact_mod_cast Finset.card_le_univ S0
        have hProdS0 : Real.exp (-(∑ d ∈ S0, (band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) +
              (L_b1 / (n : ℝ)) ^ 2 / (0.225 * certEpsDir) ^ 3))) *
            (∏ d ∈ S0, band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) ≤
            ∏ d ∈ S0, band1Beta0Step M_dir n (j + 1) d.1 ((band3RegionResCell (r.template.region i)).band1Band d) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) fun d _ =>
            (band1Beta1_step_props q hn hM hDiv80k hMSize hSm.2.1 hLogBig16 hSm.2.2.1 hSm.2.2.2.1 hjN (band3RegionResCell (r.template.region i)) d).2.2.2.1
        have hExpCmp : Real.exp (-(∑ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) -
              D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) ≤
            Real.exp (-(∑ d ∈ S0, (band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) +
              (L_b1 / (n : ℝ)) ^ 2 / (0.225 * certEpsDir) ^ 3))) := by
          apply Real.exp_le_exp.mpr
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have h1 : (S0.card : ℝ) * ((L_b1 / (n : ℝ)) ^ 2 / (0.225 * certEpsDir) ^ 3) ≤
              D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
            have hEq : (L_b1 / (n : ℝ)) ^ 2 / (0.225 * certEpsDir) ^ 3 = (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * (1 / (n : ℝ) ^ 2) := by ring
            rw [hEq, ← mul_assoc]; exact mul_le_mul (mul_le_mul_of_nonneg_right hCardS0 (by positivity)) hInvN2 (by positivity) (by positivity)
          linarith
        exact le_trans (mul_le_mul_of_nonneg_right hExpCmp (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) hProdS0
      unfold stkBeta0Prod
      have hOuter : Real.exp (-sumR - (r.template.nonRootOpenSlots.card : ℝ) * D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) *
          (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = false),
            band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) ≤
          ∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = false),
            band1Beta0Step M_dir n (j + 1) d.1 ((band3RegionResCell (r.template.region i)).band1Band d) := by
        have hEqE : Real.exp (-sumR - (r.template.nonRootOpenSlots.card : ℝ) * D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) =
            ∏ i ∈ r.template.nonRootOpenSlots, Real.exp (-(∑ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) -
              D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) := by
          rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul]
          dsimp only [sumR]
          exact congrArg Real.exp (by
            have h1 : ∀ a b c d e : ℝ, -a - b * c * d * e = -a - b * (c * d * e) := fun _ _ _ _ _ => by ring
            exact h1 _ _ _ _ _)
        rw [hEqE, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) hEachB0
      have hExpM : Real.exp (-sumR - (K_op : ℝ) * D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) ≤
          Real.exp (-sumR - (r.template.nonRootOpenSlots.card : ℝ) * D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have hNN : 0 ≤ D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by positivity
        have hM := mul_le_mul_of_nonneg_right (show (r.template.nonRootOpenSlots.card : ℝ) ≤ (K_op : ℝ) by exact_mod_cast hOpCard) hNN
        linarith only [hM, show (r.template.nonRootOpenSlots.card : ℝ) * (D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) = (r.template.nonRootOpenSlots.card : ℝ) * D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) by ring, show (K_op : ℝ) * (D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) = (K_op : ℝ) * D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) by ring]
      exact le_trans (mul_le_mul_of_nonneg_right hExpM (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) hOuter
    set X_exp : ℝ := (p.c0 * Real.log (n : ℝ) + θLogDeriv + conK2Post q - (r.template.nonRootState1Count : ℝ) * p.Cdir) / (n : ℝ) -
        hExit - (C_W / 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)
    have hW1Ge : Real.exp X_exp * W0 ≤ W1 := by
      have hSplitW : ∀ k', stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k' =
          (conBeta0Inv * stkCV q n r.pathLen * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
            (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
              stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r) *
            (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) *
          egloEClock p n k' * Real.exp (conK2Post q * ((k' : ℝ) / (n : ℝ))) *
          ((∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k' (band3RegionResCell (r.template.region i)))) *
           (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k' (band3RegionResCell (r.template.region i)) d))) *
          (∏ i ∈ r.template.nonRootPlacedSlots, (concreteRhoCell n k' (band3RegionResCell (r.template.region i)) + 1)) *
          (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
            (concreteBeta1Cell M_dir n k' (band3RegionResCell (r.template.region i)) d + 1)) *
          (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k' (band3RegionResCell (r.template.region i))) *
          stkBeta0Prod r k' := fun k' => by
        unfold stkResWCrit stkResPostGVVScaleExact stkResVScale
        simp only [Finset.prod_mul_distrib]; ring
      dsimp only [W0, W1]; rw [hSplitW j, hSplitW (j + 1)]
      have hPrefNN : 0 ≤ conBeta0Inv * stkCV q n r.pathLen * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
          (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
            stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r) *
          (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) := by
        have hEnvPos := stkResGeoEnv_pos (RB2 := RB2) hn3 hm r
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg conBeta0Inv_pos.le (stkCV_pos q (n := n) (by omega) r.pathLen).le)
          (Real.rpow_pos_of_pos (egloL_pos (by omega)) _).le)
          (add_nonneg (Nat.cast_nonneg _) hEnvPos.le))
          (Finset.prod_nonneg fun _ _ => by positivity)
      have hExpSum : Real.exp X_exp =
          Real.exp (p.c0 * Real.log (n : ℝ) / (n : ℝ)) *
          Real.exp (conK2Post q / (n : ℝ)) *
          Real.exp (θLogDeriv / (n : ℝ)) *
          Real.exp (-((r.template.nonRootState1Count : ℝ) * p.Cdir / (n : ℝ))) *
          Real.exp (-(∑ i ∈ r.template.nonRootOpenSlots, δQ i) - (K_op : ℝ) * (C_Q1 + 2 * C_deltaQ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) *
          Real.exp (-sumR - (K_op : ℝ) * D_R * (L_b1 ^ 2 / (0.225 * certEpsDir) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) := by
        simp only [← Real.exp_add]; congr 1; dsimp only [X_exp, C_W]; rw [hHExitEq]; ring
      rw [hExpSum, hEClk, hExpK2]
      have hM1 := mul_le_mul hAmpStep hRhoAdd (Finset.prod_nonneg fun _ _ => add_nonneg (concreteRhoCell_nonneg (n := n) j _) zero_le_one)
        (mul_nonneg (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le) (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le))
      have hM2 := mul_le_mul hM1 hBetaAdd
        (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => add_nonneg (concreteBeta1Cell_nonneg M_dir n j _ _) zero_le_one))
        (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le) (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le))
          (Finset.prod_nonneg fun _ _ => add_nonneg (concreteRhoCell_nonneg (n := n) (j + 1) _) zero_le_one))
      have hM3 := mul_le_mul hM2 hPQExp (mul_nonneg (Real.exp_pos _).le hPQ0Pos.le)
        (mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le) (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le))
          (Finset.prod_nonneg fun _ _ => add_nonneg (concreteRhoCell_nonneg (n := n) (j + 1) _) zero_le_one))
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => add_nonneg (concreteBeta1Cell_nonneg M_dir n (j + 1) _ _) zero_le_one))
      have hM4 := mul_le_mul hM3 hB0Exp (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le) (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (localAmp_pos _ _ _).le))
          (Finset.prod_nonneg fun _ _ => add_nonneg (concreteRhoCell_nonneg (n := n) (j + 1) _) zero_le_one))
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => add_nonneg (concreteBeta1Cell_nonneg M_dir n (j + 1) _ _) zero_le_one))
          (Finset.prod_pos fun _ _ => Real.exp_pos _).le)
      have hM5 := mul_le_mul_of_nonneg_left hM4 (mul_nonneg (mul_nonneg (mul_nonneg hPrefNN (Real.exp_pos (p.c0 * Real.log (n : ℝ) / (n : ℝ))).le) (egloEClock_pos p n j).le)
        (mul_nonneg (Real.exp_pos (conK2Post q / (n : ℝ))).le (Real.exp_pos (conK2Post q * ((j : ℝ) / (n : ℝ)))).le))
      exact le_trans (le_of_eq (by ring)) (le_trans hM5 (le_of_eq (by ring)))
    have hExp1 : 1 + X_exp ≤ Real.exp X_exp := by linarith only [Real.add_one_le_exp X_exp]
    have hMulW := le_trans (mul_le_mul_of_nonneg_right hExp1 hW0Pos.le) hW1Ge
    have hAlg : (2 * (p.c0 * Real.log (n : ℝ) + θLogDeriv + conK2Post q - (r.template.nonRootState1Count : ℝ) * p.Cdir) / (n : ℝ) -
        2 * hExit - C_W * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) * W0 = 2 * ((1 + X_exp) * W0 - W0) := by
      dsimp only [X_exp]; ring
    linarith only [hMulW, hAlg]
  refine ⟨hRhoPos, hBetaPos, hVRefBound, θLogDeriv, hθ0, hRegime, ?_⟩
  have hDiffB : stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) -
      stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j =
      (fV1 * vScEx1 - fV0 * vScEx0) + (2 * W1 - 2 * W0) := by
    unfold stkResBarrierExact; dsimp only [fV1, fV0, vScEx1, vScEx0, W1, W0]; ring
  rw [hDiffB]
  have hCWLe : C_W ≤ C_step := by
    have hNN : 0 ≤ C_PQB + C_T1extra := by
      dsimp only [C_T1extra, C_PQB, C_Qquad, C_Bquad, C_metz, C_e1, c_cap, C_Q1]
      have : 0 ≤ C_deltaQ := by unfold C_deltaQ certAlphaDiscStepLip; linarith [conPsiEff_ge_two]
      have : 0 ≤ C_bStep := le_trans (by norm_num) (le_max_left _ _)
      have : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
      have := p.c0_pos; positivity
    dsimp only [C_step]; linarith only [hNN]
  have hCT1Le : C_PQB + C_T1extra ≤ C_step := by
    have hNN : 0 ≤ C_W := by
      dsimp only [C_W, C_Q1]; unfold certAlphaDiscStepLip
      have : 0 ≤ C_deltaQ := by unfold C_deltaQ certAlphaDiscStepLip; linarith [conPsiEff_ge_two]
      positivity
    dsimp only [C_step]; linarith only [hNN]
  have hE1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCT1Le (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) hVSc0Pos.le
  have hE2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCWLe (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) hW0Pos.le
  linarith


/-! #### 4c. Child Constructors, `stkCgeoMin` Crushing, `StkTrackAt` & Pointwise `band3DelProb` Extraction -/

/-- Replace the template of a `StkResIdx` (preserving `root` and `len`). -/
@[reducible] def StkResIdx.withTemplate {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk)
    (T' : Band3PathTemplateRes R0 M_dir m_micro D₀ (r.len.1 + 1)) :
    StkResIdx n R0 M_dir m_micro D₀ M_stk :=
  ⟨r.root, r.len, T'⟩

lemma StkResIdx.withTemplate_geo_eq {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk)
    (T' : Band3PathTemplateRes R0 M_dir m_micro D₀ (r.len.1 + 1))
    (hReg : T'.region = r.template.region) :
    stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk (r.withTemplate T') =
      stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r := by
  unfold stkGeoRealizationsRes
  congr 1; funext f
  unfold IsStkGeoPathRes; dsimp only [StkResIdx.withTemplate]; rw [hReg]

/-- Creation child `stkResUnplace r j_mid σ`: turns placed midpoint `j_mid` back into an open vertex with signature `σ`. -/
@[reducible] noncomputable def stkResUnplace {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk)
    (j_mid : Fin (r.len.1 + 1)) (σ : Band1StateSig R0) :
    StkResIdx n R0 M_dir m_micro D₀ M_stk :=
  r.withTemplate
    { midPlaced := Function.update r.template.midPlaced j_mid false
      region := r.template.region
      sig := Function.update r.template.sig (midSlot j_mid) σ }

/-- Promotion child `stkResDemoteSig r i d`: flips Band-1 signature of open slot `i` at direction `d` from `true` to `false`. -/
@[reducible] noncomputable def stkResDemoteSig {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk)
    (i : Fin (2 * (r.len.1 + 1) + 1)) (d : PaperBand1DirIdx R0) :
    StkResIdx n R0 M_dir m_micro D₀ M_stk :=
  r.withTemplate
    { midPlaced := r.template.midPlaced
      region := r.template.region
      sig := Function.update r.template.sig i (Function.update (r.template.sig i) d false) }

/-- Macro-tail envelope `stkResMacroize r`: preserves slots `0, 1, 2` and replaces every slot `i ≥ 3`
    by its enclosing macro refined cell `(Sum.inl c_i, none)`! -/
@[reducible] def stkResMacroize {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) :
    StkResIdx n R0 M_dir m_micro D₀ M_stk :=
  r.withTemplate
    { midPlaced := r.template.midPlaced
      region := fun i =>
        if 3 ≤ i.1 then (Sum.inl (band3RegionResCellSub (r.template.region i)), none)
        else r.template.region i
      sig := r.template.sig }
  where
    band3RegionResCellSub (reg : Band3RegionRes R0 M_dir m_micro D₀) :
        {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir} :=
      match reg.1 with
      | Sum.inl c => c
      | Sum.inr B => B.1

lemma stkResUnplace_isMacroTail {n R0 M_dir m_micro D₀ M_stk : ℕ}
    {r : StkResIdx n R0 M_dir m_micro D₀ M_stk} (hMT : IsMacroTailStkIdx r)
    (j_mid : Fin (r.len.1 + 1)) (σ : Band1StateSig R0) :
    IsMacroTailStkIdx (stkResUnplace r j_mid σ) := hMT

lemma stkResDemoteSig_isMacroTail {n R0 M_dir m_micro D₀ M_stk : ℕ}
    {r : StkResIdx n R0 M_dir m_micro D₀ M_stk} (hMT : IsMacroTailStkIdx r)
    (i : Fin (2 * (r.len.1 + 1) + 1)) (d : PaperBand1DirIdx R0) :
    IsMacroTailStkIdx (stkResDemoteSig r i d) := hMT

lemma stkResMacroize_isMacroTail {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) :
    IsMacroTailStkIdx (stkResMacroize r) := fun i hi => by
  unfold stkResMacroize StkResIdx.withTemplate; dsimp only; rw [if_pos hi]; exact ⟨rfl, rfl⟩

lemma stkResMacroize_region_cell {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) (i : Fin (2 * (r.len.1 + 1) + 1)) :
    band3RegionResCell ((stkResMacroize r).template.region i) = band3RegionResCell (r.template.region i) := by
  unfold stkResMacroize StkResIdx.withTemplate; dsimp only
  split_ifs
  · rcases r.template.region i with ⟨c | ⟨c, ix, iy⟩, _⟩ <;> rfl
  · rfl

lemma stkResMacroize_rawCount_ge {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) :
    stkResRawCount hn R0 M_dir RB2 hm D₀ M_stk r st ≤
      stkResRawCount hn R0 M_dir RB2 hm D₀ M_stk (stkResMacroize r) st := by
  have hSub : stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r ⊆
      stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk (stkResMacroize r) := by
    intro f hf
    rw [stkGeoRealizationsRes, Finset.mem_filter] at hf
    rw [stkGeoRealizationsRes, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hf.2 with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, fun i hi0 => ?_, h4, h5, h6⟩
    have hMem := h3 i hi0
    unfold stkResMacroize StkResIdx.withTemplate; dsimp only
    split_ifs
    · have hSubPts := band3RegionResPts_subset_cell hn R0 M_dir hm D₀ (r.template.region i) hMem
      have hEqCell : (stkResMacroize.band3RegionResCellSub (r.template.region i)).1 = band3RegionResCell (r.template.region i) := by
        rcases r.template.region i with ⟨c | ⟨c, ix, iy⟩, _⟩ <;> rfl
      unfold band3RegionResPts band3RegionPts; dsimp only; rw [hEqCell]; exact hSubPts
    · exact hMem
  unfold stkResRawCount
  exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by split_ifs <;> norm_num)

set_option maxHeartbeats 1600000 in
/-- Exact slot-set, `vRef`, `vScaleExact`, and `W_crit` ratios for `stkResUnplace r j_mid σ`! -/
lemma stkResUnplace_props (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 m_micro D₀ M_stk : ℕ} (hn : 0 < n) (hm : 0 < m_micro)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (j_mid : Fin (r.len.1 + 1)) (hPl : r.template.midPlaced j_mid = true) (σ : Band1StateSig certScheduleBaseActual.R0)
    (k : ℕ) :
    let p := certScheduleBaseActual
    let i := midSlot j_mid
    let r' := stkResUnplace r j_mid σ
    let c := band3RegionResCell (r.template.region i)
    let ρ := concreteRhoCell n k c
    let stateWt : ℝ :=
      (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k c d) *
          (concreteBeta1Cell M_dir n k c d + 1)) *
      (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
        band1Beta0Step M_dir n k d.1 (c.band1Band d))
    i ∈ r.template.nonRootPlacedSlots ∧
    r'.template.nonRootPlacedSlots = r.template.nonRootPlacedSlots.erase i ∧
    r'.template.nonRootOpenSlots = insert i r.template.nonRootOpenSlots ∧
    i ∉ r.template.nonRootOpenSlots ∧
    stkResVScale hn M_dir RB2 hm D₀ M_stk r' k =
      ((n : ℝ) * concreteQSlCell hn M_dir RB2 k c) * stkResVScale hn M_dir RB2 hm D₀ M_stk r k ∧
    (0 < ρ →
      stkResVRef hn M_dir RB2 hm D₀ M_stk r' k =
        ((n : ℝ) / ρ) * (band1SigProbStep M_dir n k c σ * concreteQSlCell hn M_dir RB2 k c) *
          stkResVRef hn M_dir RB2 hm D₀ M_stk r k ∧
      stkResVScaleExact hn M_dir RB2 hm D₀ M_stk r' k =
        ((n : ℝ) / ρ) * (band1SigProbStep M_dir n k c σ * concreteQSlCell hn M_dir RB2 k c) *
          stkResVScaleExact hn M_dir RB2 hm D₀ M_stk r k) ∧
    stkResWCrit q hn M_dir RB2 hm D₀ M_stk r' k =
      ((n : ℝ) * concreteQSlCell hn M_dir RB2 k c) *
        (stateWt / (localAmp (conK1Post q) (Real.log (n : ℝ)) ρ * (ρ + 1))) *
        stkResWCrit q hn M_dir RB2 hm D₀ M_stk r k := by
  intro p i r' c ρ stateWt
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hi0 : i.1 ≠ 0 := by dsimp only [i, midSlot]; omega
  have hiPl : i ∈ r.template.nonRootPlacedSlots :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hPl⟩, hi0⟩
  have hiNotOp : i ∉ r.template.nonRootOpenSlots := fun h => by
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    rw [Band3PathTemplateRes.isPlaced_midSlot, hPl] at h1; cases h1
  have hGeoEq : stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r' = stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r :=
    r.withTemplate_geo_eq hn p.R0 M_dir RB2 hm D₀ M_stk _ rfl
  have hFlEq : stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ M_stk r' = stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ M_stk r := rfl
  have hIsPl : ∀ x : Fin (2 * (r.len.1 + 1) + 1),
      r'.template.isPlaced x = if x = i then false else r.template.isPlaced x := fun x => by
    by_cases hx : x = i
    · subst hx; rw [if_pos rfl]
      dsimp only [r', i, stkResUnplace, StkResIdx.withTemplate]
      rw [Band3PathTemplateRes.isPlaced_midSlot]; dsimp only
      exact Function.update_self _ _ _
    · rw [if_neg hx]
      dsimp only [r', stkResUnplace, StkResIdx.withTemplate]
      unfold Band3PathTemplateRes.isPlaced
      by_cases hOdd : x.1 % 2 = 1
      · rw [dif_pos hOdd, dif_pos hOdd]
        have hNe : (⟨x.1 / 2, by have := x.2; omega⟩ : Fin (r.len.1 + 1)) ≠ j_mid := fun h =>
          hx (Fin.ext (by have := congrArg Fin.val h; dsimp only [i, midSlot] at this ⊢; omega))
        exact Function.update_of_ne hNe false r.template.midPlaced
      · rw [dif_neg hOdd, dif_neg hOdd]
  have hPlEq : r'.template.nonRootPlacedSlots = r.template.nonRootPlacedSlots.erase i := by
    ext x
    simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hIsPl]
    by_cases hx : x = i
    · subst hx; simp
    · simp [hx]
  have hOpEq : r'.template.nonRootOpenSlots = insert i r.template.nonRootOpenSlots := by
    ext x
    simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hIsPl]
    by_cases hx : x = i
    · subst hx; simp [hi0]
    · simp [hx]
  have hVScEq : stkResVScale hn M_dir RB2 hm D₀ M_stk r' k =
      ((n : ℝ) * concreteQSlCell hn M_dir RB2 k c) * stkResVScale hn M_dir RB2 hm D₀ M_stk r k := by
    unfold stkResVScale
    have hRegEq : ∀ x, r'.template.region x = r.template.region x := fun _ => rfl
    rw [hGeoEq, hFlEq, hPlEq, hOpEq]
    erw [Finset.prod_insert hiNotOp]
    try simp_rw [hRegEq]
    have hPlSplit := (Finset.mul_prod_erase r.template.nonRootPlacedSlots (fun _ => (1 : ℝ) / (n : ℝ)) hiPl).symm
    rw [hPlSplit]; dsimp only [c]
    field_simp [hnPos.ne'] <;> ring
  refine ⟨hiPl, hPlEq, hOpEq, hiNotOp, hVScEq, ?_, ?_⟩
  · intro hRhoPos
    have hSigOther : ∀ x ∈ r.template.nonRootOpenSlots, r'.template.sig x = r.template.sig x := fun x hx => by
      have hNe : x ≠ i := fun h => hiNotOp (h ▸ hx)
      exact Function.update_of_ne hNe σ r.template.sig
    have hOpProd : ∏ x ∈ r'.template.nonRootOpenSlots,
          band1SigProbStep M_dir n k (band3RegionResCell (r'.template.region x)) (r'.template.sig x) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region x)) =
        (band1SigProbStep M_dir n k c σ * concreteQSlCell hn M_dir RB2 k c) *
        ∏ x ∈ r.template.nonRootOpenSlots,
          band1SigProbStep M_dir n k (band3RegionResCell (r.template.region x)) (r.template.sig x) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region x)) := by
      rw [hOpEq]; erw [Finset.prod_insert hiNotOp]
      have hAtI : r'.template.sig i = σ := by dsimp only [r', i, stkResUnplace, StkResIdx.withTemplate]; exact Function.update_self _ _ _
      have hRegEq : ∀ x, r'.template.region x = r.template.region x := fun _ => rfl
      rw [hAtI]; try simp_rw [hRegEq]; dsimp only [c]
      congr 1; exact Finset.prod_congr rfl fun x hx => by rw [hSigOther x hx]
    have hPlProd : ∏ x ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region x)) / (n : ℝ) =
        (ρ / (n : ℝ)) * ∏ x ∈ r'.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r'.template.region x)) / (n : ℝ) := by
      have hRegEq : ∀ x, r'.template.region x = r.template.region x := fun _ => rfl
      rw [hPlEq]; try simp_rw [hRegEq]; exact (Finset.mul_prod_erase r.template.nonRootPlacedSlots _ hiPl).symm
    constructor
    · unfold stkResVRef; rw [hGeoEq, hOpProd, hPlProd]; field_simp [hnPos.ne', hRhoPos.ne'] <;> ring
    · rw [stkResVScaleExact_eq_prod, stkResVScaleExact_eq_prod, hGeoEq, hFlEq, hOpProd, hPlProd]
      field_simp [hnPos.ne', hRhoPos.ne'] <;> ring
  · have hDenPos : 0 < localAmp (conK1Post q) (Real.log (n : ℝ)) ρ * (ρ + 1) :=
      mul_pos (localAmp_pos _ _ _) (by linarith [concreteRhoCell_nonneg (n := n) k c])
    have hSigOther : ∀ x ∈ r.template.nonRootOpenSlots, r'.template.sig x = r.template.sig x := fun x hx => by
      have hNe : x ≠ i := fun h => hiNotOp (h ▸ hx)
      exact Function.update_of_ne hNe σ r.template.sig
    have hAtI : r'.template.sig i = σ := by dsimp only [r', i, stkResUnplace, StkResIdx.withTemplate]; exact Function.update_self _ _ _
    have hPlEqProd :
        (∏ x ∈ r.template.nonRootPlacedSlots,
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region x))) *
            (concreteRhoCell n k (band3RegionResCell (r.template.region x)) + 1)) =
        (localAmp (conK1Post q) (Real.log (n : ℝ)) ρ * (ρ + 1)) *
        (∏ x ∈ r'.template.nonRootPlacedSlots,
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r'.template.region x))) *
            (concreteRhoCell n k (band3RegionResCell (r'.template.region x)) + 1)) := by
      rw [hPlEq]
      exact (Finset.mul_prod_erase r.template.nonRootPlacedSlots
        (fun x => localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region x))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region x)) + 1)) hiPl).symm
    have hB1Split : (∏ x ∈ r'.template.nonRootOpenSlots,
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r'.template.sig x d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r'.template.region x)) d) *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r'.template.region x)) d + 1)) =
        (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k c d) *
            (concreteBeta1Cell M_dir n k c d + 1)) *
        (∏ x ∈ r.template.nonRootOpenSlots,
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig x d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d) *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d + 1)) := by
      rw [hOpEq, Finset.prod_insert hiNotOp, hAtI]; dsimp only [c]
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun x hx => by simp only [hSigOther x hx]; rfl)
    have hB0Split : stkBeta0Prod r' k =
        (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
          band1Beta0Step M_dir n k d.1 (c.band1Band d)) * stkBeta0Prod r k := by
      unfold stkBeta0Prod; rw [hOpEq, Finset.prod_insert hiNotOp, hAtI]; dsimp only [c]
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun x hx => by simp only [hSigOther x hx]; rfl)
    have hPathEq : r'.pathLen = r.pathLen := rfl
    have hCancel : (stateWt / (localAmp (conK1Post q) (Real.log (n : ℝ)) ρ * (ρ + 1))) *
        (localAmp (conK1Post q) (Real.log (n : ℝ)) ρ * (ρ + 1)) = stateWt :=
      div_mul_cancel₀ stateWt hDenPos.ne'
    unfold stkResWCrit stkResPostGVVScaleExact; dsimp only
    rw [hPathEq, hVScEq, hB1Split, hB0Split, hPlEqProd]
    set Dρ : ℝ := localAmp (conK1Post q) (Real.log (n : ℝ)) ρ * (ρ + 1)
    set B1i : ℝ := ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
      localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k c d) *
        (concreteBeta1Cell M_dir n k c d + 1)
    set B0i : ℝ := ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
      band1Beta0Step M_dir n k d.1 (c.band1Band d)
    have hStEq : stateWt = B1i * B0i := rfl
    calc conBeta0Inv * (stkCV q n r.pathLen * egloEClock certScheduleBaseActual n k *
            egloL n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
            (∏ x ∈ r'.template.nonRootPlacedSlots,
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r'.template.region x))) *
                (concreteRhoCell n k (band3RegionResCell (r'.template.region x)) + 1)) *
            (B1i * ∏ x ∈ r.template.nonRootOpenSlots,
              ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig x d = true),
                localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d) *
                  (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d + 1)) *
            (((n : ℝ) * concreteQSlCell hn M_dir RB2 k c) * stkResVScale hn M_dir RB2 hm D₀ M_stk r k) *
            (B0i * stkBeta0Prod r k))
        = ((n : ℝ) * concreteQSlCell hn M_dir RB2 k c) * (B1i * B0i) *
            (conBeta0Inv * (stkCV q n r.pathLen * egloEClock certScheduleBaseActual n k *
              egloL n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
              (∏ x ∈ r'.template.nonRootPlacedSlots,
                localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r'.template.region x))) *
                  (concreteRhoCell n k (band3RegionResCell (r'.template.region x)) + 1)) *
              (∏ x ∈ r.template.nonRootOpenSlots,
                ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig x d = true),
                  localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d) *
                    (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d + 1)) *
              stkResVScale hn M_dir RB2 hm D₀ M_stk r k * stkBeta0Prod r k)) := by ring
      _ = ((n : ℝ) * concreteQSlCell hn M_dir RB2 k c) * ((stateWt / Dρ) * Dρ) *
            (conBeta0Inv * (stkCV q n r.pathLen * egloEClock certScheduleBaseActual n k *
              egloL n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
              (∏ x ∈ r'.template.nonRootPlacedSlots,
                localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r'.template.region x))) *
                  (concreteRhoCell n k (band3RegionResCell (r'.template.region x)) + 1)) *
              (∏ x ∈ r.template.nonRootOpenSlots,
                ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig x d = true),
                  localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d) *
                    (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d + 1)) *
              stkResVScale hn M_dir RB2 hm D₀ M_stk r k * stkBeta0Prod r k)) := by rw [← hStEq, hCancel]
      _ = _ := by ring

/-- Exact slot-set, `vRef`, `vScaleExact`, and `W_crit` ratios for `stkResDemoteSig r i d`! -/
lemma stkResDemoteSig_props (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 m_micro D₀ M_stk : ℕ} (hn : 0 < n) (hm : 0 < m_micro)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (i : Fin (2 * (r.len.1 + 1) + 1)) (hiOp : i ∈ r.template.nonRootOpenSlots)
    (d : PaperBand1DirIdx certScheduleBaseActual.R0) (hdT : r.template.sig i d = true)
    (k : ℕ) :
    let r' := stkResDemoteSig r i d
    let c := band3RegionResCell (r.template.region i)
    let β₁ := concreteBeta1Cell M_dir n k c d
    let β₀ := band1Beta0Step M_dir n k d.1 (c.band1Band d)
    r'.template.nonRootPlacedSlots = r.template.nonRootPlacedSlots ∧
    r'.template.nonRootOpenSlots = r.template.nonRootOpenSlots ∧
    stkResVScale hn M_dir RB2 hm D₀ M_stk r' k = stkResVScale hn M_dir RB2 hm D₀ M_stk r k ∧
    (0 < β₁ →
      stkResVRef hn M_dir RB2 hm D₀ M_stk r' k = (β₀ / β₁) * stkResVRef hn M_dir RB2 hm D₀ M_stk r k ∧
      stkResVScaleExact hn M_dir RB2 hm D₀ M_stk r' k = (β₀ / β₁) * stkResVScaleExact hn M_dir RB2 hm D₀ M_stk r k) ∧
    stkResWCrit q hn M_dir RB2 hm D₀ M_stk r' k =
      (β₀ / (localAmp (conK1Post q) (Real.log (n : ℝ)) β₁ * (β₁ + 1))) *
        stkResWCrit q hn M_dir RB2 hm D₀ M_stk r k := by
  intro r' c β₁ β₀
  have hGeoEq : stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r' =
      stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r :=
    r.withTemplate_geo_eq hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk _ rfl
  have hPlEq : r'.template.nonRootPlacedSlots = r.template.nonRootPlacedSlots := rfl
  have hOpEq : r'.template.nonRootOpenSlots = r.template.nonRootOpenSlots := rfl
  have hVScEq : stkResVScale hn M_dir RB2 hm D₀ M_stk r' k = stkResVScale hn M_dir RB2 hm D₀ M_stk r k := by
    unfold stkResVScale; rw [hGeoEq]; rfl
  have hSigOther : ∀ x ∈ r.template.nonRootOpenSlots, x ≠ i → r'.template.sig x = r.template.sig x := fun x _ hNe =>
    Function.update_of_ne hNe _ r.template.sig
  have hAtI : r'.template.sig i = Function.update (r.template.sig i) d false := Function.update_self i _ r.template.sig
  refine ⟨hPlEq, hOpEq, hVScEq, ?_, ?_⟩
  · intro hB1Pos
    have hSigRatio : band1SigProbStep M_dir n k c (r'.template.sig i) = (β₀ / β₁) * band1SigProbStep M_dir n k c (r.template.sig i) := by
      rw [hAtI]; unfold band1SigProbStep band1SigProbStepGen
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d),
          Function.update_self, if_neg Bool.false_ne_true, if_pos hdT]
      have hRest : ∏ x ∈ Finset.univ.erase d,
          (if Function.update (r.template.sig i) d false x = true then
            band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k x.1 (c.band1Band x)
          else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k x.1 (c.band1Band x)) =
          ∏ x ∈ Finset.univ.erase d,
          (if r.template.sig i x = true then
            band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k x.1 (c.band1Band x)
          else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k x.1 (c.band1Band x)) :=
        Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hRest]; change β₀ * _ = (β₀ / β₁) * (β₁ * _); field_simp [hB1Pos.ne']
    have hOpProd : ∏ x ∈ r.template.nonRootOpenSlots,
          band1SigProbStep M_dir n k (band3RegionResCell (r'.template.region x)) (r'.template.sig x) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region x)) =
        (β₀ / β₁) * ∏ x ∈ r.template.nonRootOpenSlots,
          band1SigProbStep M_dir n k (band3RegionResCell (r.template.region x)) (r.template.sig x) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region x)) := by
      rw [← Finset.mul_prod_erase _ _ hiOp, ← Finset.mul_prod_erase _ _ hiOp]
      have hRest : ∏ x ∈ r.template.nonRootOpenSlots.erase i,
          band1SigProbStep M_dir n k (band3RegionResCell (r'.template.region x)) (r'.template.sig x) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region x)) =
          ∏ x ∈ r.template.nonRootOpenSlots.erase i,
          band1SigProbStep M_dir n k (band3RegionResCell (r.template.region x)) (r.template.sig x) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region x)) :=
        Finset.prod_congr rfl fun x hx => by rw [hSigOther x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)]
      rw [hRest]
      change (band1SigProbStep M_dir n k c (r'.template.sig i) * concreteQSlCell hn M_dir RB2 k c) * _ =
        (β₀ / β₁) * ((band1SigProbStep M_dir n k c (r.template.sig i) * concreteQSlCell hn M_dir RB2 k c) * _)
      rw [hSigRatio]; ring
    have hFlEq : stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r' =
        stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r := rfl
    have hRegEq : ∀ x, r'.template.region x = r.template.region x := fun _ => rfl
    constructor
    · unfold stkResVRef; rw [hGeoEq]; erw [hPlEq, hOpEq, hOpProd]; try simp_rw [hRegEq]; ring
    · rw [stkResVScaleExact_eq_prod, stkResVScaleExact_eq_prod, hGeoEq, hFlEq]; erw [hPlEq, hOpEq, hOpProd]; try simp_rw [hRegEq]; ring
  · have hDenPos : 0 < localAmp (conK1Post q) (Real.log (n : ℝ)) β₁ * (β₁ + 1) :=
      mul_pos (localAmp_pos _ _ _) (by linarith [concreteBeta1Cell_nonneg M_dir n k c d])
    have hdMemT : d ∈ Finset.univ.filter (fun x : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i x = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdT⟩
    have hdNotMemF : d ∉ Finset.univ.filter (fun x : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i x = false) := fun h => by
      have h2 := (Finset.mem_filter.mp h).2; rw [hdT] at h2; exact Bool.noConfusion h2
    have hFltT : Finset.univ.filter (fun x : PaperBand1DirIdx certScheduleBaseActual.R0 => r'.template.sig i x = true) =
        (Finset.univ.filter (fun x : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i x = true)).erase d := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hAtI]
      by_cases hx : x = d
      · subst hx; simp
      · rw [Function.update_of_ne hx]; simp [hx]
    have hFltF : Finset.univ.filter (fun x : PaperBand1DirIdx certScheduleBaseActual.R0 => r'.template.sig i x = false) =
        insert d (Finset.univ.filter (fun x : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i x = false)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hAtI]
      by_cases hx : x = d
      · subst hx; simp
      · rw [Function.update_of_ne hx]; simp [hx]
    have hB1Prod : (∏ x ∈ r.template.nonRootOpenSlots,
          ∏ d' ∈ Finset.univ.filter (fun d' : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig x d' = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d') *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d' + 1)) =
        (localAmp (conK1Post q) (Real.log (n : ℝ)) β₁ * (β₁ + 1)) *
        (∏ x ∈ r.template.nonRootOpenSlots,
          ∏ d' ∈ Finset.univ.filter (fun d' : PaperBand1DirIdx certScheduleBaseActual.R0 => r'.template.sig x d' = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r'.template.region x)) d') *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r'.template.region x)) d' + 1)) := by
      rw [← Finset.mul_prod_erase _ _ hiOp, ← Finset.mul_prod_erase _ _ hiOp]
      have hRest : ∏ x ∈ r.template.nonRootOpenSlots.erase i,
          ∏ d' ∈ Finset.univ.filter (fun d' : PaperBand1DirIdx certScheduleBaseActual.R0 => r'.template.sig x d' = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r'.template.region x)) d') *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r'.template.region x)) d' + 1) =
          ∏ x ∈ r.template.nonRootOpenSlots.erase i,
          ∏ d' ∈ Finset.univ.filter (fun d' : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig x d' = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d') *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region x)) d' + 1) :=
        Finset.prod_congr rfl fun x hx => by rw [hSigOther x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)]
      rw [hRest, hFltT]; rw [← Finset.mul_prod_erase _ _ hdMemT]
      have hRegI : band3RegionResCell (r'.template.region i) = c := rfl
      simp_rw [hRegI]; dsimp only [β₁, c]; ring
    have hB0Prod : stkBeta0Prod r' k = β₀ * stkBeta0Prod r k := by
      unfold stkBeta0Prod
      have hEqOp : (∏ x ∈ r'.template.nonRootOpenSlots,
          ∏ d' ∈ Finset.univ.filter (fun d' : PaperBand1DirIdx certScheduleBaseActual.R0 => r'.template.sig x d' = false),
            band1Beta0Step M_dir n k d'.1 ((band3RegionResCell (r'.template.region x)).band1Band d')) =
          ∏ x ∈ r.template.nonRootOpenSlots,
          ∏ d' ∈ Finset.univ.filter (fun d' : PaperBand1DirIdx certScheduleBaseActual.R0 => r'.template.sig x d' = false),
            band1Beta0Step M_dir n k d'.1 ((band3RegionResCell (r'.template.region x)).band1Band d') := rfl
      rw [hEqOp, ← Finset.mul_prod_erase _ _ hiOp, ← Finset.mul_prod_erase _ _ hiOp]
      have hRest : ∏ x ∈ r.template.nonRootOpenSlots.erase i,
          ∏ d' ∈ Finset.univ.filter (fun d' : PaperBand1DirIdx certScheduleBaseActual.R0 => r'.template.sig x d' = false),
            band1Beta0Step M_dir n k d'.1 ((band3RegionResCell (r'.template.region x)).band1Band d') =
          ∏ x ∈ r.template.nonRootOpenSlots.erase i,
          ∏ d' ∈ Finset.univ.filter (fun d' : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig x d' = false),
            band1Beta0Step M_dir n k d'.1 ((band3RegionResCell (r.template.region x)).band1Band d') :=
        Finset.prod_congr rfl fun x hx => by rw [hSigOther x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)]
      rw [hRest, hFltF, Finset.prod_insert hdNotMemF]
      have hRegI : band3RegionResCell (r'.template.region i) = c := rfl
      simp_rw [hRegI]; dsimp only [β₀, c]; ring
    have hPlProdEq : (∏ x ∈ r'.template.nonRootPlacedSlots,
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r'.template.region x))) *
            (concreteRhoCell n k (band3RegionResCell (r'.template.region x)) + 1)) =
        ∏ x ∈ r.template.nonRootPlacedSlots,
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region x))) *
            (concreteRhoCell n k (band3RegionResCell (r.template.region x)) + 1) := rfl
    have hPathEq : r'.pathLen = r.pathLen := rfl
    have hCancel : (β₀ / (localAmp (conK1Post q) (Real.log (n : ℝ)) β₁ * (β₁ + 1))) *
        (localAmp (conK1Post q) (Real.log (n : ℝ)) β₁ * (β₁ + 1)) = β₀ :=
      div_mul_cancel₀ β₀ hDenPos.ne'
    unfold stkResWCrit stkResPostGVVScaleExact; dsimp only
    rw [hPathEq, hVScEq, hB0Prod, hPlProdEq]; erw [hOpEq]; rw [hB1Prod]
    set Dβ : ℝ := localAmp (conK1Post q) (Real.log (n : ℝ)) β₁ * (β₁ + 1)
    calc conBeta0Inv * (stkCV q n r.pathLen * egloEClock certScheduleBaseActual n k *
            egloL n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
            (∏ x ∈ r.template.nonRootPlacedSlots,
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region x))) *
                (concreteRhoCell n k (band3RegionResCell (r.template.region x)) + 1)) *
            (∏ x ∈ r.template.nonRootOpenSlots,
              ∏ d' ∈ Finset.univ.filter (fun d' : PaperBand1DirIdx certScheduleBaseActual.R0 => r'.template.sig x d' = true),
                localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r'.template.region x)) d') *
                  (concreteBeta1Cell M_dir n k (band3RegionResCell (r'.template.region x)) d' + 1)) *
            stkResVScale hn M_dir RB2 hm D₀ M_stk r k * (β₀ * stkBeta0Prod r k))
        = β₀ * (conBeta0Inv * (stkCV q n r.pathLen * egloEClock certScheduleBaseActual n k *
            egloL n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
            (∏ x ∈ r.template.nonRootPlacedSlots,
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region x))) *
                (concreteRhoCell n k (band3RegionResCell (r.template.region x)) + 1)) *
            (∏ x ∈ r.template.nonRootOpenSlots,
              ∏ d' ∈ Finset.univ.filter (fun d' : PaperBand1DirIdx certScheduleBaseActual.R0 => r'.template.sig x d' = true),
                localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r'.template.region x)) d') *
                  (concreteBeta1Cell M_dir n k (band3RegionResCell (r'.template.region x)) d' + 1)) *
            stkResVScale hn M_dir RB2 hm D₀ M_stk r k * stkBeta0Prod r k)) := by ring
      _ = ((β₀ / Dβ) * Dβ) * (conBeta0Inv * (stkCV q n r.pathLen * egloEClock certScheduleBaseActual n k *
            egloL n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
            (∏ x ∈ r.template.nonRootPlacedSlots,
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region x))) *
                (concreteRhoCell n k (band3RegionResCell (r.template.region x)) + 1)) *
            (∏ x ∈ r.template.nonRootOpenSlots,
              ∏ d' ∈ Finset.univ.filter (fun d' : PaperBand1DirIdx certScheduleBaseActual.R0 => r'.template.sig x d' = true),
                localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r'.template.region x)) d') *
                  (concreteBeta1Cell M_dir n k (band3RegionResCell (r'.template.region x)) d' + 1)) *
            stkResVScale hn M_dir RB2 hm D₀ M_stk r k * stkBeta0Prod r k)) := by rw [hCancel]
      _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- **DEPTH-1 BARRIER UPPER BOUND (ZERO `1/ρ` OR `1/β₁` BLOWUP!)**:
    For ALL sufficiently large `n` and EVERY depth-1 `r : StkResIdx` (`r.len.1 = 0`),
    `stkResBarrierExact q r j ≤ 320001 * stkResFV q n 1 j * stkResVScale r j`! -/
theorem stkResBarrierExact_depth1_le (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ)) :
    ∃ N_d1 : ℕ, 3 ≤ N_d1 ∧ ∀ n ≥ N_d1, ∀ (hn : 0 < n) (RB2 m_micro D₀ j : ℕ) (hm : 0 < m_micro),
      j ≤ Nat.floor (certMass * (n : ℝ)) →
      ∀ (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk),
        r.len.1 = 0 →
        stkResBarrierExact q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j ≤
          320001 * stkResFV q n 1 j * stkResVScale hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j := by
  let p := certScheduleBaseActual
  set C_w1 : ℝ := 2 * conBeta0Inv * Real.exp (2 * conK2Post q) * (320001 * Real.exp (conK1Post q)) ^ q.Mfac
  have hLogNeed : ∃ N1 : ℕ, 3 ≤ N1 ∧ ∀ n ≥ N1, C_w1 ^ 2 + 1 ≤ Real.log (n : ℝ) := by
    rcases exists_N_const_le_log_pow (C_w1 ^ 2 + 1) 1 with ⟨N1, hN1, h⟩
    exact ⟨N1, hN1, fun n hn => by simpa only [pow_one] using h n hn⟩
  rcases hLogNeed with ⟨N1, hN1, hLog1⟩
  let N_sn := Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) + 1
  refine ⟨max N1 N_sn, le_trans hN1 (le_max_left _ _), fun n hnGe hn RB2 m_micro D₀ j hm hjN r hr0 => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hnGe
  have hnSn : N_sn ≤ n := le_trans (le_max_right _ _) hnGe
  have hn3 : 3 ≤ n := le_trans hN1 hn1
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLPos : 0 < egloL n := egloL_pos (by omega)
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have hDenPos : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir := by unfold certEpsDir; norm_num
    have h1 := Nat.le_ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir))
    have h2 : (Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by dsimp only [N_sn] at hnSn; omega : Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) ≤ n)
    have := (div_le_iff₀ hDenPos).mp (le_trans h1 h2); linarith
  have hPath1 : r.pathLen = 1 := by unfold StkResIdx.pathLen; omega
  have hB0Le1 : stkBeta0Prod r j ≤ 1 := (stkBeta0Prod_bounds hn hM hDiv80k hMSize hnSize hjN r).2
  have hVSPos := stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r j
  have hFVPos : 0 < stkResFV q n 1 j := mul_pos (stkCV_pos q (n := n) (by omega) 1) (egloEClock_pos p n j)
  -- Part 1: `stkResVScaleExact r j ≤ 320000 * stkResVScale r j` (since `nonRootPlacedSlots.card ≤ 1`!):
  have hPlCard1 : r.template.nonRootPlacedSlots.card ≤ 1 := by
    rw [Band3PathTemplateRes.nonRootPlacedSlots_eq_placedSlots]
    exact le_trans r.template.placedSlots_card_le (by omega)
  have hVScExLe : stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r j ≤
      320000 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
    unfold stkResVScaleExact stkResVScaleFull
    have hP : ∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i)) ≤ 320000 := by
      calc _ ≤ ∏ _i ∈ r.template.nonRootPlacedSlots, (320000 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => concreteRhoCell_nonneg j _) fun _ _ => unifiedStepCellDensity_le hn hjN _
        _ = (320000 : ℝ) ^ r.template.nonRootPlacedSlots.card := Finset.prod_const _
        _ ≤ (320000 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hPlCard1
        _ = 320000 := pow_one _
    have hB : ∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
        concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n j _ _) fun _ _ =>
        Finset.prod_le_one₀ (fun _ _ => concreteBeta1Cell_nonneg M_dir n j _ _) fun _ _ => by
          unfold concreteBeta1Cell band1Beta1StepGen beta1Of
          exact stk_mul_exp_neg_le_one _
    have hM1 : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j *
        (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i))) *
        (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) ≤
        320000 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      have hP0 : 0 ≤ ∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i)) :=
        Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg j _
      have h1 := mul_le_mul_of_nonneg_left hP hVSPos.le
      have h2 := mul_le_of_le_one_right (mul_nonneg hVSPos.le hP0) hB
      linarith
    exact le_trans (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hVSPos.le (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg j _))
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n j _ _)) hB0Le1) hM1
  -- Part 2: `2 * stkResWCrit q r j ≤ stkResFV q n 1 j * stkResVScale r j`!
  have hFacLe : r.template.nonRootPlacedSlots.card + r.template.nonRootState1Count ≤ q.Mfac := by
    have hS1Le : r.template.nonRootState1Count ≤ (2 * p.Mstk + 1) * q.D := by
      unfold Band3PathTemplateRes.nonRootState1Count
      calc _ ≤ ∑ _i ∈ r.template.nonRootOpenSlots, q.D := Finset.sum_le_sum fun _ _ => le_trans (Finset.card_le_univ _) hQD
        _ = r.template.nonRootOpenSlots.card * q.D := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * p.Mstk + 1) * q.D := Nat.mul_le_mul_right q.D (le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; have := r.len.2; dsimp only [p] at this ⊢; omega))
    unfold ScheduleBase.DEMParams.Mfac
    have hM : (2 * q.D + 1) * (p.Mstk + 2) = p.Mstk + (2 * p.Mstk + 1) * q.D + (3 * q.D + 2) := by ring
    dsimp only [p] at *; omega
  have hTkLe2 : (j : ℝ) / (n : ℝ) ≤ 2 := by
    have h1 : (j : ℝ) ≤ certMass * (n : ℝ) := le_trans (Nat.cast_le.mpr hjN) (Nat.floor_le (by unfold certMass; positivity))
    rw [div_le_iff₀ hnPos]; nlinarith [show certMass ≤ 2 by unfold certMass; norm_num]
  have h2WLe : 2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r j ≤
      stkResFV q n 1 j * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
    unfold stkResWCrit stkResPostGVVScaleExact stkResFV
    rw [hPath1]
    have hP : (∏ i ∈ r.template.nonRootPlacedSlots,
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i))) *
            (concreteRhoCell n j (band3RegionResCell (r.template.region i)) + 1)) ≤
        (320001 * Real.exp (conK1Post q)) ^ r.template.nonRootPlacedSlots.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg j _) zero_le_one)) fun i _ => ?_
      have hLoc := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteRhoCell_nonneg (n := n) j (band3RegionResCell (r.template.region i)))).2
      have hR : concreteRhoCell n j (band3RegionResCell (r.template.region i)) ≤ 320000 :=
        unifiedStepCellDensity_le hn hjN (band3RegionResCell (r.template.region i))
      have hL0 := (localAmp_pos (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i)))).le
      have hR0 := concreteRhoCell_nonneg (n := n) j (band3RegionResCell (r.template.region i))
      nlinarith only [hLoc, hR, hL0, hR0, Real.exp_pos (conK1Post q)]
    have hB : (∏ i ∈ r.template.nonRootOpenSlots,
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) *
              (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d + 1)) ≤
        (320001 * Real.exp (conK1Post q)) ^ r.template.nonRootState1Count := by
      unfold Band3PathTemplateRes.nonRootState1Count
      rw [stk_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n j _ _) zero_le_one)) fun i _ => ?_
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n j _ _) zero_le_one)) fun d _ => ?_
      have hLoc := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteBeta1Cell_nonneg M_dir n j (band3RegionResCell (r.template.region i)) d)).2
      have hB1 : concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d ≤ 1 := by
        unfold concreteBeta1Cell band1Beta1StepGen beta1Of
        exact stk_mul_exp_neg_le_one _
      have hL0 := (localAmp_pos (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d)).le
      have hB0 := concreteBeta1Cell_nonneg M_dir n j (band3RegionResCell (r.template.region i)) d
      nlinarith only [hLoc, hB1, hL0, hB0, Real.exp_pos (conK1Post q)]
    have hBase1 : 1 ≤ 320001 * Real.exp (conK1Post q) := by have := Real.one_le_exp (conK1Post_pos q).le; linarith
    have hPB : (320001 * Real.exp (conK1Post q)) ^ r.template.nonRootPlacedSlots.card *
        (320001 * Real.exp (conK1Post q)) ^ r.template.nonRootState1Count ≤
        (320001 * Real.exp (conK1Post q)) ^ q.Mfac := by rw [← pow_add]; exact pow_le_pow_right₀ hBase1 hFacLe
    have hCLeL : C_w1 * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) ≤ 1 := by
      have hC0 : 0 ≤ C_w1 := by dsimp [C_w1]; have := conBeta0Inv_pos; positivity
      have hSq : (egloL n) ^ 2 = Real.log (n : ℝ) := egloL_sq_eq_log (by omega)
      have hCL : C_w1 ≤ egloL n := by nlinarith [hLog1 n hn1, sq_nonneg (egloL n - C_w1)]
      have hM1 : (1 : ℝ) ≤ 3 * (q.Mfac : ℝ) := by have := q.Mfac_ge_66; exact_mod_cast (by omega : 1 ≤ 3 * q.Mfac)
      have hInv : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) ≤ 1 / egloL n := by
        rw [Real.rpow_neg hLPos.le, ← one_div]
        exact one_div_le_one_div_of_le hLPos (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hLGe1 hM1)
      calc C_w1 * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) ≤ egloL n * (1 / egloL n) := mul_le_mul hCL hInv (Real.rpow_pos_of_pos hLPos _).le hLPos.le
        _ = 1 := mul_one_div_cancel hLPos.ne'
    have hExpK2 : Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) ≤ Real.exp (2 * conK2Post q) :=
      Real.exp_le_exp.mpr (by nlinarith [conK2Post_pos q])
    have hProdLe : 2 * (conBeta0Inv * (stkCV q n 1 * egloEClock p n j * egloL n ^ (-(3 * (q.Mfac : ℝ))) *
          Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) *
          (∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i))) *
            (concreteRhoCell n j (band3RegionResCell (r.template.region i)) + 1)) *
          (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) *
              (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d + 1)) *
          stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j * stkBeta0Prod r j)) ≤
        (C_w1 * egloL n ^ (-(3 * (q.Mfac : ℝ)))) * (stkCV q n 1 * egloEClock p n j * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) := by
      have hP0 : 0 ≤ ∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n j (band3RegionResCell (r.template.region i)) + 1) :=
        Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg j _) zero_le_one)
      have hB0p : 0 ≤ ∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d + 1) :=
        Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n j _ _) zero_le_one)
      have hM1 := mul_le_mul hP hB hB0p (by positivity)
      have hM2 := le_trans hM1 hPB
      have hM3 := mul_le_mul hExpK2 hM2 (mul_nonneg hP0 hB0p) (Real.exp_pos _).le
      have hPre0 : 0 ≤ 2 * conBeta0Inv * stkCV q n 1 * egloEClock p n j * egloL n ^ (-(3 * (q.Mfac : ℝ))) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
        have := conBeta0Inv_pos; have := stkCV_pos q (n := n) (by omega) 1; have := egloEClock_pos p n j; have := Real.rpow_pos_of_pos hLPos (-(3 * (q.Mfac : ℝ))); positivity
      have hM4 := mul_le_mul_of_nonneg_left hM3 hPre0
      have hInn0 : 0 ≤ stkCV q n 1 * egloEClock p n j * egloL n ^ (-(3 * (q.Mfac : ℝ))) *
          Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) *
          (∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i))) *
            (concreteRhoCell n j (band3RegionResCell (r.template.region i)) + 1)) *
          (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) *
              (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d + 1)) *
          stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (stkCV_pos q (n := n) (by omega) 1).le (egloEClock_pos p n j).le)
          (Real.rpow_pos_of_pos hLPos _).le) (Real.exp_pos _).le) hP0) hB0p) hVSPos.le
      have hD2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hInn0 hB0Le1) conBeta0Inv_pos.le) (by norm_num : (0 : ℝ) ≤ 2)
      dsimp only [C_w1]
      linarith
    have hF1 : 0 ≤ stkCV q n 1 * egloEClock p n j * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j :=
      mul_nonneg (mul_nonneg (stkCV_pos q (n := n) (by omega) 1).le (egloEClock_pos p n j).le) hVSPos.le
    have hFin := mul_le_mul_of_nonneg_right hCLeL hF1
    rw [one_mul] at hFin
    exact le_trans hProdLe (by simpa only [mul_assoc] using hFin)
  unfold stkResBarrierExact; rw [hPath1]
  have h1 := mul_le_mul_of_nonneg_left hVScExLe hFVPos.le
  linarith

/-- **UNIFIED STATE-LEVEL `I_stk` TRACKING PREDICATE (`StkTrackAt`)**:
    Every non-retired admissible stacking index `r : StkResIdx` (`IsGoodStkIdx r`) obeys
    `|stkResDev r k st| ≤ stkResBarrierExact q r k`! -/
def StkTrackAt (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 m_micro D₀ : ℕ) (hm : 0 < m_micro) (k : ℕ)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : Prop :=
  ∀ r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk,
    IsGoodStkIdx r →
    ¬ stkResRetired r k st →
    |stkResDev hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k st| ≤
      stkResBarrierExact q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k

/-- Refined fiberwise geometric cardinality bound preserving depth-1 micro-box scaling:
    `|stkGeoRealizationsRes r| ≤ stkResDepth1Geo r * (24 * n² * ln n)^{r.len.1}`! -/
lemma card_stkGeoRealizationsRes_le_depth1_mul {n M_dir RB2 m_micro D₀ M_stk : ℕ}
    (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2) (hm : 0 < m_micro)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) :
    ((stkGeoRealizationsRes (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) ≤
      stkResDepth1Geo (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r *
        (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.len.1 := by
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  suffices hInd : ∀ (m : ℕ) (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk),
      r.len.1 = m →
      ((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) ≤
        stkResDepth1Geo hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r *
          (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m from hInd r.len.1 r rfl
  intro m
  induction m with
  | zero =>
    intro r hr0
    rw [stkGeoRealizationsRes_depth1_card_eq hn certScheduleBaseActual.R0 M_dir RB2 hR0RB2 hm r hr0,
        pow_zero, mul_one]; exact le_rfl
  | succ m' ih =>
    intro r hrm
    have hLen : 1 ≤ r.len.1 := by omega
    let r_pre := stkResPrefix r hLen
    have hr_preLen : r_pre.len.1 = m' := by dsimp [r_pre, stkResPrefix]; omega
    have hD1Eq : stkResDepth1Geo hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r_pre =
        stkResDepth1Geo hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r := rfl
    let proj : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → (Fin (2 * (r_pre.len.1 + 1) + 1) → Fin n × Fin n) :=
      fun f i => f ⟨i.1, by have := i.2; dsimp [r_pre, stkResPrefix] at *; omega⟩
    let tailPair : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n) :=
      fun f => (f ⟨2 * r.len.1 + 1, by omega⟩, f ⟨2 * r.len.1 + 2, by omega⟩)
    let G := stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r
    let G_pre := stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r_pre
    have hProjMem : ∀ f ∈ G, proj f ∈ G_pre := fun f hf => by
      rcases (Finset.mem_filter.mp hf).2 with ⟨hInj, hRoot, hReg, hB1, hTrip, hDist⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hEq => ?_, hRoot, fun i hi0 => hReg _ hi0,
        fun i j hij => hB1 _ _ (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))),
        fun j => hTrip ⟨j.1, by have := j.2; dsimp [r_pre, stkResPrefix] at *; omega⟩,
        fun j₁ j₂ hne => hDist ⟨j₁.1, by have := j₁.2; dsimp [r_pre, stkResPrefix] at *; omega⟩
          ⟨j₂.1, by have := j₂.2; dsimp [r_pre, stkResPrefix] at *; omega⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩
      exact Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp at this; omega)
    have hFiber : ∀ g ∈ G_pre, ((G.filter (fun f => proj f = g)).card : ℝ) ≤ 24 * (n : ℝ) ^ 2 * Real.log (n : ℝ) := fun g _ => by
      let y := g (Fin.last (2 * (r_pre.len.1 + 1)))
      have hInjF : Set.InjOn tailPair (G.filter (fun f => proj f = g)) := by
        intro f₁ hf₁ f₂ hf₂ hEq
        have hP1 := (Finset.mem_filter.mp hf₁).2; have hP2 := (Finset.mem_filter.mp hf₂).2
        funext i
        by_cases hi : i.1 < 2 * (r_pre.len.1 + 1) + 1
        · have h1 := congrFun hP1 ⟨i.1, hi⟩; have h2 := congrFun hP2 ⟨i.1, hi⟩
          have hE : ∀ h', (⟨i.1, h'⟩ : Fin (2 * (r.len.1 + 1) + 1)) = i := fun _ => Fin.ext rfl
          dsimp only [proj] at h1 h2; rw [hE] at h1 h2; exact h1.trans h2.symm
        · have hLast : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2 := by
            have := i.2; dsimp [r_pre, stkResPrefix] at hi; omega
          rcases hLast with h1 | h2
          · have hE : i = ⟨2 * r.len.1 + 1, by omega⟩ := Fin.ext h1; rw [hE]; exact congrArg Prod.fst hEq
          · have hE : i = ⟨2 * r.len.1 + 2, by omega⟩ := Fin.ext h2; rw [hE]; exact congrArg Prod.snd hEq
      have hSub : (G.filter (fun f => proj f = g)).image tailPair ⊆
          (Finset.univ ×ˢ Finset.univ).filter fun wz : (Fin n × Fin n) × (Fin n × Fin n) =>
            y ≠ wz.1 ∧ y ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧ Collinear (toZ y) (toZ wz.1) (toZ wz.2) ∧
            RB2 < rInfVec (primVec ((wz.1.1 : ℤ) - (y.1 : ℤ), (wz.1.2 : ℤ) - (y.2 : ℤ))) := by
        intro wz hwz
        rcases Finset.mem_image.mp hwz with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfG, hProjEq⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, _, _, hTrip, _⟩
        have hyEq : f ⟨2 * r.len.1, by omega⟩ = y := by
          have h := congrFun hProjEq (Fin.last (2 * (r_pre.len.1 + 1)))
          dsimp [proj, y, r_pre, stkResPrefix, Fin.last] at h ⊢
          convert h using 2; apply Fin.ext; dsimp; omega
        have hT := hTrip ⟨r.len.1, Nat.lt_succ_self _⟩
        have hS0 : spineSlot (⟨r.len.1, Nat.lt_succ_self _⟩ : Fin (r.len.1 + 1)).castSucc = ⟨2 * r.len.1, by omega⟩ := Fin.ext (by simp [spineSlot])
        have hM0 : midSlot (⟨r.len.1, Nat.lt_succ_self _⟩ : Fin (r.len.1 + 1)) = ⟨2 * r.len.1 + 1, by omega⟩ := Fin.ext (by simp [midSlot])
        have hS1 : spineSlot (⟨r.len.1, Nat.lt_succ_self _⟩ : Fin (r.len.1 + 1)).succ = ⟨2 * r.len.1 + 2, by omega⟩ := Fin.ext (by simp [spineSlot]; omega)
        rw [hS0, hM0, hS1, hyEq] at hT
        have hNe1 : y ≠ f ⟨2 * r.len.1 + 1, by omega⟩ := fun h => by
          have := hInj (hyEq.trans h); have := congrArg Fin.val this; dsimp at this; omega
        have hNe2 : y ≠ f ⟨2 * r.len.1 + 2, by omega⟩ := fun h => by
          have := hInj (hyEq.trans h); have := congrArg Fin.val this; dsimp at this; omega
        have hNe12 : f ⟨2 * r.len.1 + 1, by omega⟩ ≠ f ⟨2 * r.len.1 + 2, by omega⟩ := fun h => by
          have := hInj h; have := congrArg Fin.val this; dsimp at this; omega
        have hHtEq : bdyLineHeight (y, f ⟨2 * r.len.1 + 2, by omega⟩) =
            rInfVec (primVec (((f ⟨2 * r.len.1 + 1, by omega⟩).1.1 : ℤ) - (y.1.1 : ℤ),
                              ((f ⟨2 * r.len.1 + 1, by omega⟩).2.1 : ℤ) - (y.2.1 : ℤ))) := by
          unfold bdyLineHeight; exact primVec_rInfVec_eq_of_collinear hNe2 hNe1 (collinear_symm_123 hT.1).2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          hNe1, hNe2, hNe12, hT.1, hHtEq ▸ hT.2⟩
      have hCard : (G.filter (fun f => proj f = g)).card ≤ band3CollinearPairs RB2 y Finset.univ Finset.univ := by
        rw [← Finset.card_image_of_injOn hInjF]; exact Finset.card_le_card hSub
      exact le_trans (Nat.cast_le.mpr hCard) (band3CollinearPairs_le_24_sq_log hn3 hRB2 y Finset.univ Finset.univ)
    have hDecomp : (G.card : ℝ) = ∑ g ∈ G_pre, ((G.filter (fun f => proj f = g)).card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := proj) (s := G) (t := G_pre) hProjMem)
    rw [hDecomp]
    calc _ ≤ ∑ _g ∈ G_pre, (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) := Finset.sum_le_sum hFiber
      _ = (G_pre.card : ℝ) * (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (stkResDepth1Geo hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r *
            (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m') * (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (hD1Eq ▸ ih r_pre hr_preLen) (by positivity)
      _ = stkResDepth1Geo hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r *
            (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (m' + 1) := by rw [pow_succ]; ring

/-- Pure geometric cardinality bound `|stkGeoRealizationsRes r| ≤ (24 * n² * ln n)^r.pathLen`! -/
lemma card_stkGeoRealizationsRes_le_stk {n M_dir RB2 m_micro D₀ M_stk : ℕ}
    (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2) (hm : 0 < m_micro)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) :
    ((stkGeoRealizationsRes (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) ≤
      (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.pathLen := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 := card_stkGeoRealizationsRes_le_depth1_mul hn3 hRB2 hR0RB2 hm r
  have hD1 : stkResDepth1Geo (by omega) certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r ≤
      24 * (n : ℝ) ^ 2 * Real.log (n : ℝ) :=
    band3CollinearPairs_le_24_sq_log hn3 hRB2 r.root _ _
  calc _ ≤ (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) * (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.len.1 :=
        le_trans h1 (mul_le_mul_of_nonneg_right hD1 (by positivity))
    _ = (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.pathLen := by unfold StkResIdx.pathLen; rw [pow_succ]; ring

set_option maxHeartbeats 4000000 in
/-- **`StkTrackAt` IMPLIES `StkDepth1BoundAt` (EXACT `C_stk1 = 28 * 2^{2 D} * ((330000)^M_stk + 2)`) AND
    FULL `StkResBoundAt` (FOR ALL `r : StkResIdx`, MACRO-TAIL AND NON-MACRO-TAIL ALIKE!)**:
    1. Depth-1 uses `stkResTV = stkResVRef` identically, yielding `StkDepth1BoundAt` at the exact constant
       consumed by `ConcreteConFinalDischarge`;
    2. General depth `1 ≤ m ≤ p.Mstk` runs a clean induction on `r.len.1` via `stkResTV`, then extends
       to arbitrary non-macro-tail `r` via `stkResMacroize`! -/
theorem stkResBoundAt_and_depth1_of_stkTrackAt (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ)) :
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_con : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * D) * C_con
    let C_stk_all : ℝ := (9000000 : ℝ) ^ p.Mstk
    ∃ N_bd : ℕ, 100 ≤ N_bd ∧ ∀ n ≥ N_bd, ∀ (hn : 0 < n) (RB2 m_micro D₀ k : ℕ) (hm : 0 < m_micro),
      certScheduleBaseActual.R0 ≤ RB2 → 1 ≤ RB2 →
      k ≤ Nat.floor (certMass * (n : ℝ)) →
      ∀ st : FullProcessState n (PaperBand1LineIdx n p.R0),
        StkTrackAt q hn M_dir RB2 m_micro D₀ hm k st →
        StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k st ∧
        StkResBoundAt hn M_dir RB2 m_micro D₀ p.Mstk hm C_stk_all k st := by
  intro p D C_con C_stk1 C_stk_all
  obtain ⟨N_d1, _, hD1⟩ := stkResBarrierExact_depth1_le q hQD hM hDiv80k hMSize
  -- Threshold so `320001^p.Mstk * stkResBarrierExact ≤ stkResVScale` for ALL depths `1 ≤ m ≤ p.Mstk`:
  set C_bar : ℝ := (320001 : ℝ) ^ p.Mstk +
      2 * conBeta0Inv * Real.exp (2 * conK2Post q) * (320001 * Real.exp (conK1Post q)) ^ q.Mfac
  have hEvBar := (isLittleO_log_rpow_atTop (show (0 : ℝ) < p.eta1 / 120 by have := p.eta1_pos; positivity)).bound
    (show (0 : ℝ) < 1 / (C_bar * (q.Bstk : ℝ) ^ p.Mstk + 1) by
      have : (0 : ℝ) < (q.Bstk : ℝ) := by exact_mod_cast q.Bstk_pos
      have : 0 < C_bar := by dsimp [C_bar]; have := conBeta0Inv_pos; positivity
      positivity)
  obtain ⟨M_b, hMb⟩ := Filter.eventually_atTop.mp hEvBar
  let N_sn := Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) + 1
  refine ⟨max (max 100 N_d1) (max (Nat.ceil M_b + 1) N_sn), by omega,
    fun n hnGe hn RB2 m_micro D₀ k hm hR0RB2 hRB2 hkN st hTrack => ?_⟩
  have hn100 : 100 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hnD1 : N_d1 ≤ n := by omega
  have hnMb : Nat.ceil M_b + 1 ≤ n := by omega
  have hnSn : N_sn ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLPos : 0 < egloL n := egloL_pos (by omega)
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have hDenPos : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir := by unfold certEpsDir; norm_num
    have h1 := Nat.le_ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir))
    have h2 : (Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by dsimp only [N_sn] at hnSn; omega : Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) ≤ n)
    have := (div_le_iff₀ hDenPos).mp (le_trans h1 h2); linarith
  -- Universal barrier decay: for EVERY `r : StkResIdx`, `stkResBarrierExact q r k ≤ stkResVScale r k`!
  have hBarLeVSc : ∀ r : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk,
      stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r k ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := fun r => by
    have hB0Le1 : stkBeta0Prod r k ≤ 1 := (stkBeta0Prod_bounds hn hM hDiv80k hMSize hnSize hkN r).2
    have hVSPos := stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r k
    have hPlLe : r.template.nonRootPlacedSlots.card ≤ p.Mstk := by
      rw [Band3PathTemplateRes.nonRootPlacedSlots_eq_placedSlots]; exact le_trans r.template.placedSlots_card_le r.len.2
    have hFacLe : r.template.nonRootPlacedSlots.card + r.template.nonRootState1Count ≤ q.Mfac := by
      have hS1Le : r.template.nonRootState1Count ≤ (2 * p.Mstk + 1) * q.D := by
        unfold Band3PathTemplateRes.nonRootState1Count
        calc _ ≤ ∑ _i ∈ r.template.nonRootOpenSlots, q.D := Finset.sum_le_sum fun _ _ => le_trans (Finset.card_le_univ _) hQD
          _ = r.template.nonRootOpenSlots.card * q.D := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (2 * p.Mstk + 1) * q.D := Nat.mul_le_mul_right q.D (le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; have := r.len.2; dsimp only [p] at this ⊢; omega))
      unfold ScheduleBase.DEMParams.Mfac
      have hM : (2 * q.D + 1) * (p.Mstk + 2) = p.Mstk + (2 * p.Mstk + 1) * q.D + (3 * q.D + 2) := by ring
      dsimp only [p] at *; omega
    have hFVSmall : C_bar * stkResFV q n r.pathLen k ≤ 1 := by
      have hB := hMb (n : ℝ) (le_trans (Nat.le_ceil M_b) (by exact_mod_cast (by omega : Nat.ceil M_b ≤ n)))
      simp only [Real.norm_eq_abs, abs_of_nonneg hLogPos.le, abs_of_nonneg (Real.rpow_nonneg hnPos.le _)] at hB
      have hSq : (egloL n) ^ 15 ≤ (Real.log (n : ℝ)) ^ 8 := by
        have hSqE : (egloL n) ^ 2 = Real.log (n : ℝ) := egloL_sq_eq_log (by omega)
        calc (egloL n) ^ 15 ≤ (egloL n) ^ 16 := pow_le_pow_right₀ hLGe1 (by decide)
          _ = ((egloL n) ^ 2) ^ 8 := by ring
          _ = (Real.log (n : ℝ)) ^ 8 := by rw [hSqE]
      have hPow8 : (Real.log (n : ℝ)) ^ 8 ≤ (1 / (C_bar * (q.Bstk : ℝ) ^ p.Mstk + 1)) ^ 8 * (n : ℝ) ^ (p.eta1 / 15) := by
        have hP := pow_le_pow_left₀ hLogPos.le hB 8
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (p.eta1 / 120)) 8, ← Real.rpow_mul hnPos.le,
            show p.eta1 / 120 * (8 : ℕ) = p.eta1 / 15 by ring] at hP
        exact hP
      have hB1 : (1 : ℝ) ≤ (q.Bstk : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp q.Bstk_pos)
      have hC0 : 0 < C_bar := by dsimp [C_bar]; have := conBeta0Inv_pos; positivity
      have hProdPos : 0 < C_bar * (q.Bstk : ℝ) ^ p.Mstk := by positivity
      have hInv8 : (1 / (C_bar * (q.Bstk : ℝ) ^ p.Mstk + 1)) ^ 8 * (C_bar * (q.Bstk : ℝ) ^ p.Mstk) ≤ 1 := by
        have hLe1 : 1 / (C_bar * (q.Bstk : ℝ) ^ p.Mstk + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hP : (1 / (C_bar * (q.Bstk : ℝ) ^ p.Mstk + 1)) ^ 8 ≤ 1 / (C_bar * (q.Bstk : ℝ) ^ p.Mstk + 1) := by
          simpa [pow_one] using pow_le_pow_of_le_one (by positivity) hLe1 (by decide : 1 ≤ 8)
        calc _ ≤ (1 / (C_bar * (q.Bstk : ℝ) ^ p.Mstk + 1)) * (C_bar * (q.Bstk : ℝ) ^ p.Mstk) := mul_le_mul_of_nonneg_right hP hProdPos.le
          _ = (C_bar * (q.Bstk : ℝ) ^ p.Mstk) / (C_bar * (q.Bstk : ℝ) ^ p.Mstk + 1) := by ring
          _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hRpow : (n : ℝ) ^ (p.eta1 / 15) * (n : ℝ) ^ (-(p.eta1 / 8)) ≤ 1 := by
        rw [← Real.rpow_add hnPos]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by have := p.eta1_pos; linarith)
      have hEHi : egloEClock p n k ≤ (n : ℝ) ^ (-(p.eta1 / 8)) :=
        (egloEClock_bounds p (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hkN)).2.1
      have hPowB : (q.Bstk : ℝ) ^ (p.Mstk - r.pathLen) ≤ (q.Bstk : ℝ) ^ p.Mstk := pow_le_pow_right₀ hB1 (Nat.sub_le _ _)
      unfold stkResFV stkCV
      calc C_bar * ((egloL n) ^ 15 * (q.Bstk : ℝ) ^ (p.Mstk - r.pathLen) * egloEClock p n k)
          ≤ C_bar * (((1 / (C_bar * (q.Bstk : ℝ) ^ p.Mstk + 1)) ^ 8 * (n : ℝ) ^ (p.eta1 / 15)) *
              (q.Bstk : ℝ) ^ p.Mstk * (n : ℝ) ^ (-(p.eta1 / 8))) := by
            refine mul_le_mul_of_nonneg_left ?_ hC0.le
            exact mul_le_mul (mul_le_mul (le_trans hSq hPow8) hPowB (by positivity) (by positivity)) hEHi (egloEClock_pos _ _ _).le (by positivity)
        _ = ((1 / (C_bar * (q.Bstk : ℝ) ^ p.Mstk + 1)) ^ 8 * (C_bar * (q.Bstk : ℝ) ^ p.Mstk)) *
              ((n : ℝ) ^ (p.eta1 / 15) * (n : ℝ) ^ (-(p.eta1 / 8))) := by ring
        _ ≤ 1 * 1 := mul_le_mul hInv8 hRpow (by positivity) zero_le_one
        _ = 1 := one_mul 1
    have hVScExLe : stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k ≤ (320001 : ℝ) ^ p.Mstk * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by
      unfold stkResVScaleExact stkResVScaleFull
      have hP : ∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) ≤ (320001 : ℝ) ^ p.Mstk := by
        calc _ ≤ ∏ _i ∈ r.template.nonRootPlacedSlots, (320001 : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ => concreteRhoCell_nonneg k _) fun _ _ => le_trans (unifiedStepCellDensity_le hn hkN _) (by norm_num)
          _ = (320001 : ℝ) ^ r.template.nonRootPlacedSlots.card := Finset.prod_const _
          _ ≤ (320001 : ℝ) ^ p.Mstk := pow_le_pow_right₀ (by norm_num) hPlLe
      have hB : ∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _) fun _ _ =>
          Finset.prod_le_one₀ (fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _) fun _ _ => by
            unfold concreteBeta1Cell band1Beta1StepGen beta1Of
            exact stk_mul_exp_neg_le_one _
      calc stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k *
            (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
              concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            stkBeta0Prod r k
          ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k *
            (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
              concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) :=
            mul_le_of_le_one_right (mul_nonneg (mul_nonneg hVSPos.le (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _))
              (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _)) hB0Le1
        _ ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k *
            (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) :=
            mul_le_of_le_one_right (mul_nonneg hVSPos.le (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _)) hB
        _ ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k * _ := mul_le_mul_of_nonneg_left hP hVSPos.le
        _ = _ := mul_comm _ _
    have h2WLe : 2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k ≤
        (2 * conBeta0Inv * Real.exp (2 * conK2Post q) * (320001 * Real.exp (conK1Post q)) ^ q.Mfac) *
          stkResFV q n r.pathLen k * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by
      unfold stkResWCrit stkResPostGVVScaleExact stkResFV
      have hLNeg1 : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hLGe1 (neg_nonpos.mpr (by positivity))
      have hTkLe2 : (k : ℝ) / (n : ℝ) ≤ 2 := by
        have h1 : (k : ℝ) ≤ certMass * (n : ℝ) := le_trans (Nat.cast_le.mpr hkN) (Nat.floor_le (by unfold certMass; positivity))
        rw [div_le_iff₀ hnPos]; nlinarith [show certMass ≤ 2 by unfold certMass; norm_num]
      have hExpK2 : Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) ≤ Real.exp (2 * conK2Post q) :=
        Real.exp_le_exp.mpr (by nlinarith [conK2Post_pos q])
      have hP : (∏ i ∈ r.template.nonRootPlacedSlots,
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
              (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) ≤
          (320001 * Real.exp (conK1Post q)) ^ r.template.nonRootPlacedSlots.card := by
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg k _) zero_le_one)) fun i _ => ?_
        have hLoc := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i)))).2
        have hR : concreteRhoCell n k (band3RegionResCell (r.template.region i)) ≤ 320000 :=
          unifiedStepCellDensity_le hn hkN (band3RegionResCell (r.template.region i))
        have hL0 := (localAmp_pos (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i)))).le
        have hR0 := concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))
        nlinarith only [hLoc, hR, hL0, hR0, Real.exp_pos (conK1Post q)]
      have hB : (∏ i ∈ r.template.nonRootOpenSlots,
            ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
                (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) ≤
          (320001 * Real.exp (conK1Post q)) ^ r.template.nonRootState1Count := by
        unfold Band3PathTemplateRes.nonRootState1Count; rw [stk_pow_sum]
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one)) fun i _ => ?_
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one)) fun d _ => ?_
        have hLoc := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteBeta1Cell_nonneg M_dir n k (band3RegionResCell (r.template.region i)) d)).2
        have hB1 : concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d ≤ 1 := by
          unfold concreteBeta1Cell band1Beta1StepGen beta1Of
          exact stk_mul_exp_neg_le_one _
        have hL0 := (localAmp_pos (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d)).le
        have hB0 := concreteBeta1Cell_nonneg M_dir n k (band3RegionResCell (r.template.region i)) d
        nlinarith only [hLoc, hB1, hL0, hB0, Real.exp_pos (conK1Post q)]
      have hBase1 : 1 ≤ 320001 * Real.exp (conK1Post q) := by have := Real.one_le_exp (conK1Post_pos q).le; linarith
      have hPB : (∏ i ∈ r.template.nonRootPlacedSlots,
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
              (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
          (∏ i ∈ r.template.nonRootOpenSlots,
            ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
                (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) ≤
          (320001 * Real.exp (conK1Post q)) ^ q.Mfac :=
        le_trans (mul_le_mul hP hB (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
          mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one)) (by positivity))
          (by rw [← pow_add]; exact pow_le_pow_right₀ hBase1 hFacLe)
      have hP0 : 0 ≤ ∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1) :=
        Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg k _) zero_le_one)
      have hB0p : 0 ≤ ∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1) :=
        Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one)
      have hM1 := mul_le_mul (mul_le_mul hLNeg1 hExpK2 (Real.exp_pos _).le zero_le_one) hPB (mul_nonneg hP0 hB0p) (by positivity)
      rw [one_mul] at hM1
      have hPre0 : 0 ≤ 2 * conBeta0Inv * (stkCV q n r.pathLen * egloEClock p n k) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by
        have := conBeta0Inv_pos; have := stkCV_pos q (n := n) (by omega) r.pathLen; have := egloEClock_pos p n k; positivity
      have hM2 := mul_le_mul_of_nonneg_left hM1 hPre0
      have hInn0 : 0 ≤ stkCV q n r.pathLen * egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) *
          Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
          (∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
          (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
              (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) *
          stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (stkCV_pos q (n := n) (by omega) r.pathLen).le (egloEClock_pos p n k).le)
          (Real.rpow_pos_of_pos hLPos _).le) (Real.exp_pos _).le) hP0) hB0p) hVSPos.le
      have hD2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hInn0 hB0Le1) conBeta0Inv_pos.le) (by norm_num : (0 : ℝ) ≤ 2)
      have hMidEq : 2 * (conBeta0Inv * (stkCV q n r.pathLen * egloEClock p n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) *
            Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
            (∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
              (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
            (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
                (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) *
            stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k)) =
          2 * conBeta0Inv * (stkCV q n r.pathLen * egloEClock p n k) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k *
            (egloL n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
              ((∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
                (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
               (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
                localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
                  (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)))) := by ring
      have hEndEq : 2 * conBeta0Inv * (stkCV q n r.pathLen * egloEClock p n k) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k *
            (Real.exp (2 * conK2Post q) * (320001 * Real.exp (conK1Post q)) ^ q.Mfac) =
          2 * conBeta0Inv * Real.exp (2 * conK2Post q) * (320001 * Real.exp (conK1Post q)) ^ q.Mfac *
            (stkCV q n r.pathLen * egloEClock p n k) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by ring
      exact le_trans hD2 (le_trans (le_of_eq hMidEq) (le_trans hM2 (le_of_eq hEndEq)))
    have hFV0 : 0 ≤ stkResFV q n r.pathLen k := mul_nonneg (stkCV_pos q (n := n) (by omega) r.pathLen).le (egloEClock_pos p n k).le
    unfold stkResBarrierExact
    have hSum : stkResFV q n r.pathLen k * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k +
        2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k ≤
        (C_bar * stkResFV q n r.pathLen k) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by
      have h1 := mul_le_mul_of_nonneg_left hVScExLe hFV0
      dsimp only [C_bar]; linarith
    exact le_trans hSum (by simpa [one_mul] using mul_le_mul_of_nonneg_right hFVSmall hVSPos.le)
  -- Depth-1 bound: for EVERY depth-1 good `r` (`¬ stkResRetired r k st`), `stkResRawCount r st ≤ 320001 * stkResVScale r k`!
  have hDepth1Each : ∀ r : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk, r.len.1 = 0 →
      (r.template.midPlaced ⟨0, by omega⟩ = true → (r.template.region ⟨1, by omega⟩).1.isLeft) →
      ¬ stkResRetired r k st →
      stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st ≤ 320001 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := fun r hr0 hG0 hNotRet => by
    have hTr := hTrack r ⟨isMacroTailStkIdx_of_len_zero hr0, hG0⟩ hNotRet
    rw [stkResDev_of_len_zero hn M_dir RB2 hm D₀ p.Mstk r hr0] at hTr
    have hUp := (abs_le.mp hTr).2
    have hVR := (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk r k).2
    have hPlCard1 : r.template.nonRootPlacedSlots.card ≤ 1 := by
      rw [Band3PathTemplateRes.nonRootPlacedSlots_eq_placedSlots]
      exact le_trans r.template.placedSlots_card_le (by omega)
    have hB0Le1 : stkBeta0Prod r k ≤ 1 := (stkBeta0Prod_bounds hn hM hDiv80k hMSize hnSize hkN r).2
    have hVSPos := stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r k
    have hVScExLe : stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k ≤ 320000 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by
      unfold stkResVScaleExact stkResVScaleFull
      have hP : ∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) ≤ 320000 := by
        calc _ ≤ ∏ _i ∈ r.template.nonRootPlacedSlots, (320000 : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ => concreteRhoCell_nonneg k _) fun _ _ => unifiedStepCellDensity_le hn hkN _
          _ = (320000 : ℝ) ^ r.template.nonRootPlacedSlots.card := Finset.prod_const _
          _ ≤ (320000 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hPlCard1
          _ = 320000 := pow_one _
      have hB : ∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _) fun _ _ =>
          Finset.prod_le_one₀ (fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _) fun _ _ => by
            unfold concreteBeta1Cell band1Beta1StepGen beta1Of
            exact stk_mul_exp_neg_le_one _
      calc stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k *
            (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
              concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            stkBeta0Prod r k
          ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k *
            (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
              concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) :=
            mul_le_of_le_one_right (mul_nonneg (mul_nonneg hVSPos.le (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _))
              (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _)) hB0Le1
        _ ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k *
            (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) :=
            mul_le_of_le_one_right (mul_nonneg hVSPos.le (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _)) hB
        _ ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k * _ := mul_le_mul_of_nonneg_left hP hVSPos.le
        _ = _ := mul_comm _ _
    have hBar := hBarLeVSc r
    linarith
  -- Deduction 1: `StkDepth1BoundAt` at `C_stk1 = 28 * 2^(2 * D) * C_con`!
  have hMstk1 : 1 ≤ p.Mstk := by have := p.Mstk_ge_20; omega
  have h320kLe : (320001 : ℝ) ≤ C_con := by
    dsimp only [C_con]
    have h1 : (330000 : ℝ) ^ 1 ≤ (330000 : ℝ) ^ p.Mstk := pow_le_pow_right₀ (by norm_num) hMstk1
    linarith [pow_one (330000 : ℝ)]
  have hDepth1 : StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k st := by
    constructor
    · intro v hv reg₁ reg₂ hL1 hk1 hL2 hk2
      have hPart : (band3CollinearPairs RB2 v (st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₁)
            (st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) =
          ∑ σ₁ : Band1StateSig p.R0, ∑ σ₂ : Band1StateSig p.R0,
            stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDepth1OpenIdx hMstk1 v reg₁ reg₂ σ₁ σ₂) st := by
        have hBi := band3CollinearPairs_biUnion RB2 v Finset.univ (fun σ₁ => stateLabeledOpenSet st (band3RegionResPts hn p.R0 M_dir hm D₀ reg₁) σ₁)
          (fun σ₁ _ σ₁' _ hNe => stateLabeledOpenSet_disjoint st _ hNe)
          Finset.univ (fun σ₂ => stateLabeledOpenSet st (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) σ₂)
          (fun σ₂ _ σ₂' _ hNe => stateLabeledOpenSet_disjoint st _ hNe)
        rw [biUnion_stateLabeledOpenSet, biUnion_stateLabeledOpenSet] at hBi
        rw [hBi]
        refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ =>
          (stkResRawCount_depth1Open_eq_band3CollinearPairs hn p.R0 M_dir RB2 hR0RB2 hm hMstk1 v reg₁ reg₂ σ₁ σ₂ st).symm
      rw [hPart]
      have hEach : ∀ σ₁ σ₂ : Band1StateSig p.R0,
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDepth1OpenIdx hMstk1 v reg₁ reg₂ σ₁ σ₂) st ≤
            28 * C_con * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₁) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂) := fun σ₁ σ₂ => by
        let r1 := stkResDepth1OpenIdx (M_stk := p.Mstk) hMstk1 v reg₁ reg₂ σ₁ σ₂
        have hNotRet : ¬ stkResRetired r1 k st := by
          rintro (hR | ⟨i, hiOp, hBad⟩)
          · exact hv hR
          · have hi12 : i.1 = 1 ∨ i.1 = 2 := by have := i.2; have := (Finset.mem_filter.mp hiOp).2; dsimp [r1, stkResDepth1OpenIdx] at *; omega
            rcases hi12 with h1 | h2
            · have hE : r1.template.region i = reg₁ := by dsimp [r1, stkResDepth1OpenIdx]; simp [h1]
              rw [hE] at hBad; rcases hBad with hNL | hLt
              · exact hNL hL1
              · omega
            · have hE : r1.template.region i = reg₂ := by dsimp [r1, stkResDepth1OpenIdx]; simp [h2]
              rw [hE] at hBad; rcases hBad with hNL | hLt
              · exact hNL hL2
              · omega
        have hD := hDepth1Each r1 rfl (fun h => by simp [r1, stkResDepth1OpenIdx] at h) hNotRet
        have hVScLe : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r1 k ≤
            28 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₁) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂) := by
          unfold stkResVScale
          rw [stkResGeoEnv_of_len_zero hn p.R0 M_dir RB2 hm D₀ p.Mstk r1 rfl]
          have hCard := card_stkGeoRealizationsRes_le_stk hn3 hRB2 hR0RB2 hm r1
          have hFlLe : stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r1 ≤ 4 * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
            have hScale4 : egloScaleB n m_micro ≤ 4 * (n : ℝ) ^ 2 := by
              unfold egloScaleB
              have hDiv : n / m_micro ≤ n := Nat.div_le_self n m_micro
              have hNat : (n / m_micro + 1) ^ 2 ≤ 4 * n ^ 2 := by
                have h1 : n / m_micro + 1 ≤ 2 * n := by omega
                calc (n / m_micro + 1) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h1 2
                  _ = 4 * n ^ 2 := by ring
              exact_mod_cast hNat
            unfold stkResGeoFloor; split_ifs
            · have h0 : r1.len.1 = 0 := rfl; rw [h0, pow_zero, mul_one]
              exact mul_le_mul_of_nonneg_right hScale4 hLogPos.le
            · simp [r1, stkResDepth1OpenIdx, StkResIdx.pathLen]; nlinarith only [hLogPos, sq_nonneg (n : ℝ)]
          have hPlEmp : r1.template.nonRootPlacedSlots = ∅ := by
            ext i; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
              Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨hT, _⟩; unfold Band3PathTemplateRes.isPlaced at hT; simp [r1, stkResDepth1OpenIdx] at hT
          have hOpPair : r1.template.nonRootOpenSlots = ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (2 * (r1.len.1 + 1) + 1))) := by
            ext i; simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
              Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            have hi : i.1 < 3 := by have := i.2; dsimp [r1, stkResDepth1OpenIdx] at *; omega
            have hF : r1.template.isPlaced i = false := by unfold Band3PathTemplateRes.isPlaced; simp [r1, stkResDepth1OpenIdx]
            rw [hF]; constructor
            · intro ⟨_, h0⟩; rcases (by omega : i.1 = 1 ∨ i.1 = 2) with h1 | h2
              · exact Or.inl (Fin.ext h1)
              · exact Or.inr (Fin.ext h2)
            · rintro (h1 | h2)
              · rw [h1]; exact ⟨rfl, Nat.one_ne_zero⟩
              · rw [h2]; exact ⟨rfl, Nat.succ_ne_zero 1⟩
          have hNe12 : (⟨1, by omega⟩ : Fin (2 * (r1.len.1 + 1) + 1)) ≠ ⟨2, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
          rw [hPlEmp, Finset.prod_empty, mul_one, hOpPair, Finset.prod_pair hNe12]
          have hPath1 : r1.pathLen = 1 := rfl
          rw [hPath1, pow_one] at hCard
          have hReg1 : r1.template.region ⟨1, by omega⟩ = reg₁ := rfl
          have hReg2 : r1.template.region ⟨2, by omega⟩ = reg₂ := rfl
          rw [hReg1, hReg2]
          have hQ0 : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₁) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂) :=
            mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
          have hSum28 : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r1).card : ℝ) +
              stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r1 ≤ 28 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
            linarith only [hCard, hFlLe]
          have hM := mul_le_mul_of_nonneg_right hSum28 hQ0
          linarith only [hM]
        have hC0 : 0 ≤ C_con := by dsimp [C_con]; positivity
        have hM1 := mul_le_mul h320kLe hVScLe (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r1 k).le hC0
        have hNN : 0 ≤ C_con * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₁) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂) :=
          mul_nonneg (mul_nonneg (mul_nonneg hC0 (by positivity)) (Real.exp_pos _).le) (Real.exp_pos _).le
        linarith
      calc _ ≤ ∑ _σ₁ : Band1StateSig p.R0, ∑ _σ₂ : Band1StateSig p.R0,
              28 * C_con * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₁) *
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂) :=
            Finset.sum_le_sum fun σ₁ _ => Finset.sum_le_sum fun σ₂ _ => hEach σ₁ σ₂
        _ = (Fintype.card (Band1StateSig p.R0) : ℝ) * (Fintype.card (Band1StateSig p.R0) : ℝ) *
              (28 * C_con * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₁) *
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂)) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ = C_stk1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₁) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂) := by
            have hCardS : (Fintype.card (Band1StateSig p.R0) : ℝ) = (2 : ℝ) ^ D := by
              unfold Band1StateSig; simp [Fintype.card_fun, D]
            rw [hCardS]; dsimp only [C_stk1]; rw [mul_comm 2 D, pow_mul, pow_two]; ring
    · intro v hv c₁ hc₁ reg₂ hL2 hk2
      have hPart : (band3CollinearPairs RB2 v (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁)
            (st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ) =
          ∑ σ₂ : Band1StateSig p.R0,
            stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDepth1PlacedIdx hMstk1 v ⟨c₁, hc₁⟩ reg₂ σ₂) st := by
        have hBi := band3CollinearPairs_biUnion RB2 v ({()} : Finset Unit) (fun _ => st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁)
          (by simp) Finset.univ (fun σ₂ => stateLabeledOpenSet st (band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) σ₂)
          (fun σ₂ _ σ₂' _ hNe => stateLabeledOpenSet_disjoint st _ hNe)
        rw [Finset.singleton_biUnion, biUnion_stateLabeledOpenSet, Finset.sum_singleton] at hBi
        rw [hBi]
        refine Finset.sum_congr rfl fun σ₂ _ =>
          (stkResRawCount_depth1Placed_eq_band3CollinearPairs hn p.R0 M_dir RB2 hR0RB2 hm hMstk1 v ⟨c₁, hc₁⟩ reg₂ σ₂ st).symm
      rw [hPart]
      have hEach : ∀ σ₂ : Band1StateSig p.R0,
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDepth1PlacedIdx hMstk1 v ⟨c₁, hc₁⟩ reg₂ σ₂) st ≤
            28 * C_con * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂) := fun σ₂ => by
        let r1 := stkResDepth1PlacedIdx (M_stk := p.Mstk) hMstk1 v ⟨c₁, hc₁⟩ reg₂ σ₂
        have hNotRet : ¬ stkResRetired r1 k st := by
          rintro (hR | ⟨i, hiOp, hBad⟩)
          · exact hv hR
          · have hi2 : i.1 = 2 := by
              have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2
              have h0 := (Finset.mem_filter.mp hiOp).2
              have hLt := i.2; dsimp [r1, stkResDepth1PlacedIdx] at hLt
              by_contra hNe2
              have hi1 : i.1 = 1 := by omega
              have hE : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [hE] at hF
              simp [r1, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced] at hF
            have hE : r1.template.region i = reg₂ := by dsimp [r1, stkResDepth1PlacedIdx]; simp [hi2]
            rw [hE] at hBad; rcases hBad with hNL | hLt
            · exact hNL hL2
            · omega
        have hD := hDepth1Each r1 rfl (fun _ => rfl) hNotRet
        have hVScLe : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r1 k ≤
            28 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂) := by
          unfold stkResVScale
          rw [stkResGeoEnv_of_len_zero hn p.R0 M_dir RB2 hm D₀ p.Mstk r1 rfl]
          have hCard := card_stkGeoRealizationsRes_le_stk hn3 hRB2 hR0RB2 hm r1
          have hFlLe : stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r1 ≤ 4 * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
            have hScale4 : egloScaleB n m_micro ≤ 4 * (n : ℝ) ^ 2 := by
              unfold egloScaleB
              have hDiv : n / m_micro ≤ n := Nat.div_le_self n m_micro
              have hNat : (n / m_micro + 1) ^ 2 ≤ 4 * n ^ 2 := by
                have h1 : n / m_micro + 1 ≤ 2 * n := by omega
                calc (n / m_micro + 1) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h1 2
                  _ = 4 * n ^ 2 := by ring
              exact_mod_cast hNat
            unfold stkResGeoFloor; split_ifs
            · have h0 : r1.len.1 = 0 := rfl; rw [h0, pow_zero, mul_one]
              exact mul_le_mul_of_nonneg_right hScale4 hLogPos.le
            · simp [r1, stkResDepth1PlacedIdx, StkResIdx.pathLen]; nlinarith only [hLogPos, sq_nonneg (n : ℝ)]
          have hPlS : r1.template.nonRootPlacedSlots = ({⟨1, by omega⟩} : Finset (Fin (2 * (r1.len.1 + 1) + 1))) := by
            ext i; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
              Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            have hi : i.1 < 3 := by have := i.2; dsimp [r1, stkResDepth1PlacedIdx] at *; omega
            constructor
            · intro ⟨hT, _⟩; have hOdd : i.1 % 2 = 1 := by by_contra h; unfold Band3PathTemplateRes.isPlaced at hT; simp [h] at hT
              exact Fin.ext (show i.1 = 1 by omega)
            · intro h1; rw [h1]; exact ⟨by simp [r1, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced], Nat.one_ne_zero⟩
          have hOpS : r1.template.nonRootOpenSlots = ({⟨2, by omega⟩} : Finset (Fin (2 * (r1.len.1 + 1) + 1))) := by
            ext i; simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
              Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            have hi : i.1 < 3 := by have := i.2; dsimp [r1, stkResDepth1PlacedIdx] at *; omega
            constructor
            · intro ⟨hF, h0⟩; have hNe1 : i.1 ≠ 1 := fun h1 => by
                have hE : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hE] at hF
                simp [r1, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced] at hF
              exact Fin.ext (show i.1 = 2 by omega)
            · intro h2; rw [h2]; exact ⟨by simp [r1, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced], Nat.succ_ne_zero 1⟩
          rw [hPlS, Finset.prod_singleton, hOpS, Finset.prod_singleton]
          have hPath1 : r1.pathLen = 1 := rfl
          rw [hPath1, pow_one] at hCard
          have hReg2 : r1.template.region ⟨2, by omega⟩ = reg₂ := rfl
          rw [hReg2]
          have hQ0 : 0 ≤ ((1 : ℝ) / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂) :=
            mul_nonneg (by positivity) (Real.exp_pos _).le
          have hSum28 : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r1).card : ℝ) +
              stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r1 ≤ 28 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
            linarith only [hCard, hFlLe]
          have hM := mul_le_mul_of_nonneg_right hSum28 hQ0
          linarith only [hM]
        have hC0 : 0 ≤ C_con := by dsimp [C_con]; positivity
        have hM1 := mul_le_mul h320kLe hVScLe (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r1 k).le hC0
        have hNN : 0 ≤ C_con * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂) :=
          mul_nonneg (mul_nonneg (mul_nonneg hC0 (by positivity)) (by positivity)) (Real.exp_pos _).le
        linarith
      calc _ ≤ ∑ _σ₂ : Band1StateSig p.R0,
              28 * C_con * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂) := Finset.sum_le_sum fun σ₂ _ => hEach σ₂
        _ = (Fintype.card (Band1StateSig p.R0) : ℝ) *
              (28 * C_con * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ C_stk1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂) := by
            have hCardS : (Fintype.card (Band1StateSig p.R0) : ℝ) = (2 : ℝ) ^ D := by unfold Band1StateSig; simp [Fintype.card_fun, D]
            rw [hCardS]; dsimp only [C_stk1]
            have hPow : (2 : ℝ) ^ D ≤ (2 : ℝ) ^ (2 * D) := pow_le_pow_right₀ (by norm_num) (by omega)
            have hNN : 0 ≤ 28 * C_con * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂) :=
              mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [C_con]; positivity) (by positivity)) (by positivity)) (Real.exp_pos _).le
            nlinarith
  -- Deduction 2: `StkResBoundAt` for ALL `r : StkResIdx` via strong induction on `r.len.1` using
  -- the exact depth-1-preserving envelope `geoEnv0 r := stkResDepth1Geo r * (n² ln n)^{r.len.1} + stkResGeoFloor r`!
  let geoEnv0 (r : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk) : ℝ :=
    stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.len.1 +
    stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r
  have hGeoEnv0Pos : ∀ r, 0 < geoEnv0 r := fun r => by
    dsimp only [geoEnv0]; have := stkResGeoFloor_pos hn3 r
    have : 0 ≤ stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r := Nat.cast_nonneg _
    positivity
  have hMacroInd : ∀ (m : ℕ) (r : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk),
      r.len.1 = m → IsGoodStkIdx r → ¬ stkResRetired r k st →
      stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st ≤
        (9000000 : ℝ) ^ (m + 1) * (geoEnv0 r *
          (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
          (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) := by
    intro m; induction m with
    | zero =>
      intro r hr0 hG hNotRet
      have hD := hDepth1Each r hr0 hG.2 hNotRet
      have hCardEq : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) =
          stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by
        unfold stkResDepth1Geo
        exact_mod_cast stkGeoRealizationsRes_depth1_card_eq hn p.R0 M_dir RB2 hR0RB2 hm r hr0
      have hVScEq : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k =
          geoEnv0 r * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
            (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) := by
        unfold stkResVScale; rw [stkResGeoEnv_of_len_zero hn p.R0 M_dir RB2 hm D₀ p.Mstk r hr0, hCardEq]
        have hPow0 : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.len.1 = 1 := by rw [hr0, pow_zero]
        dsimp only [geoEnv0]; rw [hPow0, mul_one]
      rw [hVScEq] at hD; rw [pow_one]
      have hW0 : 0 ≤ geoEnv0 r * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
          (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) :=
        mul_nonneg (mul_nonneg (hGeoEnv0Pos r).le (Finset.prod_nonneg fun _ _ => by positivity))
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      linarith
    | succ m' ih =>
      intro r hrm hMT hNotRet
      have hLen : 1 ≤ r.len.1 := by omega
      let r_pre := stkResPrefix r hLen
      have hr_preLen : r_pre.len.1 = m' := by dsimp [r_pre, stkResPrefix]; omega
      have hEnvStep : geoEnv0 r_pre * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) = geoEnv0 r := by
        dsimp only [geoEnv0]
        have hD1Eq : stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre =
            stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r := rfl
        have hFlStep : stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r_pre * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) =
            stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r := by
          unfold stkResGeoFloor StkResIdx.pathLen
          have hSub : r.len.1 = r_pre.len.1 + 1 := by change r.len.1 = r.len.1 - 1 + 1; omega
          by_cases hP : (r.template.region ⟨1, by omega⟩).1.isRight ∨ (r.template.region ⟨2, by omega⟩).1.isRight
          · rw [if_pos (show (r_pre.template.region ⟨1, by omega⟩).1.isRight ∨ (r_pre.template.region ⟨2, by omega⟩).1.isRight from hP),
                if_pos hP, hSub, pow_succ]; ring
          · rw [if_neg (show ¬ ((r_pre.template.region ⟨1, by omega⟩).1.isRight ∨ (r_pre.template.region ⟨2, by omega⟩).1.isRight) from hP),
                if_neg hP, hSub, pow_succ]; ring
        rw [hD1Eq, add_mul, hFlStep, mul_assoc, ← pow_succ]; congr 3; omega
      have hNotRet_pre : ¬ stkResRetired r_pre k st := by
        rintro (hR | ⟨i, hiOp, hBad⟩)
        · exact hNotRet (Or.inl hR)
        · exact hNotRet (Or.inr ⟨⟨i.1, by have := i.2; dsimp [r_pre, stkResPrefix] at *; omega⟩, by
            simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hiOp ⊢
            refine ⟨?_, hiOp.2⟩
            have h1 := hiOp.1; unfold Band3PathTemplateRes.isPlaced at h1 ⊢
            split_ifs at h1 ⊢ <;> [exact h1; rfl], hBad⟩)
      have hTr := hTrack r hMT hNotRet
      have hRawLe : stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st ≤
          stkResTV hn M_dir RB2 hm D₀ p.Mstk r k st + stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by
        have hUp := (abs_le.mp hTr).2; unfold stkResDev at hUp; linarith [hBarLeVSc r]
      -- Bound `stkResTV` via `ih r⁻` + `band3CollinearPairs_le_24_sq_log`!
      have hTVLe : stkResTV hn M_dir RB2 hm D₀ p.Mstk r k st ≤
          7680000 * (9000000 : ℝ) ^ (m' + 1) * (geoEnv0 r *
            (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
            (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) := by
        unfold stkResTV; rw [dif_pos hLen]
        let tailFac : ℝ :=
          (if r.template.midPlaced ⟨r.len.1, by omega⟩ = true then (1 : ℝ) / (n : ℝ) else 1) *
          (if r.template.midPlaced ⟨r.len.1, by omega⟩ = false then
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) else 1) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))
        have hEachTail : ∀ y : Fin n × Fin n,
            stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen y) k ≤
              7680000 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := fun y => by
          let U := stkResTail1 r hLen y
          have hCard := card_stkGeoRealizationsRes_le_stk hn3 hRB2 hR0RB2 hm U
          have hU1 : U.pathLen = 1 := rfl
          rw [hU1, pow_one] at hCard
          have hVR := (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk U k).2
          have hB0Le1 : stkBeta0Prod U k ≤ 1 := (stkBeta0Prod_bounds hn hM hDiv80k hMSize hnSize hkN U).2
          have hPlFac : ∏ i ∈ U.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (U.template.region i)) / (n : ℝ) ≤
              320000 * (if r.template.midPlaced ⟨r.len.1, by omega⟩ = true then (1 : ℝ) / (n : ℝ) else 1) := by
            by_cases hM1 : r.template.midPlaced ⟨r.len.1, by omega⟩ = true
            · rw [if_pos hM1]
              have hS : U.template.nonRootPlacedSlots = ({⟨1, by omega⟩} : Finset (Fin 3)) := by
                ext x; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
                  Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                have hx : x.1 < 3 := x.2; unfold Band3PathTemplateRes.isPlaced
                by_cases h1 : x.1 = 1
                · have hE : x = ⟨1, by omega⟩ := Fin.ext h1; rw [hE]; simp [U, stkResTail1, hM1]
                · split_ifs with hO
                  · exfalso; omega
                  · simp only [false_and, false_iff]; intro hEq; exact h1 (congrArg Fin.val hEq)
              rw [hS, Finset.prod_singleton]
              exact le_trans (div_le_div_of_nonneg_right (unifiedStepCellDensity_le hn hkN _) hnPos.le) (by ring_nf; exact le_rfl)
            · rw [if_neg hM1]
              have hS : U.template.nonRootPlacedSlots = ∅ := by
                ext x; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
                  Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                rintro ⟨hT, _⟩; unfold Band3PathTemplateRes.isPlaced at hT
                split_ifs at hT with hO; dsimp [U, stkResTail1] at hT; exact hM1 hT
              rw [hS, Finset.prod_empty]; norm_num
          have hOpFac : ∏ i ∈ U.template.nonRootOpenSlots,
                band1SigProbStep M_dir n k (band3RegionResCell (U.template.region i)) (U.template.sig i) *
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell (U.template.region i)) ≤
              (if r.template.midPlaced ⟨r.len.1, by omega⟩ = false then
                concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) else 1) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) := by
            have hSigLe1 : ∀ (c : PaperRefinedCell p.R0) (σ : Band1StateSig p.R0), band1SigProbStep M_dir n k c σ ≤ 1 := fun c σ => by
              unfold band1SigProbStep band1SigProbStepGen
              refine Finset.prod_le_one₀ (fun d _ => by
                split_ifs
                · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
                · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)
                (fun d _ => by
                  split_ifs
                  · unfold band1Beta1StepGen beta1Of; exact stk_mul_exp_neg_le_one _
                  · unfold band1Beta0StepGen beta0Of; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _)))
            have hSigNN : ∀ (c : PaperRefinedCell p.R0) (σ : Band1StateSig p.R0), 0 ≤ band1SigProbStep M_dir n k c σ := fun c σ => by
              unfold band1SigProbStep band1SigProbStepGen; refine Finset.prod_nonneg fun d _ => ?_
              split_ifs
              · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
              · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
            have hDrop : ∏ i ∈ U.template.nonRootOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (U.template.region i)) (U.template.sig i) *
                  concreteQSlCell hn M_dir RB2 k (band3RegionResCell (U.template.region i)) ≤
                ∏ i ∈ U.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (U.template.region i)) :=
              Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (hSigNN _ _) (Real.exp_pos _).le) fun _ _ =>
                mul_le_of_le_one_left (Real.exp_pos _).le (hSigLe1 _ _)
            refine le_trans hDrop (le_of_eq ?_)
            cases hM1 : r.template.midPlaced ⟨r.len.1, by omega⟩ with
            | false =>
              have hS : U.template.nonRootOpenSlots = ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin 3)) := by
                ext x; simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
                  Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
                have hx : x.1 < 3 := x.2; unfold Band3PathTemplateRes.isPlaced
                by_cases h0 : x.1 = 0
                · have hE : x = ⟨0, by omega⟩ := Fin.ext h0; rw [hE]
                  exact ⟨fun h => absurd rfl h.2, fun h => by
                    rcases h with h1 | h2
                    · exact absurd (Fin.mk.inj h1) (by omega)
                    · exact absurd (Fin.mk.inj h2) (by omega)⟩
                · rcases (by omega : x.1 = 1 ∨ x.1 = 2) with h1 | h2
                  · have hE : x = ⟨1, by omega⟩ := Fin.ext h1; rw [hE]; simp [U, stkResTail1, hM1]
                  · have hE : x = ⟨2, by omega⟩ := Fin.ext h2; rw [hE]; simp [U, stkResTail1]
              rw [hS, Finset.prod_pair (fun h => by have := Fin.mk.inj h; omega)]; simp [U, stkResTail1]
            | true =>
              have hS : U.template.nonRootOpenSlots = ({⟨2, by omega⟩} : Finset (Fin 3)) := by
                ext x; simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
                  Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                have hx : x.1 < 3 := x.2; unfold Band3PathTemplateRes.isPlaced
                by_cases h2 : x.1 = 2
                · have hE : x = ⟨2, by omega⟩ := Fin.ext h2; rw [hE]; simp [U, stkResTail1]
                · rcases (by omega : x.1 = 0 ∨ x.1 = 1) with h0 | h1
                  · have hE : x = ⟨0, by omega⟩ := Fin.ext h0; rw [hE]
                    exact ⟨fun h => absurd rfl h.2, fun h => absurd (Fin.mk.inj h) (by omega)⟩
                  · have hE : x = ⟨1, by omega⟩ := Fin.ext h1; rw [hE]; simp [U, stkResTail1, hM1]
              rw [hS, Finset.prod_singleton]; simp [U, stkResTail1]
          unfold stkResVRef
          have hM1 := mul_le_mul hCard hPlFac (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (by positivity)
          have hM2 := mul_le_mul hM1 hOpFac (Finset.prod_nonneg fun _ _ => mul_nonneg (by
            unfold band1SigProbStep band1SigProbStepGen; refine Finset.prod_nonneg fun d _ => by split_ifs <;> [exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le; exact (Real.exp_pos _).le]) (Real.exp_pos _).le) (by positivity)
          dsimp only [tailFac]; linarith [show (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) * (320000 * (if r.template.midPlaced ⟨r.len.1, by omega⟩ = true then (1 : ℝ) / (n : ℝ) else 1)) *
            ((if r.template.midPlaced ⟨r.len.1, by omega⟩ = false then concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) else 1) *
             concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) =
            7680000 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac by dsimp [tailFac]; ring]
        -- Product split: `r` slots = `r⁻` slots ⊔ `U` slots!
        have hProdSplit :
            ((∏ _i ∈ r_pre.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
             (∏ i ∈ r_pre.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_pre.template.region i)))) * tailFac =
            (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
            (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) := by
          let emb : Fin (2 * (r_pre.len.1 + 1) + 1) ↪ Fin (2 * (r.len.1 + 1) + 1) :=
            ⟨fun i => ⟨i.1, by have := i.2; dsimp [r_pre, stkResPrefix] at *; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
          have hEmbVal : ∀ a, (emb a).1 = a.1 := fun _ => rfl
          have hIsPlPre : ∀ (x : Fin (2 * (r.len.1 + 1) + 1)) (hx : x.1 < 2 * (r_pre.len.1 + 1) + 1),
              r.template.isPlaced x = r_pre.template.isPlaced ⟨x.1, hx⟩ := fun x hx => by
            unfold Band3PathTemplateRes.isPlaced
            by_cases hOdd : x.1 % 2 = 1
            · rw [dif_pos hOdd, dif_pos hOdd]; rfl
            · rw [dif_neg hOdd, dif_neg hOdd]
          have hPlSplit : r.template.nonRootPlacedSlots =
              r_pre.template.nonRootPlacedSlots.map emb ∪
                (if r.template.midPlaced ⟨r.len.1, by omega⟩ = true then ({⟨2 * r.len.1 + 1, by omega⟩} : Finset _) else ∅) := by
            ext x; simp only [Finset.mem_union, Finset.mem_map, Band3PathTemplateRes.nonRootPlacedSlots,
              Band3PathTemplateRes.placedSlots, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hxLt : x.1 < 2 * (r_pre.len.1 + 1) + 1
            · have hNotT : x ∉ (if r.template.midPlaced ⟨r.len.1, by omega⟩ = true then ({⟨2 * r.len.1 + 1, by omega⟩} : Finset _) else ∅) := by
                split_ifs
                · rw [Finset.mem_singleton]; intro h; have := congrArg Fin.val h; dsimp [r_pre, stkResPrefix] at *; omega
                · exact Finset.notMem_empty _
              rw [or_iff_left hNotT, hIsPlPre x hxLt]; constructor
              · intro hx; exact ⟨⟨x.1, hxLt⟩, ⟨hx.1, hx.2⟩, Fin.ext rfl⟩
              · rintro ⟨a, ha, rfl⟩
                have haEq : (⟨(emb a).1, hxLt⟩ : Fin (2 * (r_pre.len.1 + 1) + 1)) = a := Fin.ext (hEmbVal a)
                rw [haEq, hEmbVal]; exact ha
            · have hNotM : ¬ ∃ a, (r_pre.template.isPlaced a = true ∧ a.1 ≠ 0) ∧ emb a = x := by
                rintro ⟨a, _, rfl⟩; exact hxLt a.2
              rw [or_iff_right hNotM]
              have hx12 : x.1 = 2 * r.len.1 + 1 ∨ x.1 = 2 * r.len.1 + 2 := by have := x.2; dsimp [r_pre, stkResPrefix] at hxLt; omega
              rcases hx12 with h1 | h2
              · have hE : x = ⟨2 * r.len.1 + 1, by omega⟩ := Fin.ext h1; rw [hE]
                have hPlIff : r.template.isPlaced ⟨2 * r.len.1 + 1, by omega⟩ = r.template.midPlaced ⟨r.len.1, by omega⟩ := by
                  unfold Band3PathTemplateRes.isPlaced; simp [show (2 * r.len.1 + 1) % 2 = 1 by omega, show (2 * r.len.1 + 1) / 2 = r.len.1 by omega]
                rw [hPlIff]; cases hM1 : r.template.midPlaced ⟨r.len.1, by omega⟩ <;> simp
              · have hE : x = ⟨2 * r.len.1 + 2, by omega⟩ := Fin.ext h2; rw [hE]
                have hPlF : r.template.isPlaced ⟨2 * r.len.1 + 2, by omega⟩ = false := by
                  unfold Band3PathTemplateRes.isPlaced; simp [show (2 * r.len.1 + 2) % 2 = 0 by omega]
                rw [hPlF]; split_ifs <;> simp [Fin.ext_iff]
          have hPlDisj : Disjoint (r_pre.template.nonRootPlacedSlots.map emb)
              (if r.template.midPlaced ⟨r.len.1, by omega⟩ = true then ({⟨2 * r.len.1 + 1, by omega⟩} : Finset _) else ∅) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
            split_ifs at hx2
            · have h1 := congrArg Fin.val (Finset.mem_singleton.mp hx2)
              have ha2 : a.1 < 2 * (r.len.1 - 1 + 1) + 1 := a.2
              rw [hEmbVal] at h1; dsimp at h1; omega
            · exact Finset.notMem_empty _ hx2
          have hOpSplit : r.template.nonRootOpenSlots =
              r_pre.template.nonRootOpenSlots.map emb ∪
                (insert ⟨2 * r.len.1 + 2, by omega⟩ (if r.template.midPlaced ⟨r.len.1, by omega⟩ = false then ({⟨2 * r.len.1 + 1, by omega⟩} : Finset _) else ∅)) := by
            ext x; simp only [Finset.mem_union, Finset.mem_map, Band3PathTemplateRes.nonRootOpenSlots,
              Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hxLt : x.1 < 2 * (r_pre.len.1 + 1) + 1
            · have hNotT : ¬ (x = ⟨2 * r.len.1 + 2, by omega⟩ ∨ x ∈ (if r.template.midPlaced ⟨r.len.1, by omega⟩ = false then ({⟨2 * r.len.1 + 1, by omega⟩} : Finset _) else ∅)) := by
                rintro (hEq | hIn)
                · have := congrArg Fin.val hEq; dsimp [r_pre, stkResPrefix] at *; omega
                · split_ifs at hIn
                  · have := congrArg Fin.val (Finset.mem_singleton.mp hIn); dsimp [r_pre, stkResPrefix] at *; omega
                  · exact Finset.notMem_empty _ hIn
              rw [or_iff_left hNotT, hIsPlPre x hxLt]; constructor
              · intro hx; exact ⟨⟨x.1, hxLt⟩, ⟨hx.1, hx.2⟩, Fin.ext rfl⟩
              · rintro ⟨a, ha, rfl⟩
                have haEq : (⟨(emb a).1, hxLt⟩ : Fin (2 * (r_pre.len.1 + 1) + 1)) = a := Fin.ext (hEmbVal a)
                rw [haEq, hEmbVal]; exact ha
            · have hNotM : ¬ ∃ a, (r_pre.template.isPlaced a = false ∧ a.1 ≠ 0) ∧ emb a = x := by
                rintro ⟨a, _, rfl⟩; exact hxLt a.2
              rw [or_iff_right hNotM]
              have hx12 : x.1 = 2 * r.len.1 + 1 ∨ x.1 = 2 * r.len.1 + 2 := by have := x.2; dsimp [r_pre, stkResPrefix] at hxLt; omega
              rcases hx12 with h1 | h2
              · have hE : x = ⟨2 * r.len.1 + 1, by omega⟩ := Fin.ext h1; rw [hE]
                have hPlIff : r.template.isPlaced ⟨2 * r.len.1 + 1, by omega⟩ = r.template.midPlaced ⟨r.len.1, by omega⟩ := by
                  unfold Band3PathTemplateRes.isPlaced; simp [show (2 * r.len.1 + 1) % 2 = 1 by omega, show (2 * r.len.1 + 1) / 2 = r.len.1 by omega]
                rw [hPlIff]; cases hM1 : r.template.midPlaced ⟨r.len.1, by omega⟩ <;> simp [Fin.ext_iff]
              · have hE : x = ⟨2 * r.len.1 + 2, by omega⟩ := Fin.ext h2; rw [hE]
                have hPlF : r.template.isPlaced ⟨2 * r.len.1 + 2, by omega⟩ = false := by
                  unfold Band3PathTemplateRes.isPlaced; simp [show (2 * r.len.1 + 2) % 2 = 0 by omega]
                rw [hPlF]; simp
          have hOpDisj : Disjoint (r_pre.template.nonRootOpenSlots.map emb)
              (insert ⟨2 * r.len.1 + 2, by omega⟩ (if r.template.midPlaced ⟨r.len.1, by omega⟩ = false then ({⟨2 * r.len.1 + 1, by omega⟩} : Finset _) else ∅)) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
            rcases Finset.mem_insert.mp hx2 with hEq | hIn
            · have h1 := congrArg Fin.val hEq
              have ha2 : a.1 < 2 * (r.len.1 - 1 + 1) + 1 := a.2
              rw [hEmbVal] at h1; dsimp at h1; omega
            · split_ifs at hIn
              · have h1 := congrArg Fin.val (Finset.mem_singleton.mp hIn)
                have ha2 : a.1 < 2 * (r.len.1 - 1 + 1) + 1 := a.2
                rw [hEmbVal] at h1; dsimp at h1; omega
              · exact Finset.notMem_empty _ hIn
          have hNotInTail : (⟨2 * r.len.1 + 2, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∉
              (if r.template.midPlaced ⟨r.len.1, by omega⟩ = false then ({⟨2 * r.len.1 + 1, by omega⟩} : Finset (Fin (2 * (r.len.1 + 1) + 1))) else ∅) := by
            split_ifs
            · rw [Finset.mem_singleton]; intro h; have := congrArg Fin.val h; dsimp at this; omega
            · exact Finset.notMem_empty _
          rw [hPlSplit, Finset.prod_union hPlDisj, Finset.prod_map, hOpSplit, Finset.prod_union hOpDisj, Finset.prod_map,
              Finset.prod_insert hNotInTail]
          have hRegPre : ∀ a : Fin (2 * (r_pre.len.1 + 1) + 1),
              r.template.region (emb a) = r_pre.template.region a := fun _ => rfl
          simp_rw [hRegPre]
          dsimp only [tailFac]
          cases hM1 : r.template.midPlaced ⟨r.len.1, by omega⟩ <;>
            simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Finset.prod_empty, Finset.prod_singleton, one_mul, mul_one] <;> ring
        have hSumLe : (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
              stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) k) ≤
            stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st * (7680000 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) := by
          rw [stkResRawCount_eq_card_validSet]
          calc _ ≤ ∑ _f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
                  (7680000 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) := Finset.sum_le_sum fun f_pre _ => hEachTail _
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hIH := ih r_pre hr_preLen (stkResPrefix_isGood hLen hMT) hNotRet_pre
        have hTailNN : 0 ≤ 7680000 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := by
          dsimp only [tailFac]; have h1 : 0 ≤ (if r.template.midPlaced ⟨r.len.1, by omega⟩ = true then (1 : ℝ) / (n : ℝ) else 1) := by split_ifs <;> positivity
          have h2 : 0 ≤ (if r.template.midPlaced ⟨r.len.1, by omega⟩ = false then concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) else 1) := by split_ifs <;> [exact (Real.exp_pos _).le; norm_num]
          exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg h1 h2) (Real.exp_pos _).le)
        calc _ ≤ ((9000000 : ℝ) ^ (m' + 1) * (geoEnv0 r_pre *
                (∏ _i ∈ r_pre.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
                (∏ i ∈ r_pre.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_pre.template.region i))))) *
              (7680000 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) := le_trans hSumLe (mul_le_mul_of_nonneg_right hIH hTailNN)
          _ = 7680000 * (9000000 : ℝ) ^ (m' + 1) * ((geoEnv0 r_pre * ((n : ℝ) ^ 2 * Real.log (n : ℝ))) *
                (((∏ _i ∈ r_pre.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
                  (∏ i ∈ r_pre.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_pre.template.region i)))) * tailFac)) := by
              ring
          _ = _ := by rw [hEnvStep, hProdSplit]; ring
      -- Bound `stkResVScale r k ≤ (24^{m'+1} + 1) * geoEnv0 r * ... ≤ 1000000 * 9000000^{m'+1} * geoEnv0 r * ...`!
      have hVScLe : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k ≤
          1000000 * (9000000 : ℝ) ^ (m' + 1) * (geoEnv0 r *
            (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
            (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) := by
        unfold stkResVScale
        have hCard := card_stkGeoRealizationsRes_le_depth1_mul hn3 hRB2 hR0RB2 hm r
        have hPowEq : (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.len.1 =
            (24 : ℝ) ^ (m' + 1) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (m' + 1) := by
          rw [hrm, mul_assoc, mul_pow]
        rw [hPowEq] at hCard
        have hEnvEq : stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r = geoEnv0 r := by
          unfold stkResGeoEnv; rw [if_neg (by omega)]
        have hCardEnv : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) ≤
            (24 : ℝ) ^ (m' + 1) * geoEnv0 r := by
          have hPowR : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.len.1 = ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (m' + 1) := by rw [hrm]
          dsimp only [geoEnv0]; rw [hPowR]
          have hFl0 := (stkResGeoFloor_pos hn3 r).le
          have h1 : (24 : ℝ) ^ (m' + 1) * (stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (m' + 1)) ≤
              (24 : ℝ) ^ (m' + 1) * (stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (m' + 1) +
                stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        have hPow24 : (24 : ℝ) ^ (m' + 1) + 1 ≤ 1000000 * (9000000 : ℝ) ^ (m' + 1) := by
          have h24 : (24 : ℝ) ^ (m' + 1) ≤ (9000000 : ℝ) ^ (m' + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
          have h1 : (1 : ℝ) ≤ (9000000 : ℝ) ^ (m' + 1) := one_le_pow₀ (by norm_num)
          nlinarith
        rw [hEnvEq]
        have hGLe : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) + geoEnv0 r ≤
            (1000000 * (9000000 : ℝ) ^ (m' + 1)) * geoEnv0 r :=
          le_trans (by linarith) (mul_le_mul_of_nonneg_right hPow24 (hGeoEnv0Pos r).le)
        have hWNN : 0 ≤ (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
            (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) :=
          mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le)
            (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        have hM := mul_le_mul_of_nonneg_right hGLe hWNN
        exact le_trans (le_of_eq (by dsimp only [p]; ring)) (le_trans hM (le_of_eq (by dsimp only [p]; ring)))
      have hTotNN : 0 ≤ (9000000 : ℝ) ^ (m' + 1) * (geoEnv0 r *
          (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
          (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) :=
        mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (hGeoEnv0Pos r).le (Finset.prod_nonneg fun _ _ => by positivity))
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
      rw [pow_succ (9000000 : ℝ) (m' + 1)]; nlinarith
  refine ⟨hDepth1, fun r hGood0 hRoot hLiveOp => ?_⟩
  have hNotRet : ¬ stkResRetired r k st := by
    rintro (hR | ⟨i, hiOp, hNL | hLt⟩)
    · exact hRoot hR
    · exact hNL (hLiveOp i hiOp).1
    · exact absurd hLt (not_lt.mpr (hLiveOp i hiOp).2)
  by_cases h0 : r.len.1 = 0
  · have hD := hDepth1Each r h0 hGood0 hNotRet
    have hLe : (320001 : ℝ) ≤ C_stk_all := by
      dsimp only [C_stk_all]; have h1 : (9000000 : ℝ) ^ 1 ≤ (9000000 : ℝ) ^ p.Mstk := pow_le_pow_right₀ (by norm_num) hMstk1
      linarith [pow_one (9000000 : ℝ)]
    exact le_trans hD (mul_le_mul_of_nonneg_right hLe (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r k).le)
  · -- `1 ≤ r.len.1`: lift to `r_m := stkResMacroize r` (`geoEnv0 r_m = geoEnv0 r = stkResGeoEnv r` BY `rfl`!)!
    let r_m := stkResMacroize r
    have hNotRetM : ¬ stkResRetired r_m k st := by
      rintro (hR | ⟨i, hiOp, hBad⟩)
      · exact hRoot hR
      · rw [stkResMacroize_region_cell] at hBad
        exact hNotRet (Or.inr ⟨i, hiOp, hBad⟩)
    have hM := hMacroInd r.len.1 r_m rfl ⟨stkResMacroize_isMacroTail r, hGood0⟩ hNotRetM
    have hRawLe := stkResMacroize_rawCount_ge hn p.R0 M_dir RB2 hm D₀ p.Mstk r st
    have hPowLe : (9000000 : ℝ) ^ (r.len.1 + 1) ≤ C_stk_all := pow_le_pow_right₀ (by norm_num) r.len.2
    have hEnvEqM : geoEnv0 r_m = geoEnv0 r := rfl
    have hEnvEqR : stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r = geoEnv0 r := by
      unfold stkResGeoEnv; rw [if_neg h0]
    have hVScGe : geoEnv0 r *
        (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) ≤
        stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by
      unfold stkResVScale; rw [hEnvEqR]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith [Nat.cast_nonneg (α := ℝ) (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card])
        (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    have hCellEq : (∏ i ∈ r_m.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_m.template.region i))) =
        ∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) :=
      Finset.prod_congr rfl fun i _ => by rw [stkResMacroize_region_cell]
    have hPlEq : r_m.template.nonRootPlacedSlots = r.template.nonRootPlacedSlots := rfl
    rw [hEnvEqM, hCellEq, hPlEq] at hM
    exact le_trans hRawLe (le_trans hM (mul_le_mul hPowLe hVScGe (mul_nonneg (mul_nonneg (hGeoEnv0Pos r).le
      (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) (by dsimp [C_stk_all]; positivity)))

set_option maxHeartbeats 2400000 in
/-- Per-child scaling helper for `stkResExtendChild_props` (isolated cleanly from the sum/crushing proof). -/
private lemma stkResExtendChild_perChild (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 m_micro D₀ : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hRB2 : 1 ≤ RB2) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2) (hm : 0 < m_micro)
    {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hLt : r.len.1 + 1 < certScheduleBaseActual.Mstk) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    ∀ (c₁ c₂ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir})
      (σ₂ : Band1StateSig p.R0),
      let r_ext := stkResExtendChild r hLt c₁ c₂ σ₂
      stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_ext k ≤
        25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 k c₂.1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k ∧
      stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r_ext k ≤
        25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (concreteRhoCell n k c₁.1 / (n : ℝ)) *
          (band1SigProbStep M_dir n k c₂.1 σ₂ * concreteQSlCell hn M_dir RB2 k c₂.1) *
          stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k ∧
      stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r_ext k ≤
        (1 / (q.Bstk : ℝ)) * (25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 k c₂.1 * (320001 * Real.exp (conK1Post q)) *
          (2 * Real.exp (conK1Post q)) ^ (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ₂ d = true).card) *
          stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k := by
  intro p hn c₁ c₂ σ₂
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hBstkPos : (0 : ℝ) < (q.Bstk : ℝ) := by exact_mod_cast q.Bstk_pos
  intro r_ext
  -- Step 1: Geometric numerator bound `|G(r_ext)| + stkResGeoEnv r_ext ≤ 25 * (n² * ln n) * (|G(r)| + stkResGeoEnv r)`!
  have hGeoStep : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_ext).card : ℝ) ≤
      24 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
        ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) := by
    let proj : (Fin (2 * (r_ext.len.1 + 1) + 1) → Fin n × Fin n) → (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) :=
      fun f i => f ⟨i.1, by have := i.2; dsimp [r_ext, stkResExtendChild] at *; omega⟩
    let tailPair : (Fin (2 * (r_ext.len.1 + 1) + 1) → Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n) :=
      fun f => (f ⟨2 * (r.len.1 + 1) + 1, by dsimp [r_ext, stkResExtendChild]; omega⟩,
                f ⟨2 * (r.len.1 + 1) + 2, by dsimp [r_ext, stkResExtendChild]; omega⟩)
    let G := stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_ext
    let G0 := stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r
    have hProjMem : ∀ f ∈ G, proj f ∈ G0 := fun f hf => by
      rcases (Finset.mem_filter.mp hf).2 with ⟨hInj, hRoot, hReg, hB1, hTrip, hDist⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hEq => ?_, hRoot, fun i hi0 => ?_,
        fun i j hij => hB1 _ _ (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))),
        fun j => hTrip ⟨j.1, by have := j.2; dsimp [r_ext, stkResExtendChild] at *; omega⟩,
        fun j₁ j₂ hne => hDist ⟨j₁.1, by have := j₁.2; dsimp [r_ext, stkResExtendChild] at *; omega⟩
          ⟨j₂.1, by have := j₂.2; dsimp [r_ext, stkResExtendChild] at *; omega⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩
      · exact Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp at this; omega)
      · have hM := hReg ⟨i.1, by have := i.2; dsimp [r_ext, stkResExtendChild] at *; omega⟩ hi0
        dsimp [r_ext, stkResExtendChild] at hM; simp only [i.2, ↓reduceDIte, ↓reduceIte] at hM; exact hM
    have hFiber : ∀ g ∈ G0, ((G.filter (fun f => proj f = g)).card : ℝ) ≤ 24 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := fun g _ => by
      let y := g (Fin.last (2 * (r.len.1 + 1)))
      have hInjF : Set.InjOn tailPair (G.filter (fun f => proj f = g)) := fun f₁ hf₁ f₂ hf₂ hEq => by
        have hP1 := (Finset.mem_filter.mp hf₁).2; have hP2 := (Finset.mem_filter.mp hf₂).2
        funext i
        by_cases hi : i.1 < 2 * (r.len.1 + 1) + 1
        · have h1 := congrFun hP1 ⟨i.1, hi⟩; have h2 := congrFun hP2 ⟨i.1, hi⟩
          dsimp [proj] at h1 h2; exact h1.trans h2.symm
        · rcases (by have := i.2; dsimp [r_ext, stkResExtendChild] at *; omega : i.1 = 2 * (r.len.1 + 1) + 1 ∨ i.1 = 2 * (r.len.1 + 1) + 2) with h1 | h2
          · rw [show i = ⟨2 * (r.len.1 + 1) + 1, by dsimp [r_ext, stkResExtendChild]; omega⟩ from Fin.ext h1]; exact congrArg Prod.fst hEq
          · rw [show i = ⟨2 * (r.len.1 + 1) + 2, by dsimp [r_ext, stkResExtendChild]; omega⟩ from Fin.ext h2]; exact congrArg Prod.snd hEq
      have hSub : (G.filter (fun f => proj f = g)).image tailPair ⊆
          (Finset.univ ×ˢ Finset.univ).filter fun wz : (Fin n × Fin n) × (Fin n × Fin n) =>
            y ≠ wz.1 ∧ y ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧ Collinear (toZ y) (toZ wz.1) (toZ wz.2) ∧
            RB2 < rInfVec (primVec ((wz.1.1 : ℤ) - (y.1 : ℤ), (wz.1.2 : ℤ) - (y.2 : ℤ))) := by
        intro wz hwz; rcases Finset.mem_image.mp hwz with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfG, hProjEq⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, _, _, hTrip, _⟩
        have hyEq : f ⟨2 * (r.len.1 + 1), by dsimp [r_ext, stkResExtendChild]; omega⟩ = y := by
          have h := congrFun hProjEq (Fin.last (2 * (r.len.1 + 1)))
          dsimp [proj, y, Fin.last] at h ⊢; convert h using 2
        have hT := hTrip ⟨r.len.1 + 1, by dsimp [r_ext, stkResExtendChild]; omega⟩
        have hS0 : spineSlot (⟨r.len.1 + 1, by dsimp [r_ext, stkResExtendChild]; omega⟩ : Fin (r_ext.len.1 + 1)).castSucc =
            ⟨2 * (r.len.1 + 1), by dsimp [r_ext, stkResExtendChild]; omega⟩ := Fin.ext (by simp [spineSlot])
        have hM0 : midSlot (⟨r.len.1 + 1, by dsimp [r_ext, stkResExtendChild]; omega⟩ : Fin (r_ext.len.1 + 1)) =
            ⟨2 * (r.len.1 + 1) + 1, by dsimp [r_ext, stkResExtendChild]; omega⟩ := Fin.ext (by simp [midSlot])
        have hS1 : spineSlot (⟨r.len.1 + 1, by dsimp [r_ext, stkResExtendChild]; omega⟩ : Fin (r_ext.len.1 + 1)).succ =
            ⟨2 * (r.len.1 + 1) + 2, by dsimp [r_ext, stkResExtendChild]; omega⟩ := Fin.ext (by simp [spineSlot]; omega)
        rw [hS0, hM0, hS1, hyEq] at hT
        have hNe1 : y ≠ f ⟨2 * (r.len.1 + 1) + 1, by dsimp [r_ext, stkResExtendChild]; omega⟩ := fun h => by
          have := congrArg Fin.val (hInj (hyEq.trans h)); dsimp at this; omega
        have hNe2 : y ≠ f ⟨2 * (r.len.1 + 1) + 2, by dsimp [r_ext, stkResExtendChild]; omega⟩ := fun h => by
          have := congrArg Fin.val (hInj (hyEq.trans h)); dsimp at this; omega
        have hNe12 : f ⟨2 * (r.len.1 + 1) + 1, by dsimp [r_ext, stkResExtendChild]; omega⟩ ≠
            f ⟨2 * (r.len.1 + 1) + 2, by dsimp [r_ext, stkResExtendChild]; omega⟩ := fun h => by
          have := congrArg Fin.val (hInj h); dsimp at this; omega
        have hHtEq : bdyLineHeight (y, f ⟨2 * (r.len.1 + 1) + 2, by dsimp [r_ext, stkResExtendChild]; omega⟩) =
            rInfVec (primVec (((f ⟨2 * (r.len.1 + 1) + 1, by dsimp [r_ext, stkResExtendChild]; omega⟩).1.1 : ℤ) - (y.1.1 : ℤ),
                              ((f ⟨2 * (r.len.1 + 1) + 1, by dsimp [r_ext, stkResExtendChild]; omega⟩).2.1 : ℤ) - (y.2.1 : ℤ))) := by
          unfold bdyLineHeight; exact primVec_rInfVec_eq_of_collinear hNe2 hNe1 (collinear_symm_123 hT.1).2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          hNe1, hNe2, hNe12, hT.1, hHtEq ▸ hT.2⟩
      have hCard : (G.filter (fun f => proj f = g)).card ≤ band3CollinearPairs RB2 y Finset.univ Finset.univ := by
        rw [← Finset.card_image_of_injOn hInjF]; exact Finset.card_le_card hSub
      have hB := band3CollinearPairs_le_24_sq_log hn3 hRB2 y Finset.univ Finset.univ
      linarith [Nat.cast_le (α := ℝ).mpr hCard]
    have hDecomp : (G.card : ℝ) = ∑ g ∈ G0, ((G.filter (fun f => proj f = g)).card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := proj) (s := G) (t := G0) hProjMem)
    rw [hDecomp]
    calc _ ≤ ∑ _g ∈ G0, (24 * ((n : ℝ) ^ 2 * Real.log (n : ℝ))) := Finset.sum_le_sum hFiber
      _ = (G0.card : ℝ) * (24 * ((n : ℝ) ^ 2 * Real.log (n : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by ring
  have hEnvStep : stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_ext ≤
      ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
        (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r) := by
    have hD1Eq : stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r_ext =
        stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by
      unfold stkResDepth1Geo; dsimp only [r_ext, stkResExtendChild]
      rw [dif_pos (by omega), dif_pos (by omega)]
    have hFlStep : stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r_ext =
        ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r := by
      unfold stkResGeoFloor; dsimp only [r_ext, stkResExtendChild, StkResIdx.pathLen]
      simp only [show 1 < 2 * (r.len.1 + 1) + 1 by omega, show 2 < 2 * (r.len.1 + 1) + 1 by omega, ↓reduceDIte]
      split_ifs <;> [rw [pow_succ]; rw [pow_succ]] <;> ring
    unfold stkResGeoEnv
    have hNe0 : r_ext.len.1 ≠ 0 := by dsimp [r_ext, stkResExtendChild]; omega
    rw [if_neg hNe0, hD1Eq, hFlStep]
    have hLenE : r_ext.len.1 = r.len.1 + 1 := rfl
    rw [hLenE, pow_succ]
    by_cases hr0 : r.len.1 = 0
    · rw [if_pos hr0]
      have hPow0 : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.len.1 = 1 := by rw [hr0, pow_zero]
      rw [hPow0, one_mul]
      have hCard0 : stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r =
          ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) := by
        unfold stkResDepth1Geo
        exact_mod_cast (stkGeoRealizationsRes_depth1_card_eq hn p.R0 M_dir RB2 hR0RB2 hm r hr0).symm
      rw [hCard0]; linarith only []
    · rw [if_neg hr0]
      have hC0 : 0 ≤ ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) := Nat.cast_nonneg _
      have hNL0 : 0 ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) := by positivity
      nlinarith only [hC0, hNL0]
  have hNumStep : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_ext).card : ℝ) +
        stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_ext ≤
      25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
        (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r) := by
    have hEnv0 := (stkResGeoEnv_pos (RB2 := RB2) hn3 hm r).le
    have hNL0 : 0 ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) := by positivity
    nlinarith only [hGeoStep, hEnvStep, hEnv0, hNL0]
  -- Step 2: Exact slot-set splits for `r_ext` (`nonRootPlacedSlots = insert (2m+1) (map emb r)`, `nonRootOpenSlots = insert (2m+2) (map emb r)`)!
  let emb : Fin (2 * (r.len.1 + 1) + 1) ↪ Fin (2 * (r_ext.len.1 + 1) + 1) :=
    ⟨fun i => ⟨i.1, by have := i.2; dsimp [r_ext, stkResExtendChild] at *; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hEmbVal : ∀ a, (emb a).1 = a.1 := fun _ => rfl
  let iPl : Fin (2 * (r_ext.len.1 + 1) + 1) := ⟨2 * (r.len.1 + 1) + 1, by dsimp [r_ext, stkResExtendChild]; omega⟩
  let iOp : Fin (2 * (r_ext.len.1 + 1) + 1) := ⟨2 * (r.len.1 + 1) + 2, by dsimp [r_ext, stkResExtendChild]; omega⟩
  have hiPlNotMem : iPl ∉ r.template.nonRootPlacedSlots.map emb := by
    rw [Finset.mem_map]; rintro ⟨a, _, hEq⟩; have := congrArg Fin.val hEq; have ha2 := a.2; simp only [hEmbVal] at this; dsimp only [iPl] at this; omega
  have hiOpNotMem : iOp ∉ r.template.nonRootOpenSlots.map emb := by
    rw [Finset.mem_map]; rintro ⟨a, _, hEq⟩; have := congrArg Fin.val hEq; have ha2 := a.2; simp only [hEmbVal] at this; dsimp only [iOp] at this; omega
  have hIsPlOld : ∀ (x : Fin (2 * (r_ext.len.1 + 1) + 1)) (hx : x.1 < 2 * (r.len.1 + 1) + 1),
      r_ext.template.isPlaced x = r.template.isPlaced ⟨x.1, hx⟩ := fun x hx => by
    unfold Band3PathTemplateRes.isPlaced
    by_cases hOdd : x.1 % 2 = 1
    · rw [dif_pos hOdd, dif_pos hOdd]
      dsimp only [r_ext, stkResExtendChild]
      exact dif_pos (by omega)
    · rw [dif_neg hOdd, dif_neg hOdd]
  have hPlSplit : r_ext.template.nonRootPlacedSlots = insert iPl (r.template.nonRootPlacedSlots.map emb) := by
    ext x; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
    by_cases hx : x.1 < 2 * (r.len.1 + 1) + 1
    · have hNe : x ≠ iPl := fun h => by have := congrArg Fin.val h; dsimp [iPl] at this; omega
      rw [or_iff_right hNe, hIsPlOld x hx]; constructor
      · intro ⟨hT, h0⟩; exact ⟨⟨x.1, hx⟩, ⟨hT, h0⟩, Fin.ext rfl⟩
      · rintro ⟨a, ⟨hT, h0⟩, rfl⟩
        have haEq : (⟨(emb a).1, hx⟩ : Fin (2 * (r.len.1 + 1) + 1)) = a := Fin.ext (hEmbVal a)
        rw [haEq, hEmbVal]; exact ⟨hT, h0⟩
    · have hNotM : ¬ ∃ a, (r.template.isPlaced a = true ∧ a.1 ≠ 0) ∧ emb a = x := by
        rintro ⟨a, _, rfl⟩; exact hx a.2
      rw [or_iff_left hNotM]
      rcases (by have := x.2; dsimp [r_ext, stkResExtendChild] at *; omega : x.1 = 2 * (r.len.1 + 1) + 1 ∨ x.1 = 2 * (r.len.1 + 1) + 2) with h1 | h2
      · have hE : x = iPl := Fin.ext h1; rw [hE]; simp only [eq_self_iff_true, iff_true]
        refine ⟨?_, show 2 * (r.len.1 + 1) + 1 ≠ 0 by omega⟩
        unfold Band3PathTemplateRes.isPlaced; rw [dif_pos (show (2 * (r.len.1 + 1) + 1) % 2 = 1 by omega)]
        dsimp only [r_ext, stkResExtendChild, iPl]; rw [dif_neg (by omega)]
      · have hE : x = iOp := Fin.ext h2; rw [hE]; simp only [show iOp ≠ iPl from fun h => by have := congrArg Fin.val h; dsimp [iOp, iPl] at this; omega, iff_false]
        rintro ⟨hT, _⟩; unfold Band3PathTemplateRes.isPlaced at hT; rw [dif_neg (show ¬ (2 * (r.len.1 + 1) + 2) % 2 = 1 by omega)] at hT; cases hT
  have hOpSplit : r_ext.template.nonRootOpenSlots = insert iOp (r.template.nonRootOpenSlots.map emb) := by
    ext x; simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
    by_cases hx : x.1 < 2 * (r.len.1 + 1) + 1
    · have hNe : x ≠ iOp := fun h => by have := congrArg Fin.val h; dsimp [iOp] at this; omega
      rw [or_iff_right hNe, hIsPlOld x hx]; constructor
      · intro ⟨hF, h0⟩; exact ⟨⟨x.1, hx⟩, ⟨hF, h0⟩, Fin.ext rfl⟩
      · rintro ⟨a, ⟨hF, h0⟩, rfl⟩
        have haEq : (⟨(emb a).1, hx⟩ : Fin (2 * (r.len.1 + 1) + 1)) = a := Fin.ext (hEmbVal a)
        rw [haEq, hEmbVal]; exact ⟨hF, h0⟩
    · have hNotM : ¬ ∃ a, (r.template.isPlaced a = false ∧ a.1 ≠ 0) ∧ emb a = x := by
        rintro ⟨a, _, rfl⟩; exact hx a.2
      rw [or_iff_left hNotM]
      rcases (by have := x.2; dsimp [r_ext, stkResExtendChild] at *; omega : x.1 = 2 * (r.len.1 + 1) + 1 ∨ x.1 = 2 * (r.len.1 + 1) + 2) with h1 | h2
      · have hE : x = iPl := Fin.ext h1; rw [hE]; simp only [show iPl ≠ iOp from fun h => by have := congrArg Fin.val h; dsimp [iOp, iPl] at this; omega, iff_false]
        rintro ⟨hF, _⟩; unfold Band3PathTemplateRes.isPlaced at hF; rw [dif_pos (show (2 * (r.len.1 + 1) + 1) % 2 = 1 by omega)] at hF
        dsimp only [r_ext, stkResExtendChild, iPl] at hF; rw [dif_neg (by omega)] at hF; cases hF
      · have hE : x = iOp := Fin.ext h2; rw [hE]; simp only [eq_self_iff_true, iff_true]
        exact ⟨by unfold Band3PathTemplateRes.isPlaced; rw [dif_neg (show ¬ (2 * (r.len.1 + 1) + 2) % 2 = 1 by omega)], show 2 * (r.len.1 + 1) + 2 ≠ 0 by omega⟩
  have hRegOld : ∀ a : Fin (2 * (r.len.1 + 1) + 1), r_ext.template.region (emb a) = r.template.region a := fun a => by
    dsimp only [r_ext, stkResExtendChild]
    exact (dif_pos (show (emb a).1 < 2 * (r.len.1 + 1) + 1 by rw [hEmbVal]; exact a.2)).trans
      (congrArg r.template.region (Fin.ext (hEmbVal a)))
  have hSigOld : ∀ a : Fin (2 * (r.len.1 + 1) + 1), r_ext.template.sig (emb a) = r.template.sig a := fun a => by
    dsimp only [r_ext, stkResExtendChild]
    exact (dif_pos (show (emb a).1 < 2 * (r.len.1 + 1) + 1 by rw [hEmbVal]; exact a.2)).trans
      (congrArg r.template.sig (Fin.ext (hEmbVal a)))
  have hRegPl : band3RegionResCell (r_ext.template.region iPl) = c₁.1 := by
    dsimp [r_ext, stkResExtendChild, iPl]; rw [dif_neg (by omega), if_pos rfl]; rfl
  have hRegOp : band3RegionResCell (r_ext.template.region iOp) = c₂.1 := by
    dsimp [r_ext, stkResExtendChild, iOp]; rw [dif_neg (by omega), if_neg (by omega)]; rfl
  have hSigOp : r_ext.template.sig iOp = σ₂ := by
    dsimp [r_ext, stkResExtendChild, iOp]; rw [dif_neg (by omega)]
  -- Step 3: Deduce all 3 bounds (`vScale`, `vScaleExact`, `WCrit`)!
  have hVSc : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_ext k ≤
      25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
        concreteQSlCell hn M_dir RB2 k c₂.1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by
    unfold stkResVScale
    rw [hPlSplit, hOpSplit, Finset.prod_insert hiPlNotMem, Finset.prod_insert hiOpNotMem,
        Finset.prod_map, Finset.prod_map, hRegOp]
    simp_rw [hRegOld]
    have hTail0 : 0 ≤ ((1 : ℝ) / (n : ℝ)) * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (concreteQSlCell hn M_dir RB2 k c₂.1 * ∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) :=
      mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
        (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
    have hM := mul_le_mul_of_nonneg_right hNumStep hTail0
    dsimp only [p] at hM ⊢
    rw [mul_assoc]
    exact le_trans hM (le_of_eq (by ring))
  have hVScEx : stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r_ext k ≤
      25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (concreteRhoCell n k c₁.1 / (n : ℝ)) *
        (band1SigProbStep M_dir n k c₂.1 σ₂ * concreteQSlCell hn M_dir RB2 k c₂.1) *
        stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k := by
    rw [stkResVScaleExact_eq_prod, stkResVScaleExact_eq_prod, hPlSplit, hOpSplit,
        Finset.prod_insert hiPlNotMem, Finset.prod_insert hiOpNotMem, Finset.prod_map, Finset.prod_map,
        hRegPl, hRegOp, hSigOp]
    simp_rw [hRegOld, hSigOld]
    have hSigNN : ∀ (c : PaperRefinedCell p.R0) (σ : Band1StateSig p.R0), 0 ≤ band1SigProbStep M_dir n k c σ := fun c σ => by
      unfold band1SigProbStep band1SigProbStepGen; refine Finset.prod_nonneg fun d _ => ?_
      split_ifs
      · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
      · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
    have hTail0 : 0 ≤ (concreteRhoCell n k c₁.1 / (n : ℝ) *
          ∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
        ((band1SigProbStep M_dir n k c₂.1 σ₂ * concreteQSlCell hn M_dir RB2 k c₂.1) *
          ∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) :=
      mul_nonneg (mul_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le))
        (mul_nonneg (mul_nonneg (hSigNN _ _) (Real.exp_pos _).le) (Finset.prod_nonneg fun _ _ => mul_nonneg (hSigNN _ _) (Real.exp_pos _).le))
    have hM := mul_le_mul_of_nonneg_right hNumStep hTail0
    dsimp only [p] at hM ⊢
    rw [mul_assoc]
    exact le_trans hM (le_of_eq (by ring))
  have hWC : stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r_ext k ≤
      (1 / (q.Bstk : ℝ)) * (25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
        concreteQSlCell hn M_dir RB2 k c₂.1 * (320001 * Real.exp (conK1Post q)) *
        (2 * Real.exp (conK1Post q)) ^ (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ₂ d = true).card) *
        stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k := by
    have hPlExtra : localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k c₁.1) * (concreteRhoCell n k c₁.1 + 1) ≤
        320001 * Real.exp (conK1Post q) := by
      have hA := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteRhoCell_nonneg (n := n) k c₁.1)).2
      have hR : concreteRhoCell n k c₁.1 ≤ 320000 := unifiedStepCellDensity_le hn hkN c₁.1
      have hL0 := (localAmp_pos (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k c₁.1)).le
      have hR0 := concreteRhoCell_nonneg (n := n) k c₁.1
      nlinarith only [hA, hR, hL0, hR0, Real.exp_pos (conK1Post q)]
    have hOpExtra : (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ₂ d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k c₂.1 d) *
            (concreteBeta1Cell M_dir n k c₂.1 d + 1)) ≤
        (2 * Real.exp (conK1Post q)) ^ (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ₂ d = true).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun d _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [concreteBeta1Cell_nonneg M_dir n k c₂.1 d])) fun d _ => ?_
      have hA := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteBeta1Cell_nonneg M_dir n k c₂.1 d)).2
      have hB1 : concreteBeta1Cell M_dir n k c₂.1 d ≤ 1 := by
        unfold concreteBeta1Cell band1Beta1StepGen beta1Of
        exact stk_mul_exp_neg_le_one _
      have hL0 := (localAmp_pos (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k c₂.1 d)).le
      have hB0 := concreteBeta1Cell_nonneg M_dir n k c₂.1 d
      nlinarith only [hA, hB1, hL0, hB0, Real.exp_pos (conK1Post q)]
    have hB0Extra : (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ₂ d = false),
          band1Beta0Step M_dir n k d.1 (c₂.1.band1Band d)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => (Real.exp_pos _).le) fun d _ => (band1Beta0Step_bounds_all hn hM hDiv80k hMSize hnSize hkN d _).2
    have hB0Split : stkBeta0Prod r_ext k =
        (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ₂ d = false),
          band1Beta0Step M_dir n k d.1 (c₂.1.band1Band d)) * stkBeta0Prod r k := by
      unfold stkBeta0Prod; rw [hOpSplit, Finset.prod_insert hiOpNotMem, Finset.prod_map, hRegOp, hSigOp]
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun a _ => by simp only [hRegOld, hSigOld])
    have hCVStep : stkCV q n r_ext.pathLen = (1 / (q.Bstk : ℝ)) * stkCV q n r.pathLen := by
      unfold stkCV StkResIdx.pathLen
      have hSub : p.Mstk - (r.len.1 + 1) = (p.Mstk - (r_ext.len.1 + 1)) + 1 := by dsimp only [p, r_ext, stkResExtendChild]; omega
      rw [hSub, pow_succ]; field_simp [hBstkPos.ne'] <;> ring
    unfold stkResWCrit stkResPostGVVScaleExact; dsimp only
    rw [hCVStep, hPlSplit, hOpSplit, Finset.prod_insert hiPlNotMem, Finset.prod_insert hiOpNotMem,
        Finset.prod_map, Finset.prod_map, hRegPl, hRegOp, hSigOp, hB0Split]
    simp_rw [hRegOld, hSigOld]
    have hBaseNN : 0 ≤ conBeta0Inv * (stkCV q n r.pathLen * egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
        Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ))) *
        (∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1)) *
        (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1)) *
        stkBeta0Prod r k) := by
      have hCB0 := conBeta0Inv_pos
      have hCVPos := stkCV_pos q (n := n) (by omega) r.pathLen
      have hEPos := egloEClock_pos p n k
      have hLPos : 0 < (egloL n) ^ (-(3 * (q.Mfac : ℝ))) := Real.rpow_pos_of_pos (egloL_pos (n := n) (by omega)) _
      have hB0NN : 0 ≤ stkBeta0Prod r k := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
      have hPNN : 0 ≤ ∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1) :=
        Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg k _) zero_le_one)
      have hB1NN : 0 ≤ ∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1) :=
        Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one)
      exact mul_nonneg hCB0.le (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCVPos.le hEPos.le) hLPos.le) (Real.exp_pos _).le) hPNN) hB1NN) hB0NN)
    have hM1 : (localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k c₁.1) * (concreteRhoCell n k c₁.1 + 1)) *
          (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ₂ d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k c₂.1 d) *
              (concreteBeta1Cell M_dir n k c₂.1 d + 1)) *
          (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ₂ d = false),
            band1Beta0Step M_dir n k d.1 (c₂.1.band1Band d)) ≤
        (320001 * Real.exp (conK1Post q)) *
          (2 * Real.exp (conK1Post q)) ^ (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ₂ d = true).card := by
      calc (localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k c₁.1) * (concreteRhoCell n k c₁.1 + 1)) *
            (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ₂ d = true),
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k c₂.1 d) *
                (concreteBeta1Cell M_dir n k c₂.1 d + 1)) *
            (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ₂ d = false),
              band1Beta0Step M_dir n k d.1 (c₂.1.band1Band d))
          ≤ (localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k c₁.1) * (concreteRhoCell n k c₁.1 + 1)) *
            (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ₂ d = true),
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k c₂.1 d) *
                (concreteBeta1Cell M_dir n k c₂.1 d + 1)) :=
            mul_le_of_le_one_right (mul_nonneg (mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg (n := n) k c₁.1) zero_le_one))
              (Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one))) hB0Extra
        _ ≤ (320001 * Real.exp (conK1Post q)) *
            (2 * Real.exp (conK1Post q)) ^ (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ₂ d = true).card :=
            mul_le_mul hPlExtra hOpExtra
              (Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one)) (by positivity)
    have hM2 := mul_le_mul hM1 hVSc (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r_ext k).le (by positivity)
    have hM3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM2 (show 0 ≤ 1 / (q.Bstk : ℝ) by positivity)) hBaseNN
    exact le_trans (le_of_eq (by ring)) (le_trans hM3 (le_of_eq (by ring)))
  exact ⟨hVSc, hVScEx, hWC⟩

set_option maxHeartbeats 4000000 in
/-- **CHILD EXTENSION SCALING & `stkCgeoMin` CRUSHING (`stkResExtendChild_props`)**:
    For every `r : StkResIdx` with `r.pathLen < p.Mstk` and every `(c₁, c₂, σ₂)`:
    1. Exact slot-set decomposition for `r_ext := stkResExtendChild r hLt c₁ c₂ σ₂`;
    2. `stkResVScale r_ext k ≤ 25 * (n² * ln n) * (1 / n) * qSl(c₂) * stkResVScale r k` (ZERO `m_micro` loss!);
    3. `stkResVScaleExact r_ext k ≤ 25 * (n² * ln n) * (ρ(c₁) / n) * (sigProb(c₂, σ₂) * qSl(c₂)) * stkResVScaleExact r k`;
    4. `stkResWCrit q r_ext k ≤ (1 / q.Bstk) * 25 * (n² * ln n) * (1 / n) * qSl(c₂) * 320001 * exp(conK1Post q) * (2 * exp(conK1Post q))^(|σ₂ = true|) * stkResWCrit q r k`;
    5. Summing `pick(c₂) * stkResBarrierExact q r_ext k` over ALL `(c₁, c₂, σ₂)` is crushed by `q.Bstk`
       to `≤ (1 / 32) * p.c0 * (ln n / n) * stkResBarrierExact q r k` whenever `stkCgeoMin q.D ≤ q.Cgeo`
       and `(paperRefinedCellFinset p.R0 M_dir).card ≤ q.numCells`! -/
theorem stkResExtendChild_props (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (hCgeo : stkCgeoMin q.D q.hD_pos ≤ q.Cgeo)
    {n M_dir RB2 m_micro D₀ : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hNumCells : (paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card ≤ q.numCells)
    (hRB2 : 1 ≤ RB2) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2) (hm : 0 < m_micro)
    {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hLt : r.len.1 + 1 < certScheduleBaseActual.Mstk) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let c_beta : ℝ := (0.225 * certEpsDir) ^ D
    (∀ (c₁ c₂ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir})
      (σ₂ : Band1StateSig p.R0),
      let r_ext := stkResExtendChild r hLt c₁ c₂ σ₂
      stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_ext k ≤
        25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 k c₂.1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k ∧
      stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r_ext k ≤
        25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (concreteRhoCell n k c₁.1 / (n : ℝ)) *
          (band1SigProbStep M_dir n k c₂.1 σ₂ * concreteQSlCell hn M_dir RB2 k c₂.1) *
          stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k ∧
      stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r_ext k ≤
        (1 / (q.Bstk : ℝ)) * (25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 k c₂.1 * (320001 * Real.exp (conK1Post q)) *
          (2 * Real.exp (conK1Post q)) ^ (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ₂ d = true).card) *
          stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k) ∧
    (∀ (pick : PaperRefinedCell p.R0 → ℝ),
      (∀ c₂ ∈ paperRefinedCellFinset p.R0 M_dir, 0 ≤ pick c₂ ∧
        pick c₂ * ((n : ℝ) * concreteQSlCell hn M_dir RB2 k c₂) ≤ 2 * (p.uMax / ((n : ℝ) * c_beta))) →
      ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
        ∑ c₂ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
          ∑ σ₂ : Band1StateSig p.R0,
            pick c₂.1 * stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ c₂ σ₂) k ≤
        (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) *
          stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r k) := by
  intro p hn D c_beta
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hBstkPos : (0 : ℝ) < (q.Bstk : ℝ) := by exact_mod_cast q.Bstk_pos
  have hPathStep : r.pathLen + 1 ≤ p.Mstk := by dsimp only [p]; unfold StkResIdx.pathLen; omega
  have hFVStep : ∀ (c₁ c₂ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir})
      (σ₂ : Band1StateSig p.R0),
      stkResFV q n (stkResExtendChild r hLt c₁ c₂ σ₂).pathLen k =
        (1 / (q.Bstk : ℝ)) * stkResFV q n r.pathLen k := fun c₁ c₂ σ₂ => by
    unfold stkResFV stkCV StkResIdx.pathLen
    have hSub : p.Mstk - (r.len.1 + 1) = (p.Mstk - ((stkResExtendChild r hLt c₁ c₂ σ₂).len.1 + 1)) + 1 := by
      dsimp only [p, stkResExtendChild]; omega
    rw [hSub, pow_succ]; field_simp [hBstkPos.ne'] <;> ring
  have hPerChild := stkResExtendChild_perChild q hn3 hM hDiv80k hMSize hnSize hRB2 hR0RB2 hm hkN r hLt
  refine ⟨hPerChild, fun pick hPick => ?_⟩
  -- Step 4: Sum over `(c₁, c₂, σ₂)` and crush using `stkCgeoMin q.D ≤ q.Cgeo` and `q.Bstk`!
  let K_ref : ℕ := (paperRefinedCellFinset p.R0 M_dir).card
  have hcBetaPos : 0 < c_beta := by dsimp [c_beta]; unfold certEpsDir; positivity
  have hSumSigProb : ∀ c₂ : PaperRefinedCell p.R0, ∑ σ₂ : Band1StateSig p.R0, band1SigProbStep M_dir n k c₂ σ₂ ≤ 1 := fun c₂ => by
    unfold band1SigProbStep band1SigProbStepGen
    have hEq := (Fintype.prod_sum (fun (d : PaperBand1DirIdx p.R0) (b : Bool) =>
      if b = true then band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c₂.band1Band d)
      else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c₂.band1Band d))).symm
    change ∑ σ₂ : PaperBand1DirIdx p.R0 → Bool, _ ≤ 1
    rw [hEq]
    refine Finset.prod_le_one₀ (fun d _ => Finset.sum_nonneg fun b _ => by
      cases b <;> simp <;> [exact (Real.exp_pos _).le; (unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le)]) fun d _ => ?_
    rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
    unfold band1Beta1StepGen band1Beta0StepGen beta1Of beta0Of
    set u := band1ParamOfLoad (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c₂.band1Band d))
    have h1u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hM := mul_le_mul_of_nonneg_right h1u (Real.exp_pos (-u)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hM; linarith
  have hSumAmpSig : (∑ σ₂ : Band1StateSig p.R0,
      (2 * Real.exp (conK1Post q)) ^ (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ₂ d = true).card) =
      (1 + 2 * Real.exp (conK1Post q)) ^ D := by
    have hEq : ∀ σ₂ : Band1StateSig p.R0,
        (2 * Real.exp (conK1Post q)) ^ (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ₂ d = true).card =
        ∏ d : PaperBand1DirIdx p.R0, if σ₂ d = true then 2 * Real.exp (conK1Post q) else 1 := fun σ₂ => by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp_rw [hEq]
    change ∑ σ₂ : PaperBand1DirIdx p.R0 → Bool, _ = _
    rw [(Fintype.prod_sum (fun (_d : PaperBand1DirIdx p.R0) (b : Bool) =>
      if b = true then 2 * Real.exp (conK1Post q) else (1 : ℝ))).symm]
    refine (Finset.prod_congr rfl fun _ _ => ?_).trans (by rw [Finset.prod_const, Finset.card_univ])
    change (∑ b : Bool, if b = true then 2 * Real.exp (conK1Post q) else (1 : ℝ)) = 1 + 2 * Real.exp (conK1Post q)
    rw [Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true, add_comm]
  have hBstkCrush : ((K_ref : ℝ) ^ 2 * 50 * (p.uMax / c_beta) * (320001 * Real.exp (conK1Post q)) *
      (3 * Real.exp (conK1Post q)) ^ D) / (q.Bstk : ℝ) ≤ (1 / 32 : ℝ) * p.c0 := by
    -- Lower bound on `q.Bstk` from `Params.lean`: `q.Bstk ≥ 40 * K_ref² * q.Cgeo * (1 + uMax) * M_stk / c0`!
    have hBstkGe : 40 * (q.numCells : ℝ) ^ 2 * q.Cgeo * (1 + p.uMax) * (p.Mstk : ℝ) / p.c0 ≤ (q.Bstk : ℝ) := by
      have hCeil := Nat.le_ceil (20 * q.KC * ((p.Mstk : ℝ) + 4 * Real.exp q.K1 * q.Cstate) / p.c0)
      change _ ≤ (Nat.ceil (20 * q.KC * ((p.Mstk : ℝ) + 4 * Real.exp q.K1 * q.Cstate) / p.c0) : ℝ)
      refine le_trans ?_ hCeil
      rw [div_le_div_iff_of_pos_right p.c0_pos]
      unfold ScheduleBase.DEMParams.KC
      have hRho0 : (1 : ℝ) ≤ 1 + p.rhoMax := by dsimp only [p]; unfold certScheduleBaseActual; norm_num
      have hSt0 : (p.Mstk : ℝ) ≤ (p.Mstk : ℝ) + 4 * Real.exp q.K1 * q.Cstate := by
        have h1 : 0 ≤ 4 * Real.exp q.K1 * q.Cstate := by have := q.Cstate_pos; positivity
        linarith
      have hM1 : 2 * (q.numCells : ℝ) ^ 2 * q.Cgeo * 1 * (1 + p.uMax) ≤
          2 * (q.numCells : ℝ) ^ 2 * q.Cgeo * (1 + p.rhoMax) * (1 + p.uMax) := by
        have hBase : 0 ≤ 2 * (q.numCells : ℝ) ^ 2 * q.Cgeo := by have := q.hCgeo_ge1; positivity
        have hU0 : 0 ≤ 1 + p.uMax := by have := p.huMax_ge1; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRho0 hBase) hU0
      have hM2 := mul_le_mul (mul_le_mul_of_nonneg_left hM1 (by norm_num : (0 : ℝ) ≤ 20)) hSt0 (by positivity) (by have := q.hCgeo_ge1; have := (lt_of_lt_of_le zero_lt_one p.huMax_ge1); positivity)
      linarith
    have hKLe : (K_ref : ℝ) ^ 2 ≤ (q.numCells : ℝ) ^ 2 := by
      have : (K_ref : ℝ) ≤ (q.numCells : ℝ) := by exact_mod_cast hNumCells
      nlinarith [Nat.cast_nonneg (α := ℝ) K_ref]
    have hM20 : (20 : ℝ) ≤ (p.Mstk : ℝ) := by exact_mod_cast p.Mstk_ge_20
    have hK1Eq : conK1Post (⟨q.D, 1, 1, q.hD_pos, le_rfl, le_rfl⟩ : p.DEMParams) = conK1Post q :=
      conK1Post_eq_of_D_eq rfl
    have hCgeoLo : 100000000 * (3 * Real.exp (conK1Post q)) ^ (q.D + 1) * (1 / ((0.225 * certEpsDir) ^ q.D)) ≤ q.Cgeo := by
      have h1 : 100000000 * (3 * Real.exp (conK1Post (⟨q.D, 1, 1, q.hD_pos, le_rfl, le_rfl⟩ : p.DEMParams))) ^ (q.D + 1) *
          (1 / ((0.225 * certEpsDir) ^ q.D)) * conCstatePost ⟨q.D, 1, 1, q.hD_pos, le_rfl, le_rfl⟩ * conBeta0Inv ^ 2 *
          (1 / p.c0) * (1 + conPsiEff) ≤ q.Cgeo := le_trans (le_max_right _ _) hCgeo
      rw [hK1Eq] at h1
      have hCs1 : (1 : ℝ) ≤ conCstatePost ⟨q.D, 1, 1, q.hD_pos, le_rfl, le_rfl⟩ := by
        unfold conCstatePost
        refine one_le_pow₀ ?_
        have hE1 : (1 : ℝ) ≤ Real.exp (conK1Post ⟨q.D, 1, 1, q.hD_pos, le_rfl, le_rfl⟩) := Real.one_le_exp (conK1Post_pos _).le
        have hD1 : (0.22 * p.epsDir : ℝ) ≤ 1 := by
          have : p.epsDir ≤ 1 := p.hepsDir_le1
          linarith
        have hPos : 0 < 0.22 * p.epsDir := by have := p.hepsDir_pos; positivity
        rw [le_div_iff₀ hPos]; linarith
      have hB01 : (1 : ℝ) ≤ conBeta0Inv ^ 2 := one_le_pow₀ conBeta0Inv_ge_one
      have hc01 : (1 : ℝ) ≤ 1 / p.c0 := (one_le_div p.c0_pos).mpr (by linarith [p.c0_le_eta1_div_8, p.eta1_lt_one_div_seven])
      have hPsi1 : (1 : ℝ) ≤ 1 + conPsiEff := by have := conPsiEff_ge_two; linarith
      have hProdGe1 : (1 : ℝ) ≤ conCstatePost ⟨q.D, 1, 1, q.hD_pos, le_rfl, le_rfl⟩ * conBeta0Inv ^ 2 * (1 / p.c0) * (1 + conPsiEff) :=
        mul_le_mul (mul_le_mul (mul_le_mul hCs1 hB01 zero_le_one (by linarith)) hc01 zero_le_one (by positivity)) hPsi1 zero_le_one (by positivity) |>.trans_eq' (by ring)
      have hP0 : 0 ≤ 100000000 * (3 * Real.exp (conK1Post q)) ^ (q.D + 1) * (1 / ((0.225 * certEpsDir) ^ q.D)) := by
        unfold certEpsDir; positivity
      have hPQ := mul_le_mul_of_nonneg_left hProdGe1 hP0
      have hAssoc : (100000000 * (3 * Real.exp (conK1Post q)) ^ (q.D + 1) * (1 / ((0.225 * certEpsDir) ^ q.D))) *
          (conCstatePost ⟨q.D, 1, 1, q.hD_pos, le_rfl, le_rfl⟩ * conBeta0Inv ^ 2 * (1 / p.c0) * (1 + conPsiEff)) =
          100000000 * (3 * Real.exp (conK1Post q)) ^ (q.D + 1) * (1 / ((0.225 * certEpsDir) ^ q.D)) *
          conCstatePost ⟨q.D, 1, 1, q.hD_pos, le_rfl, le_rfl⟩ * conBeta0Inv ^ 2 * (1 / p.c0) * (1 + conPsiEff) := by ring
      linarith only [h1, hPQ, hAssoc]
    have hDExp : (3 * Real.exp (conK1Post q)) ^ (D + 1) ≤ (3 * Real.exp (conK1Post q)) ^ (q.D + 1) :=
      pow_le_pow_right₀ (by have := Real.one_le_exp (conK1Post_pos q).le; linarith) (Nat.add_le_add_right hQD 1)
    have hcBetaLe : 1 / c_beta ≤ 1 / ((0.225 * certEpsDir) ^ q.D) := by
      dsimp only [c_beta]
      exact one_div_le_one_div_of_le (by unfold certEpsDir; positivity)
        (pow_le_pow_of_le_one (by unfold certEpsDir; positivity) (by unfold certEpsDir; norm_num) hQD)
    rw [div_le_iff₀ hBstkPos]
    have hU : p.uMax ≤ 1 + p.uMax := by linarith
    have hC1 : 50 * (320001 * Real.exp (conK1Post q)) * (3 * Real.exp (conK1Post q)) ^ D ≤
        6000000 * (3 * Real.exp (conK1Post q)) ^ (q.D + 1) := by
      have h1 : (320001 * Real.exp (conK1Post q)) * (3 * Real.exp (conK1Post q)) ^ D ≤
          106667 * (3 * Real.exp (conK1Post q)) ^ (D + 1) := by rw [pow_succ']; ring_nf; exact le_rfl
      have h2 := mul_le_mul_of_nonneg_left hDExp (by norm_num : (0 : ℝ) ≤ 106667)
      nlinarith [pow_nonneg (show 0 ≤ 3 * Real.exp (conK1Post q) by positivity) (q.D + 1)]
    have hLHS : (K_ref : ℝ) ^ 2 * 50 * (p.uMax / c_beta) * (320001 * Real.exp (conK1Post q)) * (3 * Real.exp (conK1Post q)) ^ D ≤
        (q.numCells : ℝ) ^ 2 * (1 + p.uMax) * (6000000 * (3 * Real.exp (conK1Post q)) ^ (q.D + 1) * (1 / ((0.225 * certEpsDir) ^ q.D))) := by
      have hU1Pos : 0 ≤ 1 + p.uMax := by linarith [p.huMax_ge1]
      have hA := mul_le_mul hC1 hcBetaLe (by positivity) (by positivity)
      have hB := mul_le_mul hKLe hU (lt_of_lt_of_le zero_lt_one p.huMax_ge1).le (by positivity)
      have hC := mul_le_mul hB hA (by positivity) (mul_nonneg (sq_nonneg _) hU1Pos)
      calc (K_ref : ℝ) ^ 2 * 50 * (p.uMax / c_beta) * (320001 * Real.exp (conK1Post q)) * (3 * Real.exp (conK1Post q)) ^ D
          = ((K_ref : ℝ) ^ 2 * p.uMax) * ((50 * (320001 * Real.exp (conK1Post q)) * (3 * Real.exp (conK1Post q)) ^ D) * (1 / c_beta)) := by ring
        _ ≤ ((q.numCells : ℝ) ^ 2 * (1 + p.uMax)) * ((6000000 * (3 * Real.exp (conK1Post q)) ^ (q.D + 1)) * (1 / ((0.225 * certEpsDir) ^ q.D))) := hC
        _ = _ := by ring
    have hRHS : (q.numCells : ℝ) ^ 2 * (1 + p.uMax) * (6000000 * (3 * Real.exp (conK1Post q)) ^ (q.D + 1) * (1 / ((0.225 * certEpsDir) ^ q.D))) ≤
        (1 / 32 : ℝ) * p.c0 * (q.Bstk : ℝ) := by
      have hB2 : 800 * (q.numCells : ℝ) ^ 2 * q.Cgeo * (1 + p.uMax) ≤ p.c0 * (q.Bstk : ℝ) := by
        have h1 := (div_le_iff₀ p.c0_pos).mp hBstkGe
        have h2 : 800 * (q.numCells : ℝ) ^ 2 * q.Cgeo * (1 + p.uMax) ≤ 40 * (q.numCells : ℝ) ^ 2 * q.Cgeo * (1 + p.uMax) * (p.Mstk : ℝ) := by
          have hB0 : 0 ≤ 40 * (q.numCells : ℝ) ^ 2 * q.Cgeo * (1 + p.uMax) := by
            have := q.hCgeo_ge1; have := (lt_of_lt_of_le zero_lt_one p.huMax_ge1); positivity
          have hM := mul_le_mul_of_nonneg_left hM20 hB0
          linarith only [hM, show 800 * (q.numCells : ℝ) ^ 2 * q.Cgeo * (1 + p.uMax) = 40 * (q.numCells : ℝ) ^ 2 * q.Cgeo * (1 + p.uMax) * 20 by ring]
        linarith only [h1, h2]
      have h3 : (q.numCells : ℝ) ^ 2 * (1 + p.uMax) * (6000000 * (3 * Real.exp (conK1Post q)) ^ (q.D + 1) * (1 / ((0.225 * certEpsDir) ^ q.D))) ≤
          25 * (q.numCells : ℝ) ^ 2 * q.Cgeo * (1 + p.uMax) := by
        have hU0 : 0 ≤ 1 + p.uMax := by have := p.huMax_ge1; linarith
        have hC := mul_le_mul_of_nonneg_left hCgeoLo (show (0 : ℝ) ≤ 25 * (q.numCells : ℝ) ^ 2 * (1 + p.uMax) by positivity)
        have hT0 : 0 ≤ (q.numCells : ℝ) ^ 2 * (1 + p.uMax) * ((3 * Real.exp (conK1Post q)) ^ (q.D + 1) * (1 / ((0.225 * certEpsDir) ^ q.D))) := by
          unfold certEpsDir; positivity
        linarith only [hC, hT0,
          show (q.numCells : ℝ) ^ 2 * (1 + p.uMax) * (6000000 * (3 * Real.exp (conK1Post q)) ^ (q.D + 1) * (1 / ((0.225 * certEpsDir) ^ q.D))) =
            6000000 * ((q.numCells : ℝ) ^ 2 * (1 + p.uMax) * ((3 * Real.exp (conK1Post q)) ^ (q.D + 1) * (1 / ((0.225 * certEpsDir) ^ q.D)))) by ring,
          show 25 * (q.numCells : ℝ) ^ 2 * (1 + p.uMax) * (100000000 * (3 * Real.exp (conK1Post q)) ^ (q.D + 1) * (1 / ((0.225 * certEpsDir) ^ q.D))) =
            2500000000 * ((q.numCells : ℝ) ^ 2 * (1 + p.uMax) * ((3 * Real.exp (conK1Post q)) ^ (q.D + 1) * (1 / ((0.225 * certEpsDir) ^ q.D)))) by ring,
          show 25 * (q.numCells : ℝ) ^ 2 * (1 + p.uMax) * q.Cgeo = 25 * (q.numCells : ℝ) ^ 2 * q.Cgeo * (1 + p.uMax) by ring]
      linarith
    exact le_trans hLHS hRHS
  -- Combine bulk `fV * vScaleExact` and critical `2 * WCrit` parts!
  have hBulkSum : ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
        ∑ c₂ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
          ∑ σ₂ : Band1StateSig p.R0,
            pick c₂.1 * (stkResFV q n (stkResExtendChild r hLt c₁ c₂ σ₂).pathLen k *
              stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ c₂ σ₂) k) ≤
      (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) *
        (stkResFV q n r.pathLen k * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k) := by
    have hVExNN : 0 ≤ stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k :=
      le_trans (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk r k).1 (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk r k).2
    have hFV0 : 0 ≤ stkResFV q n r.pathLen k := mul_nonneg (stkCV_pos q (n := n) (by omega) r.pathLen).le (egloEClock_pos p n k).le
    have hPerPair : ∀ (c₁ c₂ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}),
        (∑ σ₂ : Band1StateSig p.R0, pick c₂.1 * (stkResFV q n (stkResExtendChild r hLt c₁ c₂ σ₂).pathLen k *
            stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ c₂ σ₂) k)) ≤
          ((50 * (p.uMax / c_beta) * 320000) / (q.Bstk : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) *
            (stkResFV q n r.pathLen k * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k) := fun c₁ c₂ => by
      have hP2 := hPick c₂.1 c₂.2
      have hRho1 : concreteRhoCell n k c₁.1 ≤ 320000 := unifiedStepCellDensity_le hn hkN c₁.1
      have hEachS : ∀ σ₂ : Band1StateSig p.R0,
          pick c₂.1 * (stkResFV q n (stkResExtendChild r hLt c₁ c₂ σ₂).pathLen k *
            stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ c₂ σ₂) k) ≤
          band1SigProbStep M_dir n k c₂.1 σ₂ * (((50 * (p.uMax / c_beta) * 320000) / (q.Bstk : ℝ)) *
            (Real.log (n : ℝ) / (n : ℝ)) * (stkResFV q n r.pathLen k * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k)) := fun σ₂ => by
        rw [hFVStep c₁ c₂ σ₂]
        have hE := (hPerChild c₁ c₂ σ₂).2.1
        have hSigNN : 0 ≤ band1SigProbStep M_dir n k c₂.1 σ₂ := by
          unfold band1SigProbStep band1SigProbStepGen; refine Finset.prod_nonneg fun d _ => ?_
          split_ifs
          · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
          · exact (Real.exp_pos _).le
        have hPQ : pick c₂.1 * ((n : ℝ) * concreteQSlCell hn M_dir RB2 k c₂.1) ≤ 2 * (p.uMax / ((n : ℝ) * c_beta)) := hP2.2
        calc pick c₂.1 * ((1 / (q.Bstk : ℝ)) * stkResFV q n r.pathLen k *
                stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ c₂ σ₂) k)
            ≤ pick c₂.1 * ((1 / (q.Bstk : ℝ)) * stkResFV q n r.pathLen k *
                (25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (concreteRhoCell n k c₁.1 / (n : ℝ)) *
                  (band1SigProbStep M_dir n k c₂.1 σ₂ * concreteQSlCell hn M_dir RB2 k c₂.1) *
                  stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by positivity)) hP2.1
          _ = (pick c₂.1 * ((n : ℝ) * concreteQSlCell hn M_dir RB2 k c₂.1)) * concreteRhoCell n k c₁.1 *
                (25 * Real.log (n : ℝ) / (q.Bstk : ℝ) * band1SigProbStep M_dir n k c₂.1 σ₂ *
                  (stkResFV q n r.pathLen k * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k)) := by
              field_simp [hnPos.ne', hBstkPos.ne'] <;> ring
          _ ≤ (2 * (p.uMax / ((n : ℝ) * c_beta))) * 320000 *
                (25 * Real.log (n : ℝ) / (q.Bstk : ℝ) * band1SigProbStep M_dir n k c₂.1 σ₂ *
                  (stkResFV q n r.pathLen k * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hPQ hRho1 (concreteRhoCell_nonneg _ _) (by have := (lt_of_lt_of_le zero_lt_one p.huMax_ge1); positivity)) (by positivity)
          _ = _ := by field_simp [hnPos.ne', hBstkPos.ne', hcBetaPos.ne'] <;> ring
      calc _ ≤ (∑ σ₂ : Band1StateSig p.R0, band1SigProbStep M_dir n k c₂.1 σ₂) * _ := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum fun σ₂ _ => hEachS σ₂
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hSumSigProb c₂.1) (by have := (lt_of_lt_of_le zero_lt_one p.huMax_ge1); positivity)
        _ = _ := one_mul _
    calc _ ≤ ∑ _c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
            ∑ _c₂ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
              ((50 * (p.uMax / c_beta) * 320000) / (q.Bstk : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) *
                (stkResFV q n r.pathLen k * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k) :=
          Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun c₂ _ => hPerPair c₁ c₂
      _ = (((K_ref : ℝ) ^ 2 * 50 * (p.uMax / c_beta) * 320000) / (q.Bstk : ℝ)) *
            ((Real.log (n : ℝ) / (n : ℝ)) * (stkResFV q n r.pathLen k * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, K_ref]; ring
      _ ≤ ((1 / 32 : ℝ) * p.c0) * ((Real.log (n : ℝ) / (n : ℝ)) * (stkResFV q n r.pathLen k * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k)) := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hBstkCrush) (by positivity)
          refine div_le_div_of_nonneg_right ?_ hBstkPos.le
          have hE1 : (1 : ℝ) ≤ Real.exp (conK1Post q) := Real.one_le_exp (conK1Post_pos q).le
          have h31 : (1 : ℝ) ≤ (3 * Real.exp (conK1Post q)) ^ D := one_le_pow₀ (by linarith)
          have hCoef : (320000 : ℝ) ≤ (320001 * Real.exp (conK1Post q)) * (3 * Real.exp (conK1Post q)) ^ D := by nlinarith only [hE1, h31]
          have hPre0 : 0 ≤ (K_ref : ℝ) ^ 2 * 50 * (p.uMax / c_beta) := by have := (lt_of_lt_of_le zero_lt_one p.huMax_ge1); positivity
          exact (mul_le_mul_of_nonneg_left hCoef hPre0).trans_eq (by ring)
      _ = _ := by ring
  have hCritSum : ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
        ∑ c₂ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
          ∑ σ₂ : Band1StateSig p.R0,
            pick c₂.1 * (2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ c₂ σ₂) k) ≤
      (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) *
        (2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k) := by
    have hW0 : 0 ≤ stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k := by
      unfold stkResWCrit stkResPostGVVScaleExact; dsimp only
      have hCB0 := conBeta0Inv_pos
      have hCVPos := stkCV_pos q (n := n) (by omega) r.pathLen
      have hEPos := egloEClock_pos p n k
      have hLPos : 0 < (egloL n) ^ (-(3 * (q.Mfac : ℝ))) := Real.rpow_pos_of_pos (egloL_pos (n := n) (by omega)) _
      have hVPos := stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r k
      have hB0NN : 0 ≤ stkBeta0Prod r k := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
      have hPNN : 0 ≤ ∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k (band3RegionResCell (r.template.region i)) + 1) :=
        Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg k _) zero_le_one)
      have hB1NN : 0 ≤ ∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d + 1) :=
        Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n k _ _) zero_le_one)
      exact mul_nonneg hCB0.le (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCVPos.le hEPos.le) hLPos.le) (Real.exp_pos _).le) hPNN) hB1NN) hVPos.le) hB0NN)
    have hPerPair : ∀ (c₁ c₂ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}),
        (∑ σ₂ : Band1StateSig p.R0, pick c₂.1 * (2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ c₂ σ₂) k)) ≤
          ((50 * (p.uMax / c_beta) * (320001 * Real.exp (conK1Post q)) * (3 * Real.exp (conK1Post q)) ^ D) / (q.Bstk : ℝ)) *
            (Real.log (n : ℝ) / (n : ℝ)) * (2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k) := fun c₁ c₂ => by
      have hP2 := hPick c₂.1 c₂.2
      have hEachS : ∀ σ₂ : Band1StateSig p.R0,
          pick c₂.1 * (2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ c₂ σ₂) k) ≤
          (2 * Real.exp (conK1Post q)) ^ (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ₂ d = true).card *
            (((50 * (p.uMax / c_beta) * (320001 * Real.exp (conK1Post q))) / (q.Bstk : ℝ)) *
              (Real.log (n : ℝ) / (n : ℝ)) * (2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k)) := fun σ₂ => by
        have hW := (hPerChild c₁ c₂ σ₂).2.2
        have hPQ : pick c₂.1 * ((n : ℝ) * concreteQSlCell hn M_dir RB2 k c₂.1) ≤ 2 * (p.uMax / ((n : ℝ) * c_beta)) := hP2.2
        calc pick c₂.1 * (2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ c₂ σ₂) k)
            ≤ pick c₂.1 * (2 * ((1 / (q.Bstk : ℝ)) * (25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
                concreteQSlCell hn M_dir RB2 k c₂.1 * (320001 * Real.exp (conK1Post q)) *
                (2 * Real.exp (conK1Post q)) ^ (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ₂ d = true).card) *
                stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (by norm_num)) hP2.1
          _ = (pick c₂.1 * ((n : ℝ) * concreteQSlCell hn M_dir RB2 k c₂.1)) *
                ((2 * Real.exp (conK1Post q)) ^ (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ₂ d = true).card *
                  (25 * (320001 * Real.exp (conK1Post q)) * Real.log (n : ℝ) / (q.Bstk : ℝ) *
                    (2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k))) := by
              field_simp [hnPos.ne', hBstkPos.ne'] <;> ring
          _ ≤ (2 * (p.uMax / ((n : ℝ) * c_beta))) *
                ((2 * Real.exp (conK1Post q)) ^ (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ₂ d = true).card *
                  (25 * (320001 * Real.exp (conK1Post q)) * Real.log (n : ℝ) / (q.Bstk : ℝ) *
                    (2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k))) :=
              mul_le_mul_of_nonneg_right hPQ (by positivity)
          _ = _ := by field_simp [hnPos.ne', hBstkPos.ne', hcBetaPos.ne'] <;> ring
      have h12 : (1 + 2 * Real.exp (conK1Post q)) ^ D ≤ (3 * Real.exp (conK1Post q)) ^ D :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.one_le_exp (conK1Post_pos q).le]) D
      calc _ ≤ (∑ σ₂ : Band1StateSig p.R0, (2 * Real.exp (conK1Post q)) ^ (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ₂ d = true).card) * _ := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum fun σ₂ _ => hEachS σ₂
        _ = (1 + 2 * Real.exp (conK1Post q)) ^ D * _ := by rw [hSumAmpSig]
        _ ≤ (3 * Real.exp (conK1Post q)) ^ D * _ := mul_le_mul_of_nonneg_right h12 (by have := (lt_of_lt_of_le zero_lt_one p.huMax_ge1); positivity)
        _ = _ := by ring
    calc _ ≤ ∑ _c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
            ∑ _c₂ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
              ((50 * (p.uMax / c_beta) * (320001 * Real.exp (conK1Post q)) * (3 * Real.exp (conK1Post q)) ^ D) / (q.Bstk : ℝ)) *
                (Real.log (n : ℝ) / (n : ℝ)) * (2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k) :=
          Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun c₂ _ => hPerPair c₁ c₂
      _ = (((K_ref : ℝ) ^ 2 * 50 * (p.uMax / c_beta) * (320001 * Real.exp (conK1Post q)) * (3 * Real.exp (conK1Post q)) ^ D) / (q.Bstk : ℝ)) *
            ((Real.log (n : ℝ) / (n : ℝ)) * (2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, K_ref]; ring
      _ ≤ ((1 / 32 : ℝ) * p.c0) * ((Real.log (n : ℝ) / (n : ℝ)) * (2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k)) :=
          mul_le_mul_of_nonneg_right hBstkCrush (by positivity)
      _ = _ := by ring
  have hSplitSum : (∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
        ∑ c₂ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
          ∑ σ₂ : Band1StateSig p.R0,
            pick c₂.1 * stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ c₂ σ₂) k) =
      (∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
        ∑ c₂ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
          ∑ σ₂ : Band1StateSig p.R0,
            pick c₂.1 * (stkResFV q n (stkResExtendChild r hLt c₁ c₂ σ₂).pathLen k *
              stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ c₂ σ₂) k)) +
      (∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
        ∑ c₂ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
          ∑ σ₂ : Band1StateSig p.R0,
            pick c₂.1 * (2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ c₂ σ₂) k)) := by
    simp only [stkResBarrierExact, mul_add, Finset.sum_add_distrib]
  rw [hSplitSum]; unfold stkResBarrierExact; linarith

/-- Canonical `n`-independent `O(1/n)` relative polygon-area accuracy constant for refined cells
    at direction resolution `M_dir`, padded by `+ 1` around `|·|` so `unfold certAreaErrConst; positivity`
    immediately proves strict positivity `0 < certAreaErrConst M_dir`. -/
noncomputable def certAreaErrConst (M_dir : ℕ) : ℝ :=
  1 + |if h : 0 < M_dir then
    (exists_N_areaAcc_inv_n (R0 := certScheduleBaseActual.R0) h).choose
  else 0|

/-- Uniform `O(1/n)` relative polygon-area accuracy bound with explicit constant `certAreaErrConst M_dir`. -/
theorem exists_N_certAreaErrConst {M_dir : ℕ} (hM : 0 < M_dir) :
    ∃ N_area : ℕ, 3 ≤ N_area ∧ ∀ n ≥ N_area, ∀ (hn : 0 < n),
      ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
        (paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c).card ≠ 0 →
        0 < polyArea certScheduleBaseActual.R0 M_dir c ∧
        |polyArea certScheduleBaseActual.R0 M_dir c * ((n : ℝ) ^ 2) /
          ((paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c).card : ℝ) - 1| ≤
          certAreaErrConst M_dir / (n : ℝ) := by
  have hSpec := (exists_N_areaAcc_inv_n (R0 := certScheduleBaseActual.R0) hM).choose_spec
  set C_a := (exists_N_areaAcc_inv_n (R0 := certScheduleBaseActual.R0) hM).choose
  rcases hSpec.2 with ⟨N_area, hN3, hArea⟩
  refine ⟨N_area, hN3, fun n hnGe hn c hc hNE => ?_⟩
  rcases (hArea n hnGe hn).2 c hc hNE with ⟨hPos, hLe⟩
  refine ⟨hPos, le_trans hLe (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))⟩
  unfold certAreaErrConst
  rw [dif_pos hM, abs_of_pos hSpec.1]
  linarith

/-- For any `C : ℝ` and `δ < 0`, `C * x ^ δ = o(1)` as `x → ∞`. -/
lemma isLittleO_const_rpow_atTop_of_neg {C δ : ℝ} (hδ : δ < 0) :
    (fun x : ℝ => C * x ^ δ) =o[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hT : Tendsto (fun x : ℝ => x ^ δ) atTop (nhds 0) := by
    simpa [neg_neg] using tendsto_rpow_neg_atTop (show 0 < -δ by linarith)
  have hT' : Tendsto (fun x : ℝ => |C| * x ^ δ) atTop (nhds 0) := by
    simpa using hT.const_mul |C|
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hT' ε hε
  refine Filter.eventually_atTop.mpr ⟨max 1 M, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxM : M ≤ x := le_trans (le_max_right _ _) hx
  have hDist := hM x hxM
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg C) (Real.rpow_nonneg (by linarith) δ))] at hDist
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) δ), norm_one, mul_one]
  exact hDist.le

/-- For any `m : ℕ` and `δ > 0`, `(egloL n) ^ m * n ^ (-δ) = o(1)` as `n → ∞`. -/
lemma isLittleO_egloL_pow_rpow_neg (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    (fun n : ℕ => (egloL n) ^ m * (n : ℝ) ^ (-δ)) =o[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  by_cases hm0 : m = 0
  · subst hm0
    have hEv := (isLittleO_const_rpow_atTop_of_neg (C := (1 : ℝ)) (δ := -δ) (by linarith)).bound hε
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hEv
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil M + 1, fun n hn => ?_⟩
    have h1 := hM (n : ℝ) (le_trans (Nat.le_ceil M) (by exact_mod_cast (by omega : Nat.ceil M ≤ n)))
    simpa [pow_zero] using h1
  · have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hδ' : 0 < δ / (m : ℝ) := div_pos hδ hmPos
    have hEpsRootPos : 0 < min 1 ε := lt_min zero_lt_one hε
    have hEv := (isLittleO_log_rpow_atTop hδ').bound hEpsRootPos
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hEv
    refine Filter.eventually_atTop.mpr ⟨max 3 (Nat.ceil M + 1), fun n hn => ?_⟩
    have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hB := hM (n : ℝ) (le_trans (Nat.le_ceil M) (by exact_mod_cast (by omega : Nat.ceil M ≤ n)))
    simp only [Real.norm_eq_abs, abs_of_nonneg hLogPos.le, abs_of_nonneg (Real.rpow_nonneg hnPos.le _)] at hB
    have hL1 : 1 ≤ egloL n := egloL_ge_one (by omega)
    have hLPos : 0 ≤ egloL n := le_trans zero_le_one hL1
    have hSq : (egloL n) ^ m ≤ (Real.log (n : ℝ)) ^ m := by
      have hSqE : (egloL n) ^ 2 = Real.log (n : ℝ) := egloL_sq_eq_log (by omega)
      calc (egloL n) ^ m ≤ (egloL n) ^ (2 * m) := pow_le_pow_right₀ hL1 (by omega)
        _ = ((egloL n) ^ 2) ^ m := by rw [pow_mul]
        _ = (Real.log (n : ℝ)) ^ m := by rw [hSqE]
    have hPow := pow_le_pow_left₀ hLogPos.le hB m
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (δ / (m : ℝ))) m, ← Real.rpow_mul hnPos.le,
        div_mul_cancel₀ δ hmPos.ne'] at hPow
    have hMinPow : (min 1 ε) ^ m ≤ ε := by
      have hLe1 : min 1 ε ≤ 1 := min_le_left _ _
      have hLeE : min 1 ε ≤ ε := min_le_right _ _
      calc (min 1 ε) ^ m ≤ (min 1 ε) ^ 1 := pow_le_pow_of_le_one hEpsRootPos.le hLe1 (Nat.pos_of_ne_zero hm0)
        _ = min 1 ε := pow_one _
        _ ≤ ε := hLeE
    have hNN : 0 ≤ (egloL n) ^ m * (n : ℝ) ^ (-δ) := mul_nonneg (pow_nonneg hLPos m) (Real.rpow_nonneg hnPos.le _)
    rw [Real.norm_eq_abs, abs_of_nonneg hNN, norm_one, mul_one]
    calc (egloL n) ^ m * (n : ℝ) ^ (-δ)
        ≤ ((min 1 ε) ^ m * (n : ℝ) ^ δ) * (n : ℝ) ^ (-δ) :=
          mul_le_mul_of_nonneg_right (le_trans hSq hPow) (Real.rpow_nonneg hnPos.le _)
      _ = (min 1 ε) ^ m * ((n : ℝ) ^ δ * (n : ℝ) ^ (-δ)) := by ring
      _ = (min 1 ε) ^ m := by rw [← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ ε := hMinPow

set_option maxHeartbeats 3200000 in
/-- **EXACT POINTWISE `band3DelProb` APPROXIMATION FROM `StkTrackAt` (`band3DelProb_pt_err_of_stkTrackAt`)**:
    On any `FullBand1Invariant + StateInvariant` state obeying `StkTrackAt` and `¬ ruleGloEgloQ`,
    produces the exact `O(stkResFV q n 1 j * (ln n / n))` error bound with `D₀`-independent constant
    `C_B3(M_dir, D)` and exact `(egloL n)^15` (ZERO extra log factor — directly discharges BOTH
    Lemma 6.6 outer-leaf drift AND `EgloRSDepth1StkBound.hB3Pt` at `A_stk = 8`!)! -/
theorem band3DelProb_pt_err_of_stkTrackAt (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ)) :
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref : ℕ := (paperRefinedCellFinset p.R0 M_dir).card
    let c_beta : ℝ := (0.225 * certEpsDir) ^ D
    let C_B3 : ℝ := (K_ref : ℝ) ^ 2 * (2 : ℝ) ^ D * (2 * p.uMax / c_beta) * 320001 * 25 + 2
    ∃ N_b3 : ℕ, 100 ≤ N_b3 ∧ ∀ n ≥ N_b3, ∀ (hn : 0 < n) (RB2 m_micro D₀ : ℕ)
      (hR0RB2 : p.R0 ≤ RB2) (hRB2 : 1 ≤ RB2) (hm : 0 < m_micro)
      (hCover : ∀ u : Fin n × Fin n, paperRefinedCellOfPt hn p.R0 M_dir u ∈ paperRefinedCellFinset p.R0 M_dir)
      (hAreaAcc : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
        (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
        0 < polyArea p.R0 M_dir c ∧
        |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) - 1| ≤
          certAreaErrConst M_dir / (n : ℝ))
      (hScaleSum : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, 0 < polyArea p.R0 M_dir c →
        let m := egloMicroGridM p n
        let hm' : 0 < m := egloMicroGridM_pos p n
        let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
          (microSubCellPts hn p.R0 M_dir hm' ⟨c, ij.1, ij.2⟩).Nonempty
        (nonEmptySq.card : ℝ) * egloScaleB n m ≤ 3 * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ))
      (hQSlLo : ∀ j ≤ Nat.floor (certMass * (n : ℝ)), ∀ c : PaperRefinedCell p.R0,
        paperRefinedCellIsLive p.R0 c → j ≤ paperRefinedCellExitTick n p.R0 c →
        (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 j c)
      (j : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (hjLt : j.1 < Nat.floor (certMass * (n : ℝ)))
      (pref : Fin (j.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let st := pref (Fin.last j.1)
      FullBand1Invariant spec st →
      StateInvariant j.1 st.toProcessState →
      ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) j pref →
      StkTrackAt q hn M_dir RB2 m_micro D₀ hm j.1 st →
      ∀ v ∈ st.openSet,
        |band3DelProb spec j.1 st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j.1 v * (Real.log (n : ℝ) / (n : ℝ))| ≤
          C_B3 * stkResFV q n 1 j.1 * (Real.log (n : ℝ) / (n : ℝ)) := by
  intro p D K_ref c_beta C_B3
  have hcBetaPos : 0 < c_beta := by dsimp [c_beta]; unfold certEpsDir; positivity
  obtain ⟨N_d1, _, hD1⟩ := stkResBarrierExact_depth1_le q hQD hM hDiv80k hMSize
  -- Thresholds for `errPick * certAlphaDiscDerivMax ≤ stkResFV q n 1 j` and `selfHit ≤ stkResFV * (ln n / n)`!
  set C_q_base : ℝ := (Nat.ceil (4 * q.Cstate / p.c0) : ℝ)
  have hCqBasePos : 0 < C_q_base := by
    dsimp [C_q_base]; exact_mod_cast Nat.ceil_pos.mpr (by have := q.Cstate_pos; have := p.c0_pos; positivity)
  set C_eQ : ℝ := (6 / c_beta) * C_q_base * (certAlphaDiscDerivMax + 1) + 1
  have hEvQ := (isLittleO_egloL_pow_rpow_neg 50 (p.eta1 / 40) (by have := p.eta1_pos; positivity)).bound
    (show (0 : ℝ) < 1 / (4 * C_eQ) by dsimp [C_eQ]; unfold certAlphaDiscDerivMax; positivity)
  obtain ⟨N_q, hNq⟩ := Filter.eventually_atTop.mp hEvQ
  let N_area := Nat.ceil (2 * certAreaErrConst M_dir * (certAlphaDiscDerivMax + 1) * (4 / c_beta + 4)) + 10
  let N_sn := Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) + 1
  let N_self := Nat.ceil (((4 * p.uMax / c_beta) + 1) ^ (4 : ℕ)) + 100
  have hEvSelf := (isLittleO_const_rpow_atTop_of_neg (C := 4 * p.uMax / c_beta + 1)
    (δ := -(96 / 100 * certEps0 - p.eta1 / 4)) (by have hE : p.eta1 ≤ certEps0 := p.eta1_le_eps0; have hE0 : 0 < certEps0 := p.heps0_pos; linarith only [hE, hE0])).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨M_s, hMs⟩ := Filter.eventually_atTop.mp hEvSelf
  have hEvTol := (isLittleO_egloL_pow_rpow_neg 50 ((6 / 5 : ℝ) * (p.eta1 / 8)) (by have := p.eta1_pos; positivity)).bound
    (show (0 : ℝ) < ((1 / 2 : ℝ) * c_beta) / (3 * C_q_base) by positivity)
  obtain ⟨N_t, hNt⟩ := Filter.eventually_atTop.mp hEvTol
  have hEvA := (isLittleO_const_rpow_atTop_of_neg (C := 2 * certAreaErrConst M_dir * (certAlphaDiscDerivMax + 1))
    (δ := -(1 - p.eta1 / 4)) (by have := p.eta1_lt_one_div_seven; linarith)).bound (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨M_a, hMa⟩ := Filter.eventually_atTop.mp hEvA
  refine ⟨max (max (max 100 N_d1) (max N_area N_sn)) (max (max N_q (Nat.ceil M_s + 1)) (max N_t (Nat.ceil M_a + 1))),
    by omega, fun n hnGe hn => ?_⟩
  intro RB2 m_micro D₀ hR0RB2 hRB2 hm hCover hAreaAcc hScaleSum hQSlLo j hjLt pref spec st hInv1 hInvSt hNotQ hTrack v hvOpen
  have hn100 : 100 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hnD1 : N_d1 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  set c_Q : ℝ := egloCQ p q n
  have hcQ0 : 0 ≤ c_Q := (egloCQ_pos p q (by omega)).le
  have hcQEq : c_Q = C_q_base * (egloL n) ^ 50 := by
    dsimp [c_Q, C_q_base]; unfold egloCQ egloCS egloCR; ring
  have hSn : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have hDenPos : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir := by unfold certEpsDir; norm_num
    have hCeil : (Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by dsimp only [N_sn] at hnGe; omega : Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) ≤ n)
    have := (div_le_iff₀ hDenPos).mp (le_trans (Nat.le_ceil _) hCeil)
    linarith
  have hEClockB := egloEClock_bounds p (k := j.1) (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hjLt.le)
  have hFVGeE : egloEClock p n j.1 ≤ stkResFV q n 1 j.1 := by
    unfold stkResFV stkCV
    have h1 : (1 : ℝ) ≤ (egloL n) ^ 15 * (q.Bstk : ℝ) ^ (p.Mstk - 1) :=
      mul_le_mul (one_le_pow₀ hLGe1) (one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp q.Bstk_pos))) zero_le_one (by positivity) |>.trans_eq' (by ring)
    nlinarith [egloEClock_pos p n j.1]
  have hFVGePow : (n : ℝ) ^ (-(p.eta1 / 4)) ≤ stkResFV q n 1 j.1 := le_trans hEClockB.1 hFVGeE
  have hTolHalf : 3 * c_Q * (egloEClock p n j.1) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * c_beta := by
    have h1 : (egloEClock p n j.1) ^ ((6 : ℝ) / 5) ≤ (n : ℝ) ^ (-((6 / 5 : ℝ) * (p.eta1 / 8))) := by
      have hPow := Real.rpow_le_rpow (egloEClock_pos p n j.1).le hEClockB.2.1 (by norm_num : (0 : ℝ) ≤ 6 / 5)
      rwa [← Real.rpow_mul hnPos.le, show -(p.eta1 / 8) * (6 / 5 : ℝ) = -((6 / 5 : ℝ) * (p.eta1 / 8)) by ring] at hPow
    have h2 := hNt n (by omega)
    have hNN : 0 ≤ (egloL n) ^ 50 * (n : ℝ) ^ (-((6 / 5 : ℝ) * (p.eta1 / 8))) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hNN, norm_one, mul_one] at h2
    calc 3 * c_Q * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)
        ≤ (3 * C_q_base) * ((egloL n) ^ 50 * (n : ℝ) ^ (-((6 / 5 : ℝ) * (p.eta1 / 8)))) := by
          rw [hcQEq]; nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 * C_q_base * (egloL n) ^ 50 by positivity)]
      _ ≤ (3 * C_q_base) * (((1 / 2 : ℝ) * c_beta) / (3 * C_q_base)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 / 2 : ℝ) * c_beta := by field_simp [hCqBasePos.ne']
  set ε_area : ℝ := certAreaErrConst M_dir / (n : ℝ)
  have hεA0 : 0 ≤ ε_area := by dsimp [ε_area]; unfold certAreaErrConst; positivity
  have hεAHalf : ε_area ≤ 1 / 2 := by
    dsimp [ε_area]; rw [div_le_iff₀ hnPos]
    have h1 : 2 * certAreaErrConst M_dir * (certAlphaDiscDerivMax + 1) * (4 / c_beta + 4) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (by dsimp only [N_area] at hnGe; omega : Nat.ceil (2 * certAreaErrConst M_dir * (certAlphaDiscDerivMax + 1) * (4 / c_beta + 4)) ≤ n))
    have hA1 : (1 : ℝ) ≤ certAlphaDiscDerivMax + 1 := by unfold certAlphaDiscDerivMax; linarith
    have hC4 : (4 : ℝ) ≤ 4 / c_beta + 4 := by linarith [show 0 < 4 / c_beta by positivity]
    have hNN : 0 ≤ certAreaErrConst M_dir := by unfold certAreaErrConst; positivity
    have hProd : 2 * certAreaErrConst M_dir * (1 * 4) ≤
        2 * certAreaErrConst M_dir * ((certAlphaDiscDerivMax + 1) * (4 / c_beta + 4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hA1 hC4 (by norm_num) (by linarith only [hA1])) (by linarith only [hNN])
    linarith only [h1, hProd, hNN,
      show 2 * certAreaErrConst M_dir * ((certAlphaDiscDerivMax + 1) * (4 / c_beta + 4)) =
        2 * certAreaErrConst M_dir * (certAlphaDiscDerivMax + 1) * (4 / c_beta + 4) by ring]
  set errPick : ℝ := 2 * ε_area + (6 / c_beta) * c_Q * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)
  have hErrTight : errPick * (certAlphaDiscDerivMax + 1) ≤ (1 / 2 : ℝ) * stkResFV q n 1 j.1 ∧ errPick ≤ 1 := by
    have hP1 : 2 * ε_area * (certAlphaDiscDerivMax + 1) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(p.eta1 / 4)) := by
      have hB := hMa (n : ℝ) (le_trans (Nat.le_ceil M_a) (by exact_mod_cast (by omega : Nat.ceil M_a ≤ n)))
      simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 2 * certAreaErrConst M_dir * (certAlphaDiscDerivMax + 1) * (n : ℝ) ^ (-(1 - p.eta1 / 4)) by unfold certAreaErrConst certAlphaDiscDerivMax; positivity), norm_one, mul_one] at hB
      have hEq : 2 * ε_area * (certAlphaDiscDerivMax + 1) =
          (2 * certAreaErrConst M_dir * (certAlphaDiscDerivMax + 1) * (n : ℝ) ^ (-(1 - p.eta1 / 4))) * (n : ℝ) ^ (-(p.eta1 / 4)) := by
        dsimp only [ε_area]
        rw [show (2 * certAreaErrConst M_dir * (certAlphaDiscDerivMax + 1) * (n : ℝ) ^ (-(1 - p.eta1 / 4))) * (n : ℝ) ^ (-(p.eta1 / 4)) =
            2 * certAreaErrConst M_dir * (certAlphaDiscDerivMax + 1) * ((n : ℝ) ^ (-(1 - p.eta1 / 4)) * (n : ℝ) ^ (-(p.eta1 / 4))) by ring,
            ← Real.rpow_add hnPos, show -(1 - p.eta1 / 4) + -(p.eta1 / 4) = -1 by ring, Real.rpow_neg_one]
        ring
      rw [hEq]; exact mul_le_mul_of_nonneg_right hB (Real.rpow_pos_of_pos hnPos _).le
    have hP2 : (6 / c_beta) * c_Q * (egloEClock p n j.1) ^ ((6 : ℝ) / 5) * (certAlphaDiscDerivMax + 1) ≤
        (1 / 4 : ℝ) * egloEClock p n j.1 := by
      have hPow : (egloEClock p n j.1) ^ ((6 : ℝ) / 5) = egloEClock p n j.1 * (egloEClock p n j.1) ^ ((1 : ℝ) / 5) := by
        rw [show (6 : ℝ) / 5 = 1 + 1 / 5 by norm_num, Real.rpow_add (egloEClock_pos p n j.1), Real.rpow_one]
      have hE5 : (egloEClock p n j.1) ^ ((1 : ℝ) / 5) ≤ (n : ℝ) ^ (-(p.eta1 / 40)) := by
        have hP := Real.rpow_le_rpow (egloEClock_pos p n j.1).le hEClockB.2.1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rwa [← Real.rpow_mul hnPos.le, show -(p.eta1 / 8) * (1 / 5 : ℝ) = -(p.eta1 / 40) by ring] at hP
      have hB := hNq n (by omega)
      have hNN : 0 ≤ (egloL n) ^ 50 * (n : ℝ) ^ (-(p.eta1 / 40)) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hNN, norm_one, mul_one] at hB
      rw [hPow]
      have hCLe : (6 / c_beta) * C_q_base * (certAlphaDiscDerivMax + 1) ≤ C_eQ := by dsimp [C_eQ]; linarith
      have hCeQPos : 0 < C_eQ := by dsimp [C_eQ]; unfold certAlphaDiscDerivMax; positivity
      have hM1 : (6 / c_beta) * c_Q * (certAlphaDiscDerivMax + 1) * (egloEClock p n j.1) ^ ((1 : ℝ) / 5) ≤ 1 / 4 := by
        rw [hcQEq]
        calc _ = ((6 / c_beta) * C_q_base * (certAlphaDiscDerivMax + 1)) * ((egloL n) ^ 50 * (egloEClock p n j.1) ^ ((1 : ℝ) / 5)) := by ring
          _ ≤ C_eQ * ((egloL n) ^ 50 * (n : ℝ) ^ (-(p.eta1 / 40))) :=
              mul_le_mul hCLe (mul_le_mul_of_nonneg_left hE5 (pow_nonneg (egloL_pos (n := n) (by omega)).le 50))
                (mul_nonneg (pow_nonneg (egloL_pos (n := n) (by omega)).le 50) (Real.rpow_nonneg (egloEClock_pos p n j.1).le _)) hCeQPos.le
          _ ≤ C_eQ * (1 / (4 * C_eQ)) := mul_le_mul_of_nonneg_left hB hCeQPos.le
          _ = 1 / 4 := by field_simp [hCeQPos.ne']
      have hM2 := mul_le_mul_of_nonneg_right hM1 (egloEClock_pos p n j.1).le
      linarith
    have hE1 : egloEClock p n j.1 ≤ 1 := le_trans hEClockB.2.1 (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by have := p.eta1_pos; linarith))
    have hNP1 : (n : ℝ) ^ (-(p.eta1 / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by have := p.eta1_pos; linarith)
    have hA1 : (1 : ℝ) ≤ certAlphaDiscDerivMax + 1 := by unfold certAlphaDiscDerivMax; linarith
    have hErr0 : 0 ≤ errPick := by dsimp [errPick]; have := (egloEClock_pos p n j.1).le; positivity
    refine ⟨by dsimp [errPick]; linarith [hFVGePow, hFVGeE], by dsimp [errPick] at *; nlinarith⟩
  -- Beta-tot lower bound for EVERY cell `c₂`:
  have hBetaLo : ∀ c₂ : PaperRefinedCell p.R0,
      c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n j.1 d.1 (c₂.band1Band d) := fun c₂ => by
    dsimp only [c_beta]
    have h1 : (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) := by
      rw [Finset.prod_const, Finset.card_univ]
    rw [h1]
    exact Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; positivity) fun d _ =>
      (band1BetaTotStep_bounds_all hn hM hDiv80k hMSize hSn hjLt.le d (c₂.band1Band d)).1
  -- Active-cell `pick(c₂)` bounds via `pickC_mul_qHat_sub_u_div_sq_le`!
  let pickC : PaperRefinedCell p.R0 → ℝ := fun c₂ =>
    if c₂ ∈ spec.A_cur j.1 then spec.pCell j.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) else 0
  have hPickProps : ∀ c₂ ∈ paperRefinedCellFinset p.R0 M_dir,
      0 ≤ pickC c₂ ∧
      (c₂ ∈ spec.A_cur j.1 →
        ((paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 →
          |pickC c₂ * concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j.1 c₂ -
            unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n j.1) c₂ / ((n : ℝ) ^ 2)| ≤
            (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n j.1) c₂ / ((n : ℝ) ^ 2)) * errPick) ∧
        pickC c₂ * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j.1 c₂) ≤
          2 * (p.uMax / ((n : ℝ) * c_beta))) ∧
      (c₂ ∉ spec.A_cur j.1 → (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 → pickC c₂ = 0 ∧
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n j.1) c₂ = 0) := fun c₂ hc₂Fin => by
    by_cases hNE : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0
    · have hP := pickC_mul_qHat_sub_u_div_sq_le p hn3 M_dir RB2 hcQ0 hcBetaPos hεA0 hεAHalf hScaleSum j hjLt pref hNotQ hTolHalf
        c₂ (hAreaAcc c₂ hc₂Fin) (hBetaLo c₂) hNE
      refine ⟨?_, fun hAct => ⟨fun _ => (hP.1 hAct).1, ?_⟩, fun hNAct _ => hP.2 hNAct hc₂Fin⟩
      · dsimp only [pickC]; split_ifs with hAct
        · exact div_nonneg (spec.hp0 j.1 c₂ hAct) (Nat.cast_nonneg _)
        · exact le_rfl
      · have hULe : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j.1) c₂ ≤ p.uMax :=
          unifiedStageCellVel_le_uMax (certStageOfStep n j.1) c₂
        have h1 := (hP.1 hAct).2
        have h2 : (1 + errPick) * (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j.1) c₂ / ((n : ℝ) * c_beta)) ≤
            2 * (p.uMax / ((n : ℝ) * c_beta)) :=
          mul_le_mul (by linarith [hErrTight.2]) (div_le_div_of_nonneg_right hULe (by positivity))
            (div_nonneg (unifiedStageCellVel_nonneg _ _) (by positivity)) (by norm_num)
        exact le_trans h1 h2
    · push Not at hNE
      have hZeroCard : (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.card_le_card Finset.inter_subset_right).trans hNE.le)
      have hPick0 : pickC c₂ = 0 := by dsimp [pickC]; split_ifs <;> simp [hZeroCard]
      refine ⟨hPick0.ge, fun _ => ⟨fun hN => absurd hNE hN, ?_⟩, fun _ hN => absurd hNE hN⟩
      rw [hPick0, zero_mul]; have := lt_of_lt_of_le zero_lt_one p.huMax_ge1; positivity
  have hB3Eq : band3DelProb spec j.1 st v =
      ∑ c₂ ∈ spec.A_cur j.1,
        pickC c₂ * ((band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂)).card : ℝ) := by
    unfold band3DelProb realHitProb
    refine Finset.sum_congr rfl fun c₂ hc₂ => ?_
    dsimp only [pickC]; rw [if_pos hc₂]
    change (if (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card = 0 then 0 else
      spec.pCell j.1 c₂ * (((band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂)).card : ℝ) /
        ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ))) = _
    split_ifs with h0
    · rw [h0]; simp
    · ring
  -- Rewrite each term using `band3KillerSet_card_eq_self_add_sum_stkY`!
  have hActiveFin : spec.A_cur j.1 ⊆ paperRefinedCellFinset p.R0 M_dir := fun c₂ hc₂ =>
    (paperRefinedCell_active_properties hjLt hc₂).1
  have hPerAct : ∀ (c₂ : PaperRefinedCell p.R0) (hc₂ : c₂ ∈ spec.A_cur j.1),
      ((band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂)).card : ℝ) =
        (if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂) then (1 : ℝ) else 0) +
        ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
          ∑ σ₂ : Band1StateSig p.R0,
            stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk
              (stkResDepth1PlacedIdx (M_stk := p.Mstk) (by have := p.Mstk_ge_20; omega) v c₁ (Sum.inl ⟨c₂, hActiveFin hc₂⟩, none) σ₂) st := fun c₂ hc₂ => by
    have hK := band3KillerSet_card_eq_self_add_sum_stkY hn p.R0 M_dir RB2 hR0RB2 hm (by have := p.Mstk_ge_20; omega)
      p.C0 p.uMax p.eta1 st hInv1 hInvSt hCover hvOpen ⟨c₂, hActiveFin hc₂⟩
    rw [hK]; congr 1
    refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun σ₂ _ => ?_
    rw [stkRawCount_depth1_eq_band3CollinearPairs, stkResRawCount_depth1Placed_eq_band3CollinearPairs hn p.R0 M_dir RB2 hR0RB2 hm (by have := p.Mstk_ge_20; omega)]
    rfl
  -- Self-hit bound: `v` belongs to at most ONE cell `c₂` (`paperRefinedCellPts_disjoint`), contributing `≤ pickC c_v ≤ (1 / 2) * stkResFV * (ln n / n)`!
  have hSelfSum : (∑ c₂ ∈ spec.A_cur j.1,
        pickC c₂ * (if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂) then (1 : ℝ) else 0)) ≤
      (1 / 2 : ℝ) * stkResFV q n 1 j.1 * (Real.log (n : ℝ) / (n : ℝ)) := by
    let c_v := paperRefinedCellOfPt hn p.R0 M_dir v
    have hLeSingle : (∑ c₂ ∈ spec.A_cur j.1,
          pickC c₂ * (if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂) then (1 : ℝ) else 0)) ≤
        if c_v ∈ spec.A_cur j.1 then pickC c_v else 0 := by
      by_cases hIn : c_v ∈ spec.A_cur j.1
      · rw [if_pos hIn]
        calc _ ≤ ∑ c₂ ∈ spec.A_cur j.1, if c₂ = c_v then pickC c₂ else 0 :=
              Finset.sum_le_sum fun c₂ hc₂ => by
                split_ifs with h1 h2 h2
                · linarith
                · exfalso; have hMem := (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).2
                  exact h2 ((Finset.mem_filter.mp hMem).2.symm)
                · linarith [(hPickProps c₂ (hActiveFin hc₂)).1]
                · linarith
          _ = pickC c_v := by rw [Finset.sum_ite_eq', if_pos hIn]
      · rw [if_neg hIn]
        refine le_of_eq (Finset.sum_eq_zero fun c₂ hc₂ => ?_)
        rw [if_neg, mul_zero]; intro h1
        have hEq : c₂ = c_v := ((Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).2).2).symm
        exact hIn (hEq ▸ hc₂)
    refine le_trans hLeSingle ?_
    split_ifs with hIn
    · have hProp := paperRefinedCell_active_properties hjLt hIn
      have hPQ := (hPickProps c_v hProp.1).2.1 hIn |>.2
      have hQLo := hQSlLo j.1 hjLt.le c_v hProp.2.2.1 hProp.2.2.2
      have hPickLe : pickC c_v ≤ (2 * p.uMax / c_beta) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) := by
        have hQPos : 0 < (n : ℝ) * concreteQSlCell hn M_dir RB2 j.1 c_v := mul_pos hnPos (Real.exp_pos _)
        have hDiv := (le_div_iff₀ hQPos).mpr hPQ
        have hDenGe : (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) * concreteQSlCell hn M_dir RB2 j.1 c_v := by
          have h1 := mul_le_mul_of_nonneg_left hQLo hnPos.le
          rw [show (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) = (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) by
            rw [show (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) =
                (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) by rw [Real.rpow_one],
              ← Real.rpow_add hnPos]; congr 1; ring] at h1
          exact h1
        calc pickC c_v ≤ 2 * (p.uMax / ((n : ℝ) * c_beta)) / ((n : ℝ) * concreteQSlCell hn M_dir RB2 j.1 c_v) := hDiv
          _ ≤ 2 * (p.uMax / ((n : ℝ) * c_beta)) / (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) :=
              div_le_div_of_nonneg_left (by have := (lt_of_lt_of_le zero_lt_one p.huMax_ge1); positivity) (Real.rpow_pos_of_pos hnPos _) hDenGe
          _ = (2 * p.uMax / c_beta) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) := by
              rw [Real.rpow_neg hnPos.le, Real.rpow_add hnPos, Real.rpow_one]; field_simp [hnPos.ne', hcBetaPos.ne'] <;> ring
      have hB := hMs (n : ℝ) (le_trans (Nat.le_ceil M_s) (by exact_mod_cast (by omega : Nat.ceil M_s ≤ n)))
      simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (4 * p.uMax / c_beta + 1) * (n : ℝ) ^ (-(96 / 100 * certEps0 - p.eta1 / 4)) by have := (lt_of_lt_of_le zero_lt_one p.huMax_ge1); positivity), norm_one, mul_one] at hB
      calc pickC c_v ≤ ((4 * p.uMax / c_beta + 1) * (n : ℝ) ^ (-(96 / 100 * certEps0 - p.eta1 / 4))) *
              ((n : ℝ) ^ (-(p.eta1 / 4)) * (1 / (n : ℝ))) := by
            have hExp : (n : ℝ) ^ (-(96 / 100 * certEps0 - p.eta1 / 4)) * ((n : ℝ) ^ (-(p.eta1 / 4)) * (1 / (n : ℝ))) =
                (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) := by
              rw [one_div, ← Real.rpow_neg_one, ← mul_assoc, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
            rw [mul_assoc, hExp]
            exact le_trans hPickLe (mul_le_mul_of_nonneg_right (by have hPos : 0 < p.uMax / c_beta := div_pos (lt_of_lt_of_le zero_lt_one p.huMax_ge1) hcBetaPos; rw [mul_div_assoc, mul_div_assoc]; linarith) (Real.rpow_pos_of_pos hnPos _).le)
        _ ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ (-(p.eta1 / 4)) * (1 / (n : ℝ))) := mul_le_mul_of_nonneg_right hB (by positivity)
        _ ≤ (1 / 2 : ℝ) * stkResFV q n 1 j.1 * (Real.log (n : ℝ) / (n : ℝ)) := by
            have h1 : (n : ℝ) ^ (-(p.eta1 / 4)) * (1 / (n : ℝ)) ≤ stkResFV q n 1 j.1 * (Real.log (n : ℝ) / (n : ℝ)) :=
              mul_le_mul hFVGePow (div_le_div_of_nonneg_right hLogGe1 hnPos.le) (by positivity) (le_trans (Real.rpow_pos_of_pos hnPos _).le hFVGePow)
            linarith
    · have := stkCV_pos q (n := n) (by omega) 1; have := egloEClock_pos p n j.1; unfold stkResFV; positivity
  -- Tracking error of `∑ c₂ ∈ (spec.A_cur j.1).attach, pickC c₂.1 * ∑ c₁, ∑ σ₂, (rawCount - vRef)`:
  let r1Of : (c₂ : {c // c ∈ spec.A_cur j.1}) →
      {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir} →
      Band1StateSig p.R0 → StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk := fun c₂ c₁ σ₂ =>
    stkResDepth1PlacedIdx (M_stk := p.Mstk) (by have := p.Mstk_ge_20; omega) v c₁
      (Sum.inl ⟨c₂.1, hActiveFin c₂.2⟩, none) σ₂
  have hTrackSum : |∑ c₂ ∈ (spec.A_cur j.1).attach, pickC c₂.1 *
        ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
          ∑ σ₂ : Band1StateSig p.R0,
            (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) st -
             stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) j.1)| ≤
      ((K_ref : ℝ) ^ 2 * (2 : ℝ) ^ D * (2 * p.uMax / c_beta) * 320001 * 25) *
        stkResFV q n 1 j.1 * (Real.log (n : ℝ) / (n : ℝ)) := by
    have hPerActErr : ∀ c₂ ∈ (spec.A_cur j.1).attach,
        |pickC c₂.1 * ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
          ∑ σ₂ : Band1StateSig p.R0,
            (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) st -
             stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) j.1)| ≤
        ((K_ref : ℝ) * (2 : ℝ) ^ D * (2 * p.uMax / c_beta) * 320001 * 25) *
          stkResFV q n 1 j.1 * (Real.log (n : ℝ) / (n : ℝ)) := fun c₂ _ => by
      have hc₂ := c₂.2
      have hProp := paperRefinedCell_active_properties hjLt hc₂
      have hP2 := hPickProps c₂.1 hProp.1
      rw [abs_mul, abs_of_nonneg hP2.1]
      have hEach : ∀ (c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}) (σ₂ : Band1StateSig p.R0),
          let r1 := r1Of c₂ c₁ σ₂
          |stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r1 st - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r1 j.1| ≤
            320001 * 25 * ((n : ℝ) * Real.log (n : ℝ)) * concreteQSlCell hn M_dir RB2 j.1 c₂.1 * stkResFV q n 1 j.1 := fun c₁ σ₂ => by
        intro r1
        have hNotRet : ¬ stkResRetired r1 j.1 st := by
          rintro (hR | ⟨i, hiOp, hNL | hLt⟩)
          · exact Finset.disjoint_left.mp hInvSt.2.1 hvOpen hR
          · have hi2 : i.1 = 2 := by
              have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2
              have h0 := (Finset.mem_filter.mp hiOp).2
              have hLt' := i.2; dsimp [r1, r1Of, stkResDepth1PlacedIdx] at hLt'
              by_contra hNe2; have hi1 : i.1 = 1 := by omega
              rw [show i = ⟨1, by omega⟩ from Fin.ext hi1] at hF
              simp [r1, r1Of, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced] at hF
            have hE : band3RegionResCell (r1.template.region i) = c₂.1 := by dsimp [r1, r1Of, stkResDepth1PlacedIdx]; rw [if_pos hi2]; rfl
            rw [hE] at hNL; exact hNL hProp.2.2.1
          · have hi2 : i.1 = 2 := by
              have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2
              have h0 := (Finset.mem_filter.mp hiOp).2
              have hLt' := i.2; dsimp [r1, r1Of, stkResDepth1PlacedIdx] at hLt'
              by_contra hNe2; have hi1 : i.1 = 1 := by omega
              rw [show i = ⟨1, by omega⟩ from Fin.ext hi1] at hF
              simp [r1, r1Of, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced] at hF
            have hE : band3RegionResCell (r1.template.region i) = c₂.1 := by dsimp [r1, r1Of, stkResDepth1PlacedIdx]; rw [if_pos hi2]; rfl
            rw [hE] at hLt; exact not_lt_of_ge hProp.2.2.2 hLt
        have hTr := hTrack r1 ⟨isMacroTailStkIdx_of_len_zero rfl, fun _ => rfl⟩ hNotRet
        rw [stkResDev_of_len_zero hn M_dir RB2 hm D₀ p.Mstk r1 rfl] at hTr
        have hBar := hD1 n hnD1 hn RB2 m_micro D₀ j.1 hm hjLt.le r1 rfl
        have hVScLe : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r1 j.1 ≤
            25 * ((n : ℝ) * Real.log (n : ℝ)) * concreteQSlCell hn M_dir RB2 j.1 c₂.1 := by
          unfold stkResVScale
          rw [stkResGeoEnv_of_len_zero hn p.R0 M_dir RB2 hm D₀ p.Mstk r1 rfl]
          have hCard := card_stkGeoRealizationsRes_le_stk hn3 hRB2 hR0RB2 hm r1
          have hFlLe : stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r1 ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
            unfold stkResGeoFloor; simp [r1, r1Of, stkResDepth1PlacedIdx, StkResIdx.pathLen]
          have hPlS : r1.template.nonRootPlacedSlots = ({⟨1, by omega⟩} : Finset (Fin (2 * (r1.len.1 + 1) + 1))) := by
            ext i; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            have hi : i.1 < 3 := by have := i.2; dsimp [r1, r1Of, stkResDepth1PlacedIdx] at *; omega
            constructor
            · intro ⟨hT, _⟩; have hOdd : i.1 % 2 = 1 := by by_contra h; unfold Band3PathTemplateRes.isPlaced at hT; simp [h] at hT
              exact Fin.ext (show i.1 = 1 by omega)
            · intro h1; rw [h1]; exact ⟨by simp [r1, r1Of, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced], Nat.one_ne_zero⟩
          have hOpS : r1.template.nonRootOpenSlots = ({⟨2, by omega⟩} : Finset (Fin (2 * (r1.len.1 + 1) + 1))) := by
            ext i; simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            have hi : i.1 < 3 := by have := i.2; dsimp [r1, r1Of, stkResDepth1PlacedIdx] at *; omega
            constructor
            · intro ⟨hF, h0⟩; have hNe1 : i.1 ≠ 1 := fun h1 => by rw [show i = ⟨1, by omega⟩ from Fin.ext h1] at hF; simp [r1, r1Of, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced] at hF
              exact Fin.ext (show i.1 = 2 by omega)
            · intro h2; rw [h2]; exact ⟨by simp [r1, r1Of, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced], Nat.succ_ne_zero 1⟩
          rw [hPlS, Finset.prod_singleton, hOpS, Finset.prod_singleton]
          have hPath1 : r1.pathLen = 1 := rfl
          rw [hPath1, pow_one] at hCard
          have hReg2 : band3RegionResCell (r1.template.region ⟨2, by omega⟩) = c₂.1 := rfl
          rw [hReg2]
          have hQ0 : 0 ≤ ((1 : ℝ) / (n : ℝ)) * concreteQSlCell hn M_dir RB2 j.1 c₂.1 := mul_nonneg (by positivity) (Real.exp_pos _).le
          have hSum25 : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r1).card : ℝ) +
              stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r1 ≤ 25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
            linarith only [hCard, hFlLe]
          have hM := mul_le_mul_of_nonneg_right hSum25 hQ0
          have hEq : 25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (((1 : ℝ) / (n : ℝ)) * concreteQSlCell hn M_dir RB2 j.1 c₂.1) =
              25 * ((n : ℝ) * Real.log (n : ℝ)) * concreteQSlCell hn M_dir RB2 j.1 c₂.1 := by field_simp [hnPos.ne'] <;> ring
          linarith only [hM, hEq]
        have hFV0 : 0 ≤ stkResFV q n 1 j.1 := mul_nonneg (stkCV_pos q (n := n) (by omega) 1).le (egloEClock_pos p n j.1).le
        exact le_trans (le_trans hTr hBar) (by nlinarith)
      have hSumInner : |∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
            ∑ σ₂ : Band1StateSig p.R0,
              (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) st -
               stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) j.1)| ≤
          ((K_ref : ℝ) * (2 : ℝ) ^ D * 320001 * 25 * ((n : ℝ) * Real.log (n : ℝ)) * concreteQSlCell hn M_dir RB2 j.1 c₂.1 * stkResFV q n 1 j.1) := by
        calc _ ≤ ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
              ∑ σ₂ : Band1StateSig p.R0,
                (320001 * 25 * ((n : ℝ) * Real.log (n : ℝ)) * concreteQSlCell hn M_dir RB2 j.1 c₂.1 * stkResFV q n 1 j.1) :=
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c₁ _ =>
                le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun σ₂ _ => hEach c₁ σ₂))
          _ = (K_ref : ℝ) * (2 : ℝ) ^ D * (320001 * 25 * ((n : ℝ) * Real.log (n : ℝ)) * concreteQSlCell hn M_dir RB2 j.1 c₂.1 * stkResFV q n 1 j.1) := by
              have hCS : (Fintype.card (Band1StateSig p.R0) : ℝ) = (2 : ℝ) ^ D := by unfold Band1StateSig; simp [Fintype.card_fun, D]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hCS, K_ref]; ring
          _ = _ := by ring
      have hPQ := (hP2.2.1 hc₂).2
      have hFV0 : 0 ≤ stkResFV q n 1 j.1 := mul_nonneg (stkCV_pos q (n := n) (by omega) 1).le (egloEClock_pos p n j.1).le
      calc pickC c₂.1 * _ ≤ pickC c₂.1 * ((K_ref : ℝ) * (2 : ℝ) ^ D * 320001 * 25 * ((n : ℝ) * Real.log (n : ℝ)) * concreteQSlCell hn M_dir RB2 j.1 c₂.1 * stkResFV q n 1 j.1) :=
            mul_le_mul_of_nonneg_left hSumInner hP2.1
        _ = (pickC c₂.1 * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j.1 c₂.1)) * ((K_ref : ℝ) * (2 : ℝ) ^ D * 320001 * 25 * Real.log (n : ℝ) * stkResFV q n 1 j.1) := by ring
        _ ≤ (2 * (p.uMax / ((n : ℝ) * c_beta))) * ((K_ref : ℝ) * (2 : ℝ) ^ D * 320001 * 25 * Real.log (n : ℝ) * stkResFV q n 1 j.1) :=
            mul_le_mul_of_nonneg_right hPQ (by positivity)
        _ = _ := by field_simp [hnPos.ne', hcBetaPos.ne'] <;> ring
    calc _ ≤ ∑ _c₂ ∈ (spec.A_cur j.1).attach, ((K_ref : ℝ) * (2 : ℝ) ^ D * (2 * p.uMax / c_beta) * 320001 * 25) *
              stkResFV q n 1 j.1 * (Real.log (n : ℝ) / (n : ℝ)) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hPerActErr)
      _ = (((spec.A_cur j.1).attach).card : ℝ) * (((K_ref : ℝ) * (2 : ℝ) ^ D * (2 * p.uMax / c_beta) * 320001 * 25) *
            stkResFV q n 1 j.1 * (Real.log (n : ℝ) / (n : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K_ref : ℝ) * (((K_ref : ℝ) * (2 : ℝ) ^ D * (2 * p.uMax / c_beta) * 320001 * 25) *
            stkResFV q n 1 j.1 * (Real.log (n : ℝ) / (n : ℝ))) := by
          rw [Finset.card_attach]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hActiveFin) (by have := (lt_of_lt_of_le zero_lt_one p.huMax_ge1); have := stkCV_pos q (n := n) (by omega) 1; have := egloEClock_pos p n j.1; unfold stkResFV; positivity)
      _ = _ := by ring
  -- Reference sum comparison: `|∑ c₂ ∈ A_cur.attach, pickC c₂.1 * ∑ c₁, ∑ σ₂, vRef - alphaDiscDeriv * (ln n / n)| ≤ errPick * α_rate ≤ (1/2) * stkResFV * (ln n / n)`!
  set α_rate : ℝ := concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j.1 v * (Real.log (n : ℝ) / (n : ℝ))
  have hRefEq : ∀ c₂ : {c // c ∈ spec.A_cur j.1},
      (∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
        ∑ σ₂ : Band1StateSig p.R0,
          stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) j.1) =
      concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n)
          hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j.1 c₂.1 *
        ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          (concreteRhoCell n j.1 c₁ / (n : ℝ)) *
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ) := fun c₂ => by
    have hSumSig : (∑ σ₂ : Band1StateSig p.R0, band1SigProbStep M_dir n j.1 c₂.1 σ₂) =
        ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n j.1 d.1 (c₂.1.band1Band d) := by
      unfold band1SigProbStep band1SigProbStepGen; change ∑ σ₂ : PaperBand1DirIdx p.R0 → Bool, _ = _
      rw [(Fintype.prod_sum (fun (d : PaperBand1DirIdx p.R0) (b : Bool) =>
        if b = true then band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j.1 d.1 (c₂.1.band1Band d)
        else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j.1 d.1 (c₂.1.band1Band d))).symm]
      refine Finset.prod_congr rfl fun d _ => ?_
      rw [Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true]
      unfold band1BetaTotStep band1BetaTotStepGen band1Beta1StepGen band1Beta0StepGen betaTotOf beta1Of beta0Of; ring
    have hEachC1 : ∀ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
        (∑ σ₂ : Band1StateSig p.R0, stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) j.1) =
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n)
          hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j.1 c₂.1 *
          ((concreteRhoCell n j.1 c₁.1 / (n : ℝ)) *
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁.1) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ)) := fun c₁ => by
      have hV : ∀ σ₂ : Band1StateSig p.R0,
          stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) j.1 =
          band1SigProbStep M_dir n j.1 c₂.1 σ₂ *
            (concreteQSlCell hn M_dir RB2 j.1 c₂.1 * (concreteRhoCell n j.1 c₁.1 / (n : ℝ)) *
              (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁.1) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ)) := fun σ₂ => by
        have hEq := stkResVRef_depth1Placed_eq hn M_dir RB2 hR0RB2 hm (D₀ := D₀) (M_stk := p.Mstk)
          (by have := p.Mstk_ge_20; omega) v c₁ (Sum.inl ⟨c₂.1, hActiveFin c₂.2⟩, none) σ₂ j.1
        change stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) j.1 =
          (concreteRhoCell n j.1 c₁.1 / (n : ℝ)) *
          (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁.1) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ) *
          (band1SigProbStep M_dir n j.1 c₂.1 σ₂ * concreteQSlCell hn M_dir RB2 j.1 c₂.1) at hEq
        rw [hEq]; ring
      simp_rw [hV]; rw [← Finset.sum_mul, hSumSig]; unfold concreteQHatGen concreteQSlCell band1BetaTotStep; dsimp only; ring
    simp_rw [hEachC1, ← Finset.mul_sum]; congr 1
    exact Finset.sum_coe_sort (paperRefinedCellFinset p.R0 M_dir) (fun c₁ =>
      (concreteRhoCell n j.1 c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ))
  have hAlphaEq : α_rate = ∑ c₂ ∈ (spec.A_cur j.1).attach,
      (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j.1) c₂.1 / ((n : ℝ) ^ 2)) *
        ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          (concreteRhoCell n j.1 c₁ / (n : ℝ)) *
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ) := by
    rw [Finset.sum_attach (spec.A_cur j.1) (fun c₂ =>
      (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j.1) c₂ / ((n : ℝ) ^ 2)) *
        ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          (concreteRhoCell n j.1 c₁ / (n : ℝ)) *
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ))]
    have hCol := concreteAlphaDiscDerivGen_mul_log_div_eq (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) (by omega : 2 ≤ n) p.R0 M_dir RB2 j.1 v
    change α_rate = (1 / ((n : ℝ) ^ 3)) * ∑ c₂ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, _ at hCol
    rw [hCol, Finset.mul_sum]
    have hEach : ∀ c₂ ∈ paperRefinedCellFinset p.R0 M_dir,
        (1 / ((n : ℝ) ^ 3)) * (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j.1) c₂ *
          concreteRhoCell n j.1 c₁ * (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₂) (paperRefinedCellPts hn p.R0 M_dir c₁) : ℝ)) =
        (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j.1) c₂ / ((n : ℝ) ^ 2)) *
          ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (concreteRhoCell n j.1 c₁ / (n : ℝ)) *
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) := fun c₂ _ => by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [show (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₂) (paperRefinedCellPts hn p.R0 M_dir c₁) : ℝ) =
          (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) by
        exact_mod_cast band3CollinearPairs_symm RB2 v _ _]; ring
    unfold concreteRhoCell at hEach
    rw [Finset.sum_congr rfl hEach]
    symm; refine Finset.sum_subset hActiveFin fun c₂ hc₂Fin hc₂NotAct => ?_
    by_cases hNE : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0
    · rw [((hPickProps c₂ hc₂Fin).2.2 hc₂NotAct hNE).2]; simp
    · push Not at hNE
      have hEmp : paperRefinedCellPts hn p.R0 M_dir c₂ = ∅ := Finset.card_eq_zero.mp hNE
      rw [hEmp]; simp [band3CollinearPairs]
  have hRefErr : |(∑ c₂ ∈ (spec.A_cur j.1).attach, pickC c₂.1 *
        ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
          ∑ σ₂ : Band1StateSig p.R0,
            stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) j.1) - α_rate| ≤
      (1 / 2 : ℝ) * stkResFV q n 1 j.1 * (Real.log (n : ℝ) / (n : ℝ)) := by
    rw [hAlphaEq, ← Finset.sum_sub_distrib]
    have hPerC2 : ∀ c₂ ∈ (spec.A_cur j.1).attach,
        |pickC c₂.1 * (∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
            ∑ σ₂ : Band1StateSig p.R0, stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) j.1) -
          (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j.1) c₂.1 / ((n : ℝ) ^ 2)) *
            ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (concreteRhoCell n j.1 c₁ / (n : ℝ)) *
              (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ)| ≤
        errPick * ((unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j.1) c₂.1 / ((n : ℝ) ^ 2)) *
          ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (concreteRhoCell n j.1 c₁ / (n : ℝ)) *
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ)) := fun c₂ _ => by
      by_cases hNE : (paperRefinedCellPts hn p.R0 M_dir c₂.1).card ≠ 0
      · rw [hRefEq c₂, ← mul_assoc, ← sub_mul, abs_mul]
        have hSumNN : 0 ≤ ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (concreteRhoCell n j.1 c₁ / (n : ℝ)) *
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ) :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (Nat.cast_nonneg _)
        rw [abs_of_nonneg hSumNN]
        have h1 := ((hPickProps c₂.1 (hActiveFin c₂.2)).2.1 c₂.2).1 hNE
        have hM := mul_le_mul_of_nonneg_right h1 hSumNN; linarith
      · push Not at hNE
        have hEmp : paperRefinedCellPts hn p.R0 M_dir c₂.1 = ∅ := Finset.card_eq_zero.mp hNE
        rw [hRefEq c₂, hEmp]; simp [band3CollinearPairs]
    have hLeErrAlpha : |∑ c₂ ∈ (spec.A_cur j.1).attach,
          (pickC c₂.1 * (∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
              ∑ σ₂ : Band1StateSig p.R0, stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) j.1) -
            (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j.1) c₂.1 / ((n : ℝ) ^ 2)) *
              ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (concreteRhoCell n j.1 c₁ / (n : ℝ)) *
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ))| ≤ errPick * α_rate := by
      calc |∑ c₂ ∈ (spec.A_cur j.1).attach,
              (pickC c₂.1 * (∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
                  ∑ σ₂ : Band1StateSig p.R0, stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) j.1) -
                (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j.1) c₂.1 / ((n : ℝ) ^ 2)) *
                  ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (concreteRhoCell n j.1 c₁ / (n : ℝ)) *
                    (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ))|
          ≤ ∑ c₂ ∈ (spec.A_cur j.1).attach,
              errPick * ((unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j.1) c₂.1 / ((n : ℝ) ^ 2)) *
                ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (concreteRhoCell n j.1 c₁ / (n : ℝ)) *
                  (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ)) :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hPerC2)
        _ = errPick * α_rate := by rw [← Finset.mul_sum, ← hAlphaEq]
    have hAlphaLe : α_rate ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (concreteAlphaDiscDerivGen_le_const hn3 p.R0 M_dir RB2 hjLt.le v) (by positivity)
    have hErr0 : 0 ≤ errPick := by dsimp [errPick]; have := (egloEClock_pos p n j.1).le; positivity
    calc _ ≤ errPick * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) := le_trans hLeErrAlpha (mul_le_mul_of_nonneg_left hAlphaLe hErr0)
      _ = (errPick * certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
      _ ≤ (errPick * (certAlphaDiscDerivMax + 1)) * (Real.log (n : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hErr0]) (by positivity)
      _ ≤ ((1 / 2 : ℝ) * stkResFV q n 1 j.1) * (Real.log (n : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hErrTight.1 (by positivity)
      _ = _ := by ring
  -- Final triangle inequality!
  have hDecomp : band3DelProb spec j.1 st v - α_rate =
      (∑ c₂ ∈ spec.A_cur j.1, pickC c₂ * (if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂) then (1 : ℝ) else 0)) +
      (∑ c₂ ∈ (spec.A_cur j.1).attach, pickC c₂.1 *
        ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
          ∑ σ₂ : Band1StateSig p.R0,
            (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) st -
             stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) j.1)) +
      ((∑ c₂ ∈ (spec.A_cur j.1).attach, pickC c₂.1 *
        ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
          ∑ σ₂ : Band1StateSig p.R0,
            stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) j.1) - α_rate) := by
    rw [hB3Eq]
    have hS : (∑ c₂ ∈ spec.A_cur j.1, pickC c₂ * ((band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂)).card : ℝ)) =
        (∑ c₂ ∈ spec.A_cur j.1, pickC c₂ * (if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂) then (1 : ℝ) else 0)) +
        (∑ c₂ ∈ (spec.A_cur j.1).attach, pickC c₂.1 * ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) st) := by
      rw [← Finset.sum_attach (spec.A_cur j.1) (fun c₂ => pickC c₂ * ((band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂)).card : ℝ)),
          ← Finset.sum_attach (spec.A_cur j.1) (fun c₂ => pickC c₂ * (if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂) then (1 : ℝ) else 0)),
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c₂ _ => by rw [hPerAct c₂.1 c₂.2, mul_add]
    rw [hS]
    have hSub : (∑ c₂ ∈ (spec.A_cur j.1).attach, pickC c₂.1 * ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
          (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) st -
           stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) j.1)) =
        (∑ c₂ ∈ (spec.A_cur j.1).attach, pickC c₂.1 * ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) st) -
        (∑ c₂ ∈ (spec.A_cur j.1).attach, pickC c₂.1 * ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
          stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of c₂ c₁ σ₂) j.1) := by
      simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    rw [hSub]; ring
  have hSelfNN : 0 ≤ ∑ c₂ ∈ spec.A_cur j.1, pickC c₂ * (if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂) then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun c₂ hc₂ => mul_nonneg (hPickProps c₂ (hActiveFin hc₂)).1 (by split_ifs <;> norm_num)
  have hSelfAbs : |∑ c₂ ∈ spec.A_cur j.1, pickC c₂ * (if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂) then (1 : ℝ) else 0)| ≤
      (1 / 2 : ℝ) * stkResFV q n 1 j.1 * (Real.log (n : ℝ) / (n : ℝ)) := by
    rw [abs_of_nonneg hSelfNN]; exact hSelfSum
  have hTri := le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add hSelfAbs hTrackSum)) hRefErr)
  rw [hDecomp]
  have hFVPos : 0 ≤ stkResFV q n 1 j.1 * (Real.log (n : ℝ) / (n : ℝ)) := by
    unfold stkResFV; have := stkCV_pos q (n := n) (by omega) 1; have := egloEClock_pos p n j.1; positivity
  dsimp only [C_B3]; linarith


/-! ### 5. One-Step Markov Drift, Lemma 6.5 Self-Correction, Lemma 6.6 Outer-Leaf `P₁₈` + `E_con` + `E_glo` Reduction & Master `condExp_stkResPostZProc_le_zero` -/

/-! #### 5a. Closure of `IsGoodStkIdx`, Terminal-Slot Symmetry `stkResSwapLastTwo`, Prefix-Tail Scaling & `BadJoin` -/

lemma stkResUnplace_isGood {n R0 M_dir m_micro D₀ M_stk : ℕ}
    {r : StkResIdx n R0 M_dir m_micro D₀ M_stk} (hG : IsGoodStkIdx r)
    (j_mid : Fin (r.len.1 + 1)) (σ : Band1StateSig R0) :
    IsGoodStkIdx (stkResUnplace r j_mid σ) := by
  refine ⟨stkResUnplace_isMacroTail hG.1 j_mid σ, fun hPl => ?_⟩
  unfold stkResUnplace StkResIdx.withTemplate at hPl ⊢; dsimp only at hPl ⊢
  by_cases h0 : (⟨0, by omega⟩ : Fin (r.len.1 + 1)) = j_mid
  · rw [h0, Function.update_self] at hPl; cases hPl
  · rw [Function.update_of_ne h0] at hPl; exact hG.2 hPl

lemma stkResDemoteSig_isGood {n R0 M_dir m_micro D₀ M_stk : ℕ}
    {r : StkResIdx n R0 M_dir m_micro D₀ M_stk} (hG : IsGoodStkIdx r)
    (i : Fin (2 * (r.len.1 + 1) + 1)) (d : PaperBand1DirIdx R0) :
    IsGoodStkIdx (stkResDemoteSig r i d) :=
  ⟨stkResDemoteSig_isMacroTail hG.1 i d, hG.2⟩

/-- Terminal-slot permutation on `Fin (2 * (len + 1) + 1)` swapping `2 * len + 1` and `2 * len + 2`. -/
def swapLastTwoFin (len : ℕ) : Equiv.Perm (Fin (2 * (len + 1) + 1)) :=
  Equiv.swap ⟨2 * len + 1, by omega⟩ ⟨2 * len + 2, by omega⟩

lemma swapLastTwoFin_apply_of_lt {len : ℕ} {i : Fin (2 * (len + 1) + 1)} (hi : i.1 < 2 * len + 1) :
    swapLastTwoFin len i = i := by
  unfold swapLastTwoFin
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    (fun h => by have := congrArg Fin.val h; dsimp at this; omega)

lemma swapLastTwoFin_apply_mid (len : ℕ) :
    swapLastTwoFin len ⟨2 * len + 1, by omega⟩ = ⟨2 * len + 2, by omega⟩ :=
  Equiv.swap_apply_left _ _

lemma swapLastTwoFin_apply_end (len : ℕ) :
    swapLastTwoFin len ⟨2 * len + 2, by omega⟩ = ⟨2 * len + 1, by omega⟩ :=
  Equiv.swap_apply_right _ _

/-- Swaps the last triple's midpoint slot `2m - 1` and far-leaf slot `2m` in `region` and `sig`.
    When `r.template.midPlaced (Fin.last r.len.1) = false` (both slots open), preserves EVERY
    geometric, state, scale, barrier, `stkResTV`, and `stkResDev` quantity identically (`=`)! -/
@[reducible] def stkResSwapLastTwo {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) :
    StkResIdx n R0 M_dir m_micro D₀ M_stk :=
  r.withTemplate
    { midPlaced := r.template.midPlaced
      region := fun i => r.template.region (swapLastTwoFin r.len.1 i)
      sig := fun i => r.template.sig (swapLastTwoFin r.len.1 i) }

lemma stkResSwapLastTwo_isGood {n R0 M_dir m_micro D₀ M_stk : ℕ}
    {r : StkResIdx n R0 M_dir m_micro D₀ M_stk}
    (hOpen : r.template.midPlaced ⟨r.len.1, by omega⟩ = false)
    (hG : IsGoodStkIdx r) :
    IsGoodStkIdx (stkResSwapLastTwo r) := by
  constructor
  · intro i hi
    by_cases h0 : r.len.1 = 0
    · have := i.2; unfold StkResIdx.pathLen stkResSwapLastTwo StkResIdx.withTemplate at this; dsimp at this; omega
    · have hGe3 : 3 ≤ (swapLastTwoFin r.len.1 i).1 := by
        by_cases h1 : i.1 < 2 * r.len.1 + 1
        · rw [swapLastTwoFin_apply_of_lt h1]; exact hi
        · rcases (by have := i.2; unfold StkResIdx.pathLen stkResSwapLastTwo StkResIdx.withTemplate at *; dsimp at *; omega :
            i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with ha | hb
          · have hE : (i : Fin (2 * (r.len.1 + 1) + 1)) = ⟨2 * r.len.1 + 1, by omega⟩ := Fin.ext ha
            have hSw : swapLastTwoFin r.len.1 i = ⟨2 * r.len.1 + 2, by omega⟩ :=
              (congrArg (swapLastTwoFin r.len.1) hE).trans (swapLastTwoFin_apply_mid r.len.1)
            rw [hSw]; dsimp; omega
          · have hE : (i : Fin (2 * (r.len.1 + 1) + 1)) = ⟨2 * r.len.1 + 2, by omega⟩ := Fin.ext hb
            have hSw : swapLastTwoFin r.len.1 i = ⟨2 * r.len.1 + 1, by omega⟩ :=
              (congrArg (swapLastTwoFin r.len.1) hE).trans (swapLastTwoFin_apply_end r.len.1)
            rw [hSw]; dsimp; omega
      exact hG.1 (swapLastTwoFin r.len.1 i) hGe3
  · intro hPl
    by_cases h0 : r.len.1 = 0
    · have hEq : (⟨0, by omega⟩ : Fin (r.len.1 + 1)) = ⟨r.len.1, by omega⟩ := Fin.ext h0.symm
      change r.template.midPlaced ⟨0, by omega⟩ = true at hPl
      rw [hEq, hOpen] at hPl; cases hPl
    · change (r.template.region (swapLastTwoFin r.len.1 ⟨1, by omega⟩)).1.isLeft
      rw [swapLastTwoFin_apply_of_lt (len := r.len.1) (i := ⟨1, by omega⟩) (show (1 : ℕ) < 2 * r.len.1 + 1 by omega)]; exact hG.2 hPl

/-- Helper: collinearity invariance when swapping the last two vertices of a triple. -/
private lemma collinear_swap_last_line {n : ℕ} {a b c p : Fin n × Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hCol : Collinear (toZ a) (toZ b) (toZ c)) :
    Collinear (toZ a) (toZ b) (toZ p) ↔ Collinear (toZ a) (toZ c) (toZ p) := by
  have hCol1 : Collinear (toZ a) (toZ c) (toZ b) := (collinear_symm_123 hCol).2.1
  constructor
  · intro h1
    by_cases hpa : p = a
    · subst hpa; rw [collinear_iff_det2_eq_zero]; unfold det2; ring
    · exact collinear_trans_12 (by intro h; exact hab (toZ_injective h)) hCol h1
  · intro h2
    by_cases hpa : p = a
    · subst hpa; rw [collinear_iff_det2_eq_zero]; unfold det2; ring
    · exact collinear_trans_12 (by intro h; exact hac (toZ_injective h)) hCol1 h2

set_option maxHeartbeats 3200000 in
/-- **COMPLETE IDENTICAL SYMMETRY OF `stkResSwapLastTwo` (`stkResSwapLastTwo_props`)**:
    When `r.template.midPlaced ⟨r.len.1, _⟩ = false`, swapping slots `2m - 1` and `2m` preserves
    `stkResRetired`, `stkGeoRealizationsRes.card`, `stkResGeoFloor`, `stkResDepth1Geo`,
    `stkResGeoEnv`, `stkResVScale`, `stkResVScaleExact`, `stkResWCrit`, `stkResBarrierExact`,
    `stkResRawCount`, `stkResVRef`, `stkResTV`, and `stkResDev` IDENTICALLY (`=`)! -/
theorem stkResSwapLastTwo_props (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hOpen : r.template.midPlaced ⟨r.len.1, by omega⟩ = false)
    (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) :
    let p := certScheduleBaseActual
    let r_sw := stkResSwapLastTwo r
    (stkResRetired r_sw k st ↔ stkResRetired r k st) ∧
    (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r_sw).card =
      (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r).card ∧
    stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ M_stk r_sw =
      stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ M_stk r ∧
    stkResVScale hn M_dir RB2 hm D₀ M_stk r_sw k =
      stkResVScale hn M_dir RB2 hm D₀ M_stk r k ∧
    stkResVScaleExact hn M_dir RB2 hm D₀ M_stk r_sw k =
      stkResVScaleExact hn M_dir RB2 hm D₀ M_stk r k ∧
    stkResWCrit q hn M_dir RB2 hm D₀ M_stk r_sw k =
      stkResWCrit q hn M_dir RB2 hm D₀ M_stk r k ∧
    stkResBarrierExact q hn M_dir RB2 hm D₀ M_stk r_sw k =
      stkResBarrierExact q hn M_dir RB2 hm D₀ M_stk r k ∧
    stkResRawCount hn p.R0 M_dir RB2 hm D₀ M_stk r_sw st =
      stkResRawCount hn p.R0 M_dir RB2 hm D₀ M_stk r st ∧
    stkResVRef hn M_dir RB2 hm D₀ M_stk r_sw k =
      stkResVRef hn M_dir RB2 hm D₀ M_stk r k ∧
    stkResTV hn M_dir RB2 hm D₀ M_stk r_sw k st =
      stkResTV hn M_dir RB2 hm D₀ M_stk r k st ∧
    stkResDev hn M_dir RB2 hm D₀ M_stk r_sw k st =
      stkResDev hn M_dir RB2 hm D₀ M_stk r k st := by
  intro p r_sw
  let sw := swapLastTwoFin r.len.1
  have hSwInv : ∀ i, sw (sw i) = i := fun i => Equiv.swap_apply_self _ _ i
  have hSw0 : sw ⟨0, by omega⟩ = ⟨0, by omega⟩ := swapLastTwoFin_apply_of_lt (i := ⟨0, by omega⟩) (by dsimp; omega)
  have hSw0Iff : ∀ i, (sw i).1 = 0 ↔ i.1 = 0 := fun i => by
    constructor
    · intro h; have h1 := congrArg sw (Fin.ext h : sw i = ⟨0, by omega⟩); rw [hSwInv, hSw0] at h1; exact congrArg Fin.val h1
    · intro h; rw [show i = ⟨0, by omega⟩ from Fin.ext h, hSw0]
  have hIsPlEq : ∀ i, r_sw.template.isPlaced i = r.template.isPlaced i := fun i => rfl
  have hIsPlSw : ∀ i, r.template.isPlaced (sw i) = r.template.isPlaced i := fun i => by
    by_cases hLt : i.1 < 2 * r.len.1 + 1
    · rw [swapLastTwoFin_apply_of_lt hLt]
    · rcases (by have := i.2; omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2
      · have hE : i = ⟨2 * r.len.1 + 1, by omega⟩ := Fin.ext h1; rw [hE]
        rw [swapLastTwoFin_apply_mid]
        unfold Band3PathTemplateRes.isPlaced
        simp [show (2 * r.len.1 + 2) % 2 = 0 by omega, show (2 * r.len.1 + 1) % 2 = 1 by omega,
          show (2 * r.len.1 + 1) / 2 = r.len.1 by omega, hOpen]
      · have hE : i = ⟨2 * r.len.1 + 2, by omega⟩ := Fin.ext h2; rw [hE]
        rw [swapLastTwoFin_apply_end]
        unfold Band3PathTemplateRes.isPlaced
        simp [show (2 * r.len.1 + 2) % 2 = 0 by omega, show (2 * r.len.1 + 1) % 2 = 1 by omega,
          show (2 * r.len.1 + 1) / 2 = r.len.1 by omega, hOpen]
  have hSwFixPl : ∀ i ∈ r.template.nonRootPlacedSlots, sw i = i := fun i hi => by
    have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    by_cases hLt : i.1 < 2 * r.len.1 + 1
    · exact swapLastTwoFin_apply_of_lt hLt
    · exfalso; rcases (by have := i.2; omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2
      · rw [show i = ⟨2 * r.len.1 + 1, by omega⟩ from Fin.ext h1] at hP
        unfold Band3PathTemplateRes.isPlaced at hP
        simp [show (2 * r.len.1 + 1) % 2 = 1 by omega, show (2 * r.len.1 + 1) / 2 = r.len.1 by omega, hOpen] at hP
      · rw [show i = ⟨2 * r.len.1 + 2, by omega⟩ from Fin.ext h2] at hP
        unfold Band3PathTemplateRes.isPlaced at hP
        simp [show (2 * r.len.1 + 2) % 2 = 0 by omega] at hP
  have hSwMemOp : ∀ i, i ∈ r.template.nonRootOpenSlots ↔ sw i ∈ r.template.nonRootOpenSlots := fun i => by
    simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
      Finset.mem_filter, Finset.mem_univ, true_and, hIsPlSw, ne_eq, hSw0Iff, iff_self]
  -- Exact bijection `f ↦ f ∘ sw` on `stkGeoRealizationsRes` and `stkResValidSet`:
  have hGeoIff : ∀ f, f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r_sw ↔
      (f ∘ sw) ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r := fun f => by
    -- Helper proving forward direction for ANY `(r₁, r₂)` related by `r₂ = stkResSwapLastTwo r₁`:
    have hFwd : ∀ (r₁ : StkResIdx n p.R0 M_dir m_micro D₀ M_stk)
        (g : Fin (2 * (r₁.len.1 + 1) + 1) → Fin n × Fin n),
        g ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk (stkResSwapLastTwo r₁) →
        (g ∘ swapLastTwoFin r₁.len.1) ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r₁ := fun r₁ g hg => by
      rcases (Finset.mem_filter.mp hg).2 with ⟨hInj, hRoot, hReg, hB1, hTrip, hDist⟩
      let sw₁ := swapLastTwoFin r₁.len.1
      have hSw₁Inv : ∀ i, sw₁ (sw₁ i) = i := fun i => Equiv.swap_apply_self _ _ i
      have hSw₁0 : sw₁ (spineSlot (0 : Fin (r₁.len.1 + 2))) = spineSlot (0 : Fin (r₁.len.1 + 2)) :=
        swapLastTwoFin_apply_of_lt (by simp [spineSlot])
      have hSw₁Sp : ∀ t : Fin (r₁.len.1 + 2), t.1 ≤ r₁.len.1 → sw₁ (spineSlot t) = spineSlot t := fun t ht =>
        swapLastTwoFin_apply_of_lt (by simp [spineSlot]; omega)
      have hLastTri := hTrip ⟨r₁.len.1, Nat.lt_succ_self _⟩
      have hLastS0 : spineSlot (⟨r₁.len.1, by omega⟩ : Fin (r₁.len.1 + 1)).castSucc = ⟨2 * r₁.len.1, by omega⟩ := Fin.ext (by simp [spineSlot])
      have hLastM : midSlot (⟨r₁.len.1, by omega⟩ : Fin (r₁.len.1 + 1)) = ⟨2 * r₁.len.1 + 1, by omega⟩ := Fin.ext (by simp [midSlot])
      have hLastS1 : spineSlot (⟨r₁.len.1, by omega⟩ : Fin (r₁.len.1 + 1)).succ = ⟨2 * r₁.len.1 + 2, by omega⟩ := Fin.ext (by simp [spineSlot]; omega)
      rw [hLastS0, hLastM, hLastS1] at hLastTri
      have hNeLast1 : g ⟨2 * r₁.len.1, by omega⟩ ≠ g ⟨2 * r₁.len.1 + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val (hInj h); dsimp at this; omega
      have hNeLast2 : g ⟨2 * r₁.len.1, by omega⟩ ≠ g ⟨2 * r₁.len.1 + 2, by omega⟩ := fun h => by
        have := congrArg Fin.val (hInj h); dsimp at this; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInj.comp sw₁.injective, ?_, ?_, ?_, ?_, ?_⟩
      · change g (sw₁ (spineSlot (0 : Fin (r₁.len.1 + 2)))) = r₁.root; rw [hSw₁0]; exact hRoot
      · intro i hi0
        have hSwNe0 : (sw₁ i).1 ≠ 0 := fun h => hi0 (by
          have h1 := congrArg sw₁ (Fin.ext h : sw₁ i = ⟨0, by omega⟩)
          rw [hSw₁Inv, swapLastTwoFin_apply_of_lt (i := ⟨0, by omega⟩) (by dsimp; omega)] at h1; exact congrArg Fin.val h1)
        have hM := hReg (sw₁ i) hSwNe0
        change g (sw₁ i) ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (r₁.template.region (sw₁ (sw₁ i))) at hM
        rwa [hSw₁Inv] at hM
      · intro i j hij; exact hB1 (sw₁ i) (sw₁ j) (fun h => hij (sw₁.injective h))
      · intro j
        by_cases hjLast : j.1 = r₁.len.1
        · have hjE : j = ⟨r₁.len.1, Nat.lt_succ_self _⟩ := Fin.ext hjLast; subst hjE
          change Collinear (toZ (g (sw₁ (spineSlot _)))) (toZ (g (sw₁ (midSlot _)))) (toZ (g (sw₁ (spineSlot _)))) ∧
            RB2 < bdyLineHeight (g (sw₁ (spineSlot _)), g (sw₁ (spineSlot _)))
          rw [hLastS0, hLastM, hLastS1, swapLastTwoFin_apply_of_lt (i := ⟨2 * r₁.len.1, by omega⟩) (by dsimp; omega), swapLastTwoFin_apply_mid, swapLastTwoFin_apply_end]
          refine ⟨(collinear_symm_123 hLastTri.1).2.1, ?_⟩
          have hHt : bdyLineHeight (g ⟨2 * r₁.len.1, by omega⟩, g ⟨2 * r₁.len.1 + 1, by omega⟩) =
              bdyLineHeight (g ⟨2 * r₁.len.1, by omega⟩, g ⟨2 * r₁.len.1 + 2, by omega⟩) := by
            unfold bdyLineHeight; exact primVec_rInfVec_eq_of_collinear hNeLast1 hNeLast2 hLastTri.1
          rw [hHt]; exact hLastTri.2
        · have hjLt : j.1 < r₁.len.1 := by have := j.2; omega
          change Collinear (toZ (g (sw₁ (spineSlot j.castSucc)))) (toZ (g (sw₁ (midSlot j)))) (toZ (g (sw₁ (spineSlot j.succ)))) ∧
            RB2 < bdyLineHeight (g (sw₁ (spineSlot j.castSucc)), g (sw₁ (spineSlot j.succ)))
          rw [hSw₁Sp j.castSucc (by simp; omega), swapLastTwoFin_apply_of_lt (by simp [midSlot]; omega),
              hSw₁Sp j.succ (by simp; omega)]
          exact hTrip j
      · intro j₁ j₂ hne
        -- Show line of triple `j` in `g ∘ sw₁` is identical to line of triple `j` in `g`!
        have hLineEq : ∀ (j : Fin (r₁.len.1 + 1)) (pt : Fin n × Fin n),
            Collinear (toZ (g (sw₁ (spineSlot j.castSucc)))) (toZ (g (sw₁ (spineSlot j.succ)))) (toZ pt) ↔
            Collinear (toZ (g (spineSlot j.castSucc))) (toZ (g (spineSlot j.succ))) (toZ pt) := fun j pt => by
          by_cases hj : j.1 = r₁.len.1
          · have hjE : j = ⟨r₁.len.1, Nat.lt_succ_self _⟩ := Fin.ext hj; subst hjE
            rw [hLastS0, hLastS1, swapLastTwoFin_apply_of_lt (i := ⟨2 * r₁.len.1, by omega⟩) (by dsimp; omega), swapLastTwoFin_apply_end]
            exact collinear_swap_last_line hNeLast1 hNeLast2 hLastTri.1
          · rw [hSw₁Sp j.castSucc (by have := j.2; simp; omega), hSw₁Sp j.succ (by have := j.2; simp; omega)]
        change ¬ Collinear (toZ (g (sw₁ (spineSlot j₁.castSucc)))) (toZ (g (sw₁ (spineSlot j₁.succ)))) (toZ (g (sw₁ (spineSlot j₂.castSucc)))) ∨
          ¬ Collinear (toZ (g (sw₁ (spineSlot j₁.castSucc)))) (toZ (g (sw₁ (spineSlot j₁.succ)))) (toZ (g (sw₁ (spineSlot j₂.succ))))
        rw [hLineEq j₁, hLineEq j₁]
        by_cases hj2 : j₂.1 = r₁.len.1
        · have hj2E : j₂ = ⟨r₁.len.1, Nat.lt_succ_self _⟩ := Fin.ext hj2; subst hj2E
          rw [hLastS0, hLastS1, swapLastTwoFin_apply_of_lt (i := ⟨2 * r₁.len.1, by omega⟩) (by dsimp; omega), swapLastTwoFin_apply_end]
          have hD := hDist j₁ ⟨r₁.len.1, Nat.lt_succ_self _⟩ hne
          rw [hLastS0, hLastS1] at hD
          rcases hD with hC0 | hC2
          · exact Or.inl hC0
          · by_cases hC0' : Collinear (toZ (g (spineSlot j₁.castSucc))) (toZ (g (spineSlot j₁.succ))) (toZ (g ⟨2 * r₁.len.1, by omega⟩))
            · right; intro hC1; apply hC2
              have hNeJ1 : g (spineSlot j₁.castSucc) ≠ g (spineSlot j₁.succ) := fun h => by
                have := congrArg Fin.val (hInj h); simp [spineSlot] at this
              have hUV : toZ (g ⟨2 * r₁.len.1, by omega⟩) ≠ toZ (g ⟨2 * r₁.len.1 + 1, by omega⟩) :=
                fun h => hNeLast1 (toZ_injective h)
              have hUVa : Collinear (toZ (g ⟨2 * r₁.len.1, by omega⟩)) (toZ (g ⟨2 * r₁.len.1 + 1, by omega⟩)) (toZ (g (spineSlot j₁.castSucc))) :=
                (collinear_symm_123 (collinear_trans_12 (fun h => hNeJ1 (toZ_injective h)) hC0' hC1)).2.2.2.1
              have hUVb : Collinear (toZ (g ⟨2 * r₁.len.1, by omega⟩)) (toZ (g ⟨2 * r₁.len.1 + 1, by omega⟩)) (toZ (g (spineSlot j₁.succ))) :=
                (collinear_symm_123 (collinear_trans_12 (fun h => hNeJ1 (toZ_injective h.symm))
                  (collinear_symm_123 hC0').1 (collinear_symm_123 hC1).1)).2.2.2.1
              by_cases hUA : toZ (g ⟨2 * r₁.len.1, by omega⟩) = toZ (g (spineSlot j₁.castSucc))
              · rw [← hUA]; exact collinear_trans_12 hUV hUVb hLastTri.1
              · exact collinear_trans_12 (Ne.symm hUA)
                  (collinear_symm_123 (collinear_trans_12 hUV hUVa hUVb)).1
                  (collinear_symm_123 (collinear_trans_12 hUV hUVa hLastTri.1)).1
            · exact Or.inl hC0'
        · rw [hSw₁Sp j₂.castSucc (by have := j₂.2; simp; omega), hSw₁Sp j₂.succ (by have := j₂.2; simp; omega)]
          exact hDist j₁ j₂ hne
    constructor
    · exact hFwd r f
    · intro hf
      have hGeoInv : stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk (stkResSwapLastTwo r_sw) =
          stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r := by
        unfold stkGeoRealizationsRes
        congr 1; funext g
        unfold IsStkGeoPathRes
        have hRegInv : (stkResSwapLastTwo r_sw).template.region = r.template.region := by
          funext i; exact congrArg r.template.region (hSwInv i)
        rw [hRegInv]
      have h := hFwd r_sw (f ∘ sw) (hGeoInv.symm ▸ hf)
      have hEq : (f ∘ sw) ∘ sw = f := by funext i; exact congrArg f (hSwInv i)
      exact hEq ▸ h
  have hStateIff : ∀ f, IsStkStateValidRes r_sw.template st f ↔ IsStkStateValidRes r.template st (f ∘ sw) := fun f => by
    constructor
    · rintro ⟨hPl, hOp⟩
      refine ⟨fun i hi0 hP => ?_, fun i hi0 hO => ?_⟩
      · have hFix : sw i = i := hSwFixPl i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, hi0⟩)
        change f (sw i) ∈ st.placed; rw [hFix]; exact hPl i hi0 hP
      · have hSw0' : (sw i).1 ≠ 0 := fun h => hi0 ((hSw0Iff i).mp h)
        have hO' : r_sw.template.isPlaced (sw i) = false := by rw [hIsPlEq, hIsPlSw]; exact hO
        rcases hOp (sw i) hSw0' hO' with ⟨h1, h2⟩
        refine ⟨h1, ?_⟩; change siteStateSig st (f (sw i)) = r.template.sig (sw (sw i)) at h2; rwa [hSwInv] at h2
    · rintro ⟨hPl, hOp⟩
      refine ⟨fun i hi0 hP => ?_, fun i hi0 hO => ?_⟩
      · have hFix : sw i = i := hSwFixPl i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, hi0⟩)
        have h1 := hPl i hi0 hP; change f (sw i) ∈ st.placed at h1; rwa [hFix] at h1
      · have hSw0' : (sw i).1 ≠ 0 := fun h => hi0 ((hSw0Iff i).mp h)
        have hO' : r.template.isPlaced (sw i) = false := by rw [hIsPlSw]; exact hO
        rcases hOp (sw i) hSw0' hO' with ⟨h1, h2⟩
        change f (sw (sw i)) ∈ st.openSet at h1; rw [hSwInv] at h1
        change siteStateSig st (f (sw (sw i))) = r.template.sig (sw i) at h2; rw [hSwInv] at h2
        exact ⟨h1, h2⟩
  -- 1. `stkResRetired`:
  have hRetIff : stkResRetired r_sw k st ↔ stkResRetired r k st := by
    unfold stkResRetired
    constructor
    · rintro (hR | ⟨i, hi, hB⟩)
      · exact Or.inl hR
      · exact Or.inr ⟨sw i, (hSwMemOp i).mp hi, hB⟩
    · rintro (hR | ⟨i, hi, hB⟩)
      · exact Or.inl hR
      · refine Or.inr ⟨sw i, (hSwMemOp i).mp hi, ?_⟩
        change ¬ paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region (sw (sw i)))) ∨
          paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region (sw (sw i)))) < k
        rwa [hSwInv]
  -- 2. `stkGeoRealizationsRes.card` and `stkResRawCount`:
  have hCompInv : ∀ g : Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n, (g ∘ sw) ∘ sw = g := fun g => by
    funext i; exact congrArg g (hSwInv i)
  have hGeoCard : (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r_sw).card =
      (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r).card :=
    Finset.card_bij (fun f _ => f ∘ sw) (fun f hf => (hGeoIff f).mp hf)
      (fun f₁ _ f₂ _ hEq => by funext i; have := congrFun hEq (sw i); exact by simpa [Function.comp, hSwInv] using this)
      (fun g hg => ⟨g ∘ sw, (hGeoIff (g ∘ sw)).mpr (by rw [hCompInv]; exact hg), hCompInv g⟩)
  have hRawEq : stkResRawCount hn p.R0 M_dir RB2 hm D₀ M_stk r_sw st =
      stkResRawCount hn p.R0 M_dir RB2 hm D₀ M_stk r st := by
    rw [stkResRawCount_eq_card_validSet, stkResRawCount_eq_card_validSet]
    congr 1
    exact Finset.card_bij (fun f _ => f ∘ sw)
      (fun f hf => Finset.mem_filter.mpr ⟨(hGeoIff f).mp (Finset.mem_filter.mp hf).1, (hStateIff f).mp (Finset.mem_filter.mp hf).2⟩)
      (fun f₁ _ f₂ _ hEq => by funext i; have := congrFun hEq (sw i); exact by simpa [Function.comp, hSwInv] using this)
      (fun g hg => ⟨g ∘ sw, Finset.mem_filter.mpr ⟨(hGeoIff (g ∘ sw)).mpr (by rw [hCompInv]; exact (Finset.mem_filter.mp hg).1),
        (hStateIff (g ∘ sw)).mpr (by rw [hCompInv]; exact (Finset.mem_filter.mp hg).2)⟩, hCompInv g⟩)
  -- 3. `stkResGeoEnv`:
  have hFlEq : stkResGeoFloor p.R0 M_dir m_micro D₀ M_stk r_sw = stkResGeoFloor p.R0 M_dir m_micro D₀ M_stk r := by
    unfold stkResGeoFloor
    by_cases h0 : r.len.1 = 0
    · have h1 : sw ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
        have hE1 : (⟨1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = ⟨2 * r.len.1 + 1, by omega⟩ := Fin.ext (show 1 = 2 * r.len.1 + 1 by omega)
        have hE2 : (⟨2, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = ⟨2 * r.len.1 + 2, by omega⟩ := Fin.ext (show 2 = 2 * r.len.1 + 2 by omega)
        rw [hE1, hE2]; exact swapLastTwoFin_apply_mid r.len.1
      have h2 : sw ⟨2, by omega⟩ = ⟨1, by omega⟩ := by
        have hE1 : (⟨1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = ⟨2 * r.len.1 + 1, by omega⟩ := Fin.ext (show 1 = 2 * r.len.1 + 1 by omega)
        have hE2 : (⟨2, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = ⟨2 * r.len.1 + 2, by omega⟩ := Fin.ext (show 2 = 2 * r.len.1 + 2 by omega)
        rw [hE1, hE2]; exact swapLastTwoFin_apply_end r.len.1
      have hC : ((r_sw.template.region ⟨1, by omega⟩).1.isRight ∨ (r_sw.template.region ⟨2, by omega⟩).1.isRight) ↔
          ((r.template.region ⟨1, by omega⟩).1.isRight ∨ (r.template.region ⟨2, by omega⟩).1.isRight) := by
        change ((r.template.region (sw ⟨1, by omega⟩)).1.isRight ∨ (r.template.region (sw ⟨2, by omega⟩)).1.isRight) ↔ _
        rw [h1, h2, or_comm]
      by_cases hP : (r.template.region ⟨1, by omega⟩).1.isRight ∨ (r.template.region ⟨2, by omega⟩).1.isRight
      · rw [if_pos (hC.mpr hP), if_pos hP]; try rfl
      · rw [if_neg (mt hC.mp hP), if_neg hP]; try rfl
    · have h1 : sw ⟨1, by omega⟩ = ⟨1, by omega⟩ := swapLastTwoFin_apply_of_lt (len := r.len.1) (i := ⟨1, by omega⟩) (show (1 : ℕ) < 2 * r.len.1 + 1 by omega)
      have h2 : sw ⟨2, by omega⟩ = ⟨2, by omega⟩ := swapLastTwoFin_apply_of_lt (len := r.len.1) (i := ⟨2, by omega⟩) (show (2 : ℕ) < 2 * r.len.1 + 1 by omega)
      have hC : ((r_sw.template.region ⟨1, by omega⟩).1.isRight ∨ (r_sw.template.region ⟨2, by omega⟩).1.isRight) ↔
          ((r.template.region ⟨1, by omega⟩).1.isRight ∨ (r.template.region ⟨2, by omega⟩).1.isRight) := by
        change ((r.template.region (sw ⟨1, by omega⟩)).1.isRight ∨ (r.template.region (sw ⟨2, by omega⟩)).1.isRight) ↔ _
        rw [h1, h2]
      by_cases hP : (r.template.region ⟨1, by omega⟩).1.isRight ∨ (r.template.region ⟨2, by omega⟩).1.isRight
      · rw [if_pos (hC.mpr hP), if_pos hP]; try rfl
      · rw [if_neg (mt hC.mp hP), if_neg hP]; try rfl
  have hD1Eq : stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ M_stk r_sw = stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ M_stk r := by
    unfold stkResDepth1Geo
    by_cases h0 : r.len.1 = 0
    · have h1 : sw ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
        have hE1 : (⟨1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = ⟨2 * r.len.1 + 1, by omega⟩ := Fin.ext (show 1 = 2 * r.len.1 + 1 by omega)
        have hE2 : (⟨2, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = ⟨2 * r.len.1 + 2, by omega⟩ := Fin.ext (show 2 = 2 * r.len.1 + 2 by omega)
        rw [hE1, hE2]; exact swapLastTwoFin_apply_mid r.len.1
      have h2 : sw ⟨2, by omega⟩ = ⟨1, by omega⟩ := by
        have hE1 : (⟨1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = ⟨2 * r.len.1 + 1, by omega⟩ := Fin.ext (show 1 = 2 * r.len.1 + 1 by omega)
        have hE2 : (⟨2, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = ⟨2 * r.len.1 + 2, by omega⟩ := Fin.ext (show 2 = 2 * r.len.1 + 2 by omega)
        rw [hE1, hE2]; exact swapLastTwoFin_apply_end r.len.1
      change (band3CollinearPairs RB2 r.root (band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (sw ⟨1, by omega⟩)))
        (band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (sw ⟨2, by omega⟩))) : ℝ) = _
      rw [h1, h2]; exact_mod_cast band3CollinearPairs_symm RB2 r.root _ _
    · have h1 : sw ⟨1, by omega⟩ = ⟨1, by omega⟩ := swapLastTwoFin_apply_of_lt (len := r.len.1) (i := ⟨1, by omega⟩) (show (1 : ℕ) < 2 * r.len.1 + 1 by omega)
      have h2 : sw ⟨2, by omega⟩ = ⟨2, by omega⟩ := swapLastTwoFin_apply_of_lt (len := r.len.1) (i := ⟨2, by omega⟩) (show (2 : ℕ) < 2 * r.len.1 + 1 by omega)
      change (band3CollinearPairs RB2 r.root (band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (sw ⟨1, by omega⟩)))
        (band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (sw ⟨2, by omega⟩))) : ℝ) = _
      rw [h1, h2]
  have hEnvEq : stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ M_stk r_sw = stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ M_stk r := by
    unfold stkResGeoEnv; rw [hD1Eq, hFlEq]
  -- Helper: products over `nonRootPlacedSlots` and `nonRootOpenSlots` are preserved identically!
  have hProdPl : ∀ (F : Band3RegionRes p.R0 M_dir m_micro D₀ → ℝ),
      (∏ i ∈ r_sw.template.nonRootPlacedSlots, F (r_sw.template.region i)) =
      ∏ i ∈ r.template.nonRootPlacedSlots, F (r.template.region i) := fun F =>
    Finset.prod_congr rfl fun i hi => by change F (r.template.region (sw i)) = _; rw [hSwFixPl i hi]
  have hProdOp : ∀ (F : Band3RegionRes p.R0 M_dir m_micro D₀ → Band1StateSig p.R0 → ℝ),
      (∏ i ∈ r_sw.template.nonRootOpenSlots, F (r_sw.template.region i) (r_sw.template.sig i)) =
      ∏ i ∈ r.template.nonRootOpenSlots, F (r.template.region i) (r.template.sig i) := fun F =>
    Finset.prod_bij (fun i _ => sw i) (fun i hi => (hSwMemOp i).mp hi)
      (fun a _ b _ h => sw.injective h)
      (fun b hb => ⟨sw b, (hSwMemOp (sw b)).mpr (by rwa [hSwInv]), hSwInv b⟩) (fun _ _ => rfl)
  -- 4. `stkResVScale`, `stkBeta0Prod`, `stkResVScaleExact`, `stkResWCrit`, `stkResBarrierExact`, `stkResVRef`:
  have hPlSame : r_sw.template.nonRootPlacedSlots = r.template.nonRootPlacedSlots := rfl
  have hPathSame : r_sw.pathLen = r.pathLen := rfl
  have hVScEq : stkResVScale hn M_dir RB2 hm D₀ M_stk r_sw k = stkResVScale hn M_dir RB2 hm D₀ M_stk r k := by
    unfold stkResVScale; rw [hGeoCard, hEnvEq, hPlSame]
    rw [hProdOp (fun reg _ => concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg))]
  have hB0Eq : stkBeta0Prod r_sw k = stkBeta0Prod r k := by
    unfold stkBeta0Prod
    exact hProdOp (fun reg sg => ∏ d ∈ Finset.univ.filter (fun d => sg d = false),
      band1Beta0Step M_dir n k d.1 ((band3RegionResCell reg).band1Band d))
  have hVScFullEq : stkResVScaleFull hn M_dir RB2 hm D₀ M_stk r_sw k = stkResVScaleFull hn M_dir RB2 hm D₀ M_stk r k := by
    unfold stkResVScaleFull; rw [hVScEq]
    rw [hProdPl (fun reg => concreteRhoCell n k (band3RegionResCell reg)),
        hProdOp (fun reg sg => ∏ d ∈ Finset.univ.filter (fun d => sg d = true),
          concreteBeta1Cell M_dir n k (band3RegionResCell reg) d)]
  have hVScExEq : stkResVScaleExact hn M_dir RB2 hm D₀ M_stk r_sw k = stkResVScaleExact hn M_dir RB2 hm D₀ M_stk r k := by
    unfold stkResVScaleExact; rw [hVScFullEq, hB0Eq]
  have hWCritEq : stkResWCrit q hn M_dir RB2 hm D₀ M_stk r_sw k = stkResWCrit q hn M_dir RB2 hm D₀ M_stk r k := by
    unfold stkResWCrit stkResPostGVVScaleExact; dsimp only
    rw [hPathSame, hVScEq, hB0Eq,
        hProdPl (fun reg => localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n k (band3RegionResCell reg)) *
          (concreteRhoCell n k (band3RegionResCell reg) + 1)),
        hProdOp (fun reg sg => ∏ d ∈ Finset.univ.filter (fun d => sg d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell reg) d) *
            (concreteBeta1Cell M_dir n k (band3RegionResCell reg) d + 1))]
  have hBarEq : stkResBarrierExact q hn M_dir RB2 hm D₀ M_stk r_sw k = stkResBarrierExact q hn M_dir RB2 hm D₀ M_stk r k := by
    unfold stkResBarrierExact; rw [hPathSame, hVScExEq, hWCritEq]
  have hVRefEq : stkResVRef hn M_dir RB2 hm D₀ M_stk r_sw k = stkResVRef hn M_dir RB2 hm D₀ M_stk r k := by
    unfold stkResVRef; rw [hGeoCard,
      hProdPl (fun reg => concreteRhoCell n k (band3RegionResCell reg) / (n : ℝ)),
      hProdOp (fun reg sg => band1SigProbStep M_dir n k (band3RegionResCell reg) sg *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg))]
  -- 5. `stkResTV` and `stkResDev`:
  have hTVEq : stkResTV hn M_dir RB2 hm D₀ M_stk r_sw k st = stkResTV hn M_dir RB2 hm D₀ M_stk r k st := by
    unfold stkResTV
    by_cases hLen : 1 ≤ r.len.1
    · have hLenSw : 1 ≤ r_sw.len.1 := hLen
      rw [dif_pos hLenSw, dif_pos hLen]
      have hPreEq : stkResPrefix r_sw hLenSw = stkResPrefix r hLen := by
        unfold stkResPrefix; dsimp only [r_sw, stkResSwapLastTwo, StkResIdx.withTemplate]
        congr 1; congr 1
        · funext i; exact congrArg r.template.region (swapLastTwoFin_apply_of_lt (len := r.len.1) (i := ⟨i.1, by have := i.2; omega⟩) (by have := i.2; dsimp; omega))
        · funext i; exact congrArg r.template.sig (swapLastTwoFin_apply_of_lt (len := r.len.1) (i := ⟨i.1, by have := i.2; omega⟩) (by have := i.2; dsimp; omega))
      rw [hPreEq]
      refine Finset.sum_congr rfl fun f_pre _ => ?_
      set y := f_pre (Fin.last (2 * ((stkResPrefix r hLen).len.1 + 1)))
      have hTailSw : stkResTail1 r_sw hLenSw y = stkResSwapLastTwo (stkResTail1 r hLen y) := by
        have hSw0 : swapLastTwoFin 0 ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
          swapLastTwoFin_apply_of_lt (len := 0) (i := ⟨0, by omega⟩) (show (0 : ℕ) < 2 * 0 + 1 by omega)
        have hSw1 : swapLastTwoFin 0 ⟨1, by omega⟩ = ⟨2, by omega⟩ := swapLastTwoFin_apply_mid 0
        have hSw2 : swapLastTwoFin 0 ⟨2, by omega⟩ = ⟨1, by omega⟩ := swapLastTwoFin_apply_end 0
        have hSwR0 : swapLastTwoFin r.len.1 ⟨2 * r.len.1, by omega⟩ = ⟨2 * r.len.1, by omega⟩ :=
          swapLastTwoFin_apply_of_lt (len := r.len.1) (i := ⟨2 * r.len.1, by omega⟩) (show 2 * r.len.1 < 2 * r.len.1 + 1 by omega)
        have hSwR1 : swapLastTwoFin r.len.1 ⟨2 * r.len.1 + 1, by omega⟩ = ⟨2 * r.len.1 + 2, by omega⟩ := swapLastTwoFin_apply_mid r.len.1
        have hSwR2 : swapLastTwoFin r.len.1 ⟨2 * r.len.1 + 2, by omega⟩ = ⟨2 * r.len.1 + 1, by omega⟩ := swapLastTwoFin_apply_end r.len.1
        unfold stkResTail1 stkResSwapLastTwo StkResIdx.withTemplate; dsimp only [r_sw]
        congr 1; congr 1
        · funext i
          rcases (by have := i.2; omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h0 | h1 | h2
          · have hE : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hE]; dsimp only
            rw [hSw0, hSwR0]; dsimp only; rw [if_pos rfl, if_pos rfl]
          · have hE : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hE]; dsimp only
            rw [hSw1, hSwR1]; dsimp only; rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)]
          · have hE : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hE]; dsimp only
            rw [hSw2, hSwR2]; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
        · funext i
          rcases (by have := i.2; omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h0 | h1 | h2
          · have hE : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hE]; dsimp only
            rw [hSw0, hSwR0]; dsimp only; rw [if_pos rfl, if_pos rfl]
          · have hE : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hE]; dsimp only
            rw [hSw1, hSwR1]; dsimp only; rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)]
          · have hE : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hE]; dsimp only
            rw [hSw2, hSwR2]; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      -- Apply depth-1 `vRef` symmetry directly to `stkResTail1 r hLen y`!
      rw [hTailSw]
      set U := stkResTail1 r hLen y
      have hULen : U.len.1 = 0 := rfl
      have hUOpen : U.template.midPlaced ⟨U.len.1, by omega⟩ = false := hOpen
      let swU := swapLastTwoFin U.len.1
      have hSwU0 : swU ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        swapLastTwoFin_apply_of_lt (len := U.len.1) (i := ⟨0, by omega⟩) (show (0 : ℕ) < 2 * U.len.1 + 1 by omega)
      have hSwU1 : swU ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
        rw [show (⟨1, by omega⟩ : Fin (2 * (U.len.1 + 1) + 1)) = ⟨2 * U.len.1 + 1, by omega⟩ from Fin.ext (show 1 = 2 * U.len.1 + 1 by omega),
            show (⟨2, by omega⟩ : Fin (2 * (U.len.1 + 1) + 1)) = ⟨2 * U.len.1 + 2, by omega⟩ from Fin.ext (show 2 = 2 * U.len.1 + 2 by omega)]
        exact swapLastTwoFin_apply_mid U.len.1
      have hSwU2 : swU ⟨2, by omega⟩ = ⟨1, by omega⟩ := by
        rw [show (⟨2, by omega⟩ : Fin (2 * (U.len.1 + 1) + 1)) = ⟨2 * U.len.1 + 2, by omega⟩ from Fin.ext (show 2 = 2 * U.len.1 + 2 by omega),
            show (⟨1, by omega⟩ : Fin (2 * (U.len.1 + 1) + 1)) = ⟨2 * U.len.1 + 1, by omega⟩ from Fin.ext (show 1 = 2 * U.len.1 + 1 by omega)]
        exact swapLastTwoFin_apply_end U.len.1
      -- Depth-1 `vRef` equality via `stkResGeoRealizationsRes.card` bijection + product invariance:
      have hUC : (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk (stkResSwapLastTwo U)).card =
          (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk U).card := by
        have hUInv : ∀ i, swU (swU i) = i := fun i => Equiv.swap_apply_self _ _ i
        refine Finset.card_bij (fun g _ => g ∘ swU) ?_
          (fun g₁ _ g₂ _ hEq => by funext i; have := congrFun hEq (swU i); exact by simpa [Function.comp, hUInv] using this)
          (fun g hg => ⟨g ∘ swU, ?_, by funext i; exact congrArg g (hUInv i)⟩)
        · intro g hg
          rcases (Finset.mem_filter.mp hg).2 with ⟨hInj, hRt, hRg, hB, hTr, _⟩
          have hT0 := hTr ⟨0, by omega⟩
          have hS0 : spineSlot (⟨0, by omega⟩ : Fin (U.len.1 + 1)).castSucc = ⟨0, by omega⟩ := Fin.ext rfl
          have hM0 : midSlot (⟨0, by omega⟩ : Fin (U.len.1 + 1)) = ⟨1, by omega⟩ := Fin.ext rfl
          have hS1 : spineSlot (⟨0, by omega⟩ : Fin (U.len.1 + 1)).succ = ⟨2, by omega⟩ := Fin.ext rfl
          rw [hS0, hM0, hS1] at hT0
          have hNe1 : g ⟨0, by omega⟩ ≠ g ⟨1, by omega⟩ := fun h => Nat.zero_ne_one (Fin.mk.inj (hInj h))
          have hNe2 : g ⟨0, by omega⟩ ≠ g ⟨2, by omega⟩ := fun h => by have := Fin.mk.inj (hInj h); omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInj.comp swU.injective, ?_, ?_,
            fun i j hij => hB (swU i) (swU j) (fun h => hij (swU.injective h)), ?_,
            fun j₁ j₂ hne => absurd (Fin.ext (by have := j₁.2; have := j₂.2; omega : j₁.1 = j₂.1)) hne⟩
          · change g (swU ⟨0, by omega⟩) = U.root; rw [hSwU0]; exact hRt
          · intro i hi0
            have hSwNe0 : (swU i).1 ≠ 0 := fun h => hi0 (by
              have h1 := congrArg swU (Fin.ext h : swU i = ⟨0, by omega⟩); rw [hUInv, hSwU0] at h1; exact congrArg Fin.val h1)
            have hM := hRg (swU i) hSwNe0
            change g (swU i) ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (U.template.region (swU (swU i))) at hM
            rwa [hUInv] at hM
          · intro j; have hjLt1 : j.1 < 1 := j.2
            rw [show j = ⟨0, by omega⟩ from Fin.ext (show j.1 = 0 by omega)]
            change Collinear (toZ (g (swU ⟨0, by omega⟩))) (toZ (g (swU ⟨1, by omega⟩))) (toZ (g (swU ⟨2, by omega⟩))) ∧
              RB2 < bdyLineHeight (g (swU ⟨0, by omega⟩), g (swU ⟨2, by omega⟩))
            rw [hSwU0, hSwU1, hSwU2]
            refine ⟨(collinear_symm_123 hT0.1).2.1, ?_⟩
            have hHt : bdyLineHeight (g ⟨0, by omega⟩, g ⟨1, by omega⟩) = bdyLineHeight (g ⟨0, by omega⟩, g ⟨2, by omega⟩) := by
              unfold bdyLineHeight; exact primVec_rInfVec_eq_of_collinear hNe1 hNe2 hT0.1
            rw [hHt]; exact hT0.2
        · rcases (Finset.mem_filter.mp hg).2 with ⟨hInj, hRt, hRg, hB, hTr, _⟩
          have hT0 := hTr ⟨0, by omega⟩
          have hS0 : spineSlot (⟨0, by omega⟩ : Fin (U.len.1 + 1)).castSucc = ⟨0, by omega⟩ := Fin.ext rfl
          have hM0 : midSlot (⟨0, by omega⟩ : Fin (U.len.1 + 1)) = ⟨1, by omega⟩ := Fin.ext rfl
          have hS1 : spineSlot (⟨0, by omega⟩ : Fin (U.len.1 + 1)).succ = ⟨2, by omega⟩ := Fin.ext rfl
          rw [hS0, hM0, hS1] at hT0
          have hNe1 : g ⟨0, by omega⟩ ≠ g ⟨1, by omega⟩ := fun h => Nat.zero_ne_one (Fin.mk.inj (hInj h))
          have hNe2 : g ⟨0, by omega⟩ ≠ g ⟨2, by omega⟩ := fun h => by have := Fin.mk.inj (hInj h); omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInj.comp swU.injective, ?_, ?_,
            fun i j hij => hB (swU i) (swU j) (fun h => hij (swU.injective h)), ?_,
            fun j₁ j₂ hne => absurd (Fin.ext (by have h1 : j₁.1 < 1 := j₁.2; have h2 : j₂.1 < 1 := j₂.2; omega : j₁.1 = j₂.1)) hne⟩
          · change g (swU ⟨0, by omega⟩) = U.root; rw [hSwU0]; exact hRt
          · intro i hi0
            have hSwNe0 : (swU i).1 ≠ 0 := fun h => hi0 (by
              have h1 := congrArg swU (Fin.ext h : swU i = ⟨0, by omega⟩); rw [hUInv, hSwU0] at h1; exact congrArg Fin.val h1)
            exact hRg (swU i) hSwNe0
          · intro j; have hjLt1 : j.1 < 1 := j.2
            rw [show j = ⟨0, by omega⟩ from Fin.ext (show j.1 = 0 by omega)]
            change Collinear (toZ (g (swU ⟨0, by omega⟩))) (toZ (g (swU ⟨1, by omega⟩))) (toZ (g (swU ⟨2, by omega⟩))) ∧
              RB2 < bdyLineHeight (g (swU ⟨0, by omega⟩), g (swU ⟨2, by omega⟩))
            rw [hSwU0, hSwU1, hSwU2]
            refine ⟨(collinear_symm_123 hT0.1).2.1, ?_⟩
            have hHt : bdyLineHeight (g ⟨0, by omega⟩, g ⟨1, by omega⟩) = bdyLineHeight (g ⟨0, by omega⟩, g ⟨2, by omega⟩) := by
              unfold bdyLineHeight; exact primVec_rInfVec_eq_of_collinear hNe1 hNe2 hT0.1
            rw [hHt]; exact hT0.2
      have hUPl : U.template.nonRootPlacedSlots = ∅ := by
        ext i; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
          Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro hP _; unfold Band3PathTemplateRes.isPlaced at hP
        by_cases hO : i.1 % 2 = 1
        · rw [dif_pos hO] at hP
          rw [show (⟨i.1 / 2, by have := i.2; omega⟩ : Fin (U.len.1 + 1)) = ⟨U.len.1, by omega⟩ from Fin.ext (by have := i.2; omega), hUOpen] at hP
          cases hP
        · rw [dif_neg hO] at hP; cases hP
      have hUOp : U.template.nonRootOpenSlots = ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (2 * (U.len.1 + 1) + 1))) := by
        ext i; simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
          Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        rcases (by have := i.2; omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h0 | h1 | h2
        · have hE : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hE]; simp [Fin.ext_iff]
        · have hE : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hE]
          have hPl1 : U.template.isPlaced ⟨1, by omega⟩ = false := by
            unfold Band3PathTemplateRes.isPlaced; rw [dif_pos (by omega)]
            rw [show (⟨1 / 2, by omega⟩ : Fin (U.len.1 + 1)) = ⟨U.len.1, by omega⟩ from Fin.ext (show 1 / 2 = U.len.1 by omega)]
            exact hUOpen
          exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hPl1, Nat.one_ne_zero⟩⟩
        · have hE : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hE]
          have hPl2 : U.template.isPlaced ⟨2, by omega⟩ = false := by
            unfold Band3PathTemplateRes.isPlaced; rw [dif_neg (by omega)]
          exact ⟨fun _ => Or.inr rfl, fun _ => ⟨hPl2, by omega⟩⟩
      have hUPlSw : (stkResSwapLastTwo U).template.nonRootPlacedSlots = ∅ := hUPl
      have hUOpSw : (stkResSwapLastTwo U).template.nonRootOpenSlots = ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (2 * (U.len.1 + 1) + 1))) := hUOp
      unfold stkResVRef
      rw [hUC, hUPlSw, hUPl, Finset.prod_empty, hUOpSw, hUOp,
          Finset.prod_pair (fun h => by have := Fin.mk.inj h; omega),
          Finset.prod_pair (fun h => by have := Fin.mk.inj h; omega)]
      dsimp only [stkResSwapLastTwo, StkResIdx.withTemplate]
      change (_ * _) * ((band1SigProbStep M_dir n k (band3RegionResCell (U.template.region (swU ⟨1, by omega⟩))) (U.template.sig (swU ⟨1, by omega⟩)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (U.template.region (swU ⟨1, by omega⟩)))) *
        (band1SigProbStep M_dir n k (band3RegionResCell (U.template.region (swU ⟨2, by omega⟩))) (U.template.sig (swU ⟨2, by omega⟩)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (U.template.region (swU ⟨2, by omega⟩))))) = _
      rw [hSwU1, hSwU2]; ring
    · rw [dif_neg hLen, dif_neg hLen]; exact hVRefEq
  have hDevEq : stkResDev hn M_dir RB2 hm D₀ M_stk r_sw k st = stkResDev hn M_dir RB2 hm D₀ M_stk r k st := by
    unfold stkResDev; rw [hRawEq, hTVEq]
  exact ⟨hRetIff, hGeoCard, hEnvEq, hVScEq, hVScExEq, hWCritEq, hBarEq, hRawEq, hVRefEq, hTVEq, hDevEq⟩

/-- Depth-1 root triple prefix `r₀` of any `r : StkResIdx`. -/
def stkResDepth1Prefix {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) :
    StkResIdx n R0 M_dir m_micro D₀ M_stk where
  root := r.root
  len := ⟨0, by have := r.len.2; omega⟩
  template :=
    { midPlaced := fun _ => r.template.midPlaced ⟨0, by omega⟩
      region := fun i => r.template.region ⟨i.1, by have hi : i.1 < 2 * (0 + 1) + 1 := i.2; omega⟩
      sig := fun i => r.template.sig ⟨i.1, by have hi : i.1 < 2 * (0 + 1) + 1 := i.2; omega⟩ }

set_option maxHeartbeats 3200000 in
/-- **EXACT DEPTH-1 PREFIX AND LENGTH-`(m - 1)` PREFIX SCALING IDENTITIES (`stkResPrefix_scale_bounds`)**:
    1. Depth-1 prefix `r₀ := stkResDepth1Prefix r` satisfies
       `(|G(r₀)| + G_env(r₀)) * (n² * ln n)^{r.len.1} = G_env(r)` (for `1 ≤ r.len.1`);
    2. Length-`(m - 1)` prefix `r_pre := stkResPrefix r hLen` satisfies
       `stkResVScale r_pre k * ((n² * ln n) * tailFac) ≤ (24^{p.Mstk} + 1) * stkResVScale r k`
       and `stkResVRef (stkResTail1 r hLen y) k ≤ 7680000 * (n² * ln n) * tailFac` uniformly in `y`! -/
theorem stkResPrefix_scale_bounds {n M_dir RB2 m_micro D₀ : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2) (hRB2 : 1 ≤ RB2) (hm : 0 < m_micro)
    (k : ℕ) (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hLen : 1 ≤ r.len.1) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let r₀ := stkResDepth1Prefix r
    let r_pre := stkResPrefix r hLen
    let tailFac : ℝ :=
      (if r.template.midPlaced ⟨r.len.1, by omega⟩ = true then (1 : ℝ) / (n : ℝ) else 1) *
      (if r.template.midPlaced ⟨r.len.1, by omega⟩ = false then
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) else 1) *
      concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))
    (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀).card : ℝ) +
      stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.len.1 =
      stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r ∧
    (∀ y : Fin n × Fin n,
      stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen y) k ≤
        7680000 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) ∧
    stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre k * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) ≤
      ((24 : ℝ) ^ p.Mstk + 1) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by
  intro p hn r₀ r_pre tailFac
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hTailNN : 0 ≤ tailFac := by
    dsimp only [tailFac]
    have h1 : 0 ≤ (if r.template.midPlaced ⟨r.len.1, by omega⟩ = true then (1 : ℝ) / (n : ℝ) else 1) := by split_ifs <;> positivity
    have h2 : 0 ≤ (if r.template.midPlaced ⟨r.len.1, by omega⟩ = false then concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) else 1) := by
      split_ifs <;> [exact (Real.exp_pos _).le; norm_num]
    exact mul_nonneg (mul_nonneg h1 h2) (Real.exp_pos _).le
  -- Part 1: exact depth-1 prefix envelope identity!
  have hPart1 : (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀).card : ℝ) +
      stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.len.1 =
      stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by
    have hCard0 : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀).card : ℝ) =
        stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by
      unfold stkResDepth1Geo
      exact_mod_cast stkGeoRealizationsRes_depth1_card_eq hn p.R0 M_dir RB2 hR0RB2 hm r₀ rfl
    rw [stkResGeoEnv_of_len_zero hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ rfl, hCard0]
    unfold stkResGeoEnv stkResGeoFloor StkResIdx.pathLen
    rw [if_neg (by omega : r.len.1 ≠ 0)]
    have hLen0 : r₀.len.1 = 0 := rfl
    by_cases hP : (r.template.region ⟨1, by omega⟩).1.isRight ∨ (r.template.region ⟨2, by omega⟩).1.isRight
    · rw [if_pos (show (r₀.template.region ⟨1, by omega⟩).1.isRight ∨ (r₀.template.region ⟨2, by omega⟩).1.isRight from hP),
          if_pos hP, hLen0, pow_zero, mul_one]; ring
    · rw [if_neg (show ¬ ((r₀.template.region ⟨1, by omega⟩).1.isRight ∨ (r₀.template.region ⟨2, by omega⟩).1.isRight) from hP),
          if_neg hP, hLen0, zero_add, pow_one, pow_succ']; ring
  -- Part 2: uniform bound on `stkResVRef (stkResTail1 r hLen y) k`:
  have hPart2 : ∀ y : Fin n × Fin n,
      stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen y) k ≤
        7680000 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := fun y => by
    let U := stkResTail1 r hLen y
    have hCard := card_stkGeoRealizationsRes_le_stk hn3 hRB2 hR0RB2 hm U
    simp only [U, stkResTail1, StkResIdx.pathLen, zero_add, pow_one] at hCard
    have hPlFac : (∏ i ∈ U.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (U.template.region i)) / (n : ℝ)) ≤
        320000 * (if r.template.midPlaced ⟨r.len.1, by omega⟩ = true then (1 : ℝ) / (n : ℝ) else 1) := by
      cases hM1 : r.template.midPlaced ⟨r.len.1, by omega⟩ with
      | false =>
        have hEmp : U.template.nonRootPlacedSlots = ∅ := by
          ext x; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
            Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
          intro hT _; unfold Band3PathTemplateRes.isPlaced at hT
          split_ifs at hT; simp [U, stkResTail1, hM1] at hT
        rw [hEmp, Finset.prod_empty]; norm_num
      | true =>
        have hS : U.template.nonRootPlacedSlots = ({⟨1, by omega⟩} : Finset (Fin 3)) := by
          ext x; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
            Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rcases (by have hx : x.1 < 3 := x.2; omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with h0 | h1 | h2
          · have hE : x = ⟨0, by omega⟩ := Fin.ext h0; rw [hE]; simp
          · have hE : x = ⟨1, by omega⟩ := Fin.ext h1; rw [hE]; simp [Band3PathTemplateRes.isPlaced, U, stkResTail1, hM1]
          · have hE : x = ⟨2, by omega⟩ := Fin.ext h2; rw [hE]; simp [Band3PathTemplateRes.isPlaced]
        rw [hS, Finset.prod_singleton, if_pos rfl]
        have hR := unifiedStepCellDensity_le hn hkN (band3RegionResCell (U.template.region ⟨1, by omega⟩))
        exact div_le_div_of_nonneg_right hR hnPos.le |>.trans_eq (by ring)
    have hOpFac : (∏ i ∈ U.template.nonRootOpenSlots,
          band1SigProbStep M_dir n k (band3RegionResCell (U.template.region i)) (U.template.sig i) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (U.template.region i))) ≤
        (if r.template.midPlaced ⟨r.len.1, by omega⟩ = false then
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) else 1) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) := by
      have hSigLe1 : ∀ (c : PaperRefinedCell p.R0) (σ : Band1StateSig p.R0), band1SigProbStep M_dir n k c σ ≤ 1 := fun c σ => by
        unfold band1SigProbStep band1SigProbStepGen
        refine Finset.prod_le_one₀ (fun d _ => by
          split_ifs
          · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
          · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)
          (fun d _ => by
            split_ifs
            · unfold band1Beta1StepGen beta1Of
              exact stk_mul_exp_neg_le_one _
            · unfold band1Beta0StepGen beta0Of
              exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _)))
      have hSigNN : ∀ (c : PaperRefinedCell p.R0) (σ : Band1StateSig p.R0), 0 ≤ band1SigProbStep M_dir n k c σ := fun c σ => by
        unfold band1SigProbStep band1SigProbStepGen; refine Finset.prod_nonneg fun d _ => ?_
        split_ifs
        · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
        · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
      refine le_trans (Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (hSigNN _ _) (Real.exp_pos _).le)
        fun _ _ => mul_le_of_le_one_left (Real.exp_pos _).le (hSigLe1 _ _)) (le_of_eq ?_)
      cases hM1 : r.template.midPlaced ⟨r.len.1, by omega⟩ with
      | false =>
        have hS : U.template.nonRootOpenSlots = ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin 3)) := by
          ext x; simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
            Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          rcases (by have hx : x.1 < 3 := x.2; omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with h0 | h1 | h2
          · have hE : x = ⟨0, by omega⟩ := Fin.ext h0; rw [hE]
            exact ⟨fun h => absurd rfl h.2, fun h => by
              rcases h with h1 | h2
              · exact absurd (Fin.mk.inj h1) (by omega)
              · exact absurd (Fin.mk.inj h2) (by omega)⟩
          · have hE : x = ⟨1, by omega⟩ := Fin.ext h1; rw [hE]; simp [Band3PathTemplateRes.isPlaced, U, stkResTail1, hM1]
          · have hE : x = ⟨2, by omega⟩ := Fin.ext h2; rw [hE]
            exact ⟨fun _ => Or.inr rfl, fun _ => ⟨by unfold Band3PathTemplateRes.isPlaced; rw [dif_neg (by omega)], by omega⟩⟩
        rw [hS, Finset.prod_pair (fun h => by have := Fin.mk.inj h; omega)]; simp [U, stkResTail1]
      | true =>
        have hS : U.template.nonRootOpenSlots = ({⟨2, by omega⟩} : Finset (Fin 3)) := by
          ext x; simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
            Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rcases (by have hx : x.1 < 3 := x.2; omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with h0 | h1 | h2
          · have hE : x = ⟨0, by omega⟩ := Fin.ext h0; rw [hE]
            exact ⟨fun h => absurd rfl h.2, fun h => absurd (Fin.mk.inj h) (by omega)⟩
          · have hE : x = ⟨1, by omega⟩ := Fin.ext h1; rw [hE]; simp [Band3PathTemplateRes.isPlaced, U, stkResTail1, hM1]
          · have hE : x = ⟨2, by omega⟩ := Fin.ext h2; rw [hE]
            exact ⟨fun _ => rfl, fun _ => ⟨by unfold Band3PathTemplateRes.isPlaced; rw [dif_neg (by omega)], by omega⟩⟩
        rw [hS, Finset.prod_singleton]; simp [U, stkResTail1]
    unfold stkResVRef
    have hM1 := mul_le_mul hCard hPlFac (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (by positivity)
    have hM2 := mul_le_mul hM1 hOpFac (Finset.prod_nonneg fun _ _ => mul_nonneg (by
      unfold band1SigProbStep band1SigProbStepGen; refine Finset.prod_nonneg fun d _ => by split_ifs <;> [exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le; exact (Real.exp_pos _).le]) (Real.exp_pos _).le) (by positivity)
    dsimp only [tailFac]; linarith
  -- Part 3: `stkResVScale r_pre k * ((n² * ln n) * tailFac) ≤ (24^Mstk + 1) * stkResVScale r k`!
  have hPart3 : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre k * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) ≤
      ((24 : ℝ) ^ p.Mstk + 1) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by
    have hCardPre := card_stkGeoRealizationsRes_le_depth1_mul hn3 hRB2 hR0RB2 hm r_pre
    have hD1Eq : stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre = stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r := rfl
    have hFlStep : stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r_pre * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) =
        stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r := by
      unfold stkResGeoFloor StkResIdx.pathLen
      have hSub : r.len.1 = r_pre.len.1 + 1 := by change r.len.1 = r.len.1 - 1 + 1; omega
      by_cases hP : (r.template.region ⟨1, by omega⟩).1.isRight ∨ (r.template.region ⟨2, by omega⟩).1.isRight
      · rw [if_pos (show (r_pre.template.region ⟨1, by omega⟩).1.isRight ∨ (r_pre.template.region ⟨2, by omega⟩).1.isRight from hP),
            if_pos hP, hSub, pow_succ]; ring
      · rw [if_neg (show ¬ ((r_pre.template.region ⟨1, by omega⟩).1.isRight ∨ (r_pre.template.region ⟨2, by omega⟩).1.isRight) from hP),
            if_neg hP, hSub, pow_succ]; ring
    have hGeoStep : (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre).card : ℝ) +
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
        ((24 : ℝ) ^ p.Mstk + 1) * stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by
      have hCardMul : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre).card : ℝ) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
          (24 : ℝ) ^ r_pre.len.1 * (stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.len.1) := by
        rw [hD1Eq, mul_assoc (24 : ℝ), mul_pow] at hCardPre
        have hSub : r.len.1 = r_pre.len.1 + 1 := by change r.len.1 = r.len.1 - 1 + 1; omega
        rw [hSub, pow_succ]; have hM := mul_le_mul_of_nonneg_right hCardPre (show 0 ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) by positivity)
        exact le_trans hM (le_of_eq (by ring))
      have hEnvMul : stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by
        unfold stkResGeoEnv
        rw [if_neg (by omega : r.len.1 ≠ 0)]
        by_cases hPre0 : r_pre.len.1 = 0
        · rw [if_pos hPre0, zero_add, hFlStep]
          have hNN : 0 ≤ stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.len.1 := by
            unfold stkResDepth1Geo; positivity
          linarith only [hNN]
        · rw [if_neg hPre0, hD1Eq, add_mul, hFlStep]
          have hSub : r.len.1 = r_pre.len.1 + 1 := by change r.len.1 = r.len.1 - 1 + 1; omega
          rw [hSub, pow_succ]
          exact le_of_eq (by ring)
      have h24Le : (24 : ℝ) ^ r_pre.len.1 ≤ (24 : ℝ) ^ p.Mstk := pow_le_pow_right₀ (by norm_num) (by have hL2 : r_pre.len.1 < p.Mstk := r_pre.len.2; omega)
      have hTermLe : stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.len.1 ≤
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by
        unfold stkResGeoEnv; rw [if_neg (by omega : r.len.1 ≠ 0)]
        linarith [(stkResGeoFloor_pos hn3 r).le]
      have hTNN : 0 ≤ stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.len.1 := by
        unfold stkResDepth1Geo; positivity
      have h1 := mul_le_mul h24Le hTermLe hTNN (by positivity)
      linarith
    have hProdSplit :
        ((∏ _i ∈ r_pre.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
         (∏ i ∈ r_pre.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_pre.template.region i)))) * tailFac =
        (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) := by
      let emb : Fin (2 * (r_pre.len.1 + 1) + 1) ↪ Fin (2 * (r.len.1 + 1) + 1) :=
        ⟨fun i => ⟨i.1, by have := i.2; dsimp [r_pre, stkResPrefix] at *; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hEmbVal : ∀ a, (emb a).1 = a.1 := fun _ => rfl
      have hIsPlPre : ∀ (x : Fin (2 * (r.len.1 + 1) + 1)) (hx : x.1 < 2 * (r_pre.len.1 + 1) + 1),
          r.template.isPlaced x = r_pre.template.isPlaced ⟨x.1, hx⟩ := fun x hx => by
        unfold Band3PathTemplateRes.isPlaced
        by_cases hOdd : x.1 % 2 = 1
        · rw [dif_pos hOdd, dif_pos hOdd]; rfl
        · rw [dif_neg hOdd, dif_neg hOdd]
      have hPlSplit : r.template.nonRootPlacedSlots =
          r_pre.template.nonRootPlacedSlots.map emb ∪
            (if r.template.midPlaced ⟨r.len.1, by omega⟩ = true then ({⟨2 * r.len.1 + 1, by omega⟩} : Finset _) else ∅) := by
        ext x; simp only [Finset.mem_union, Finset.mem_map, Band3PathTemplateRes.nonRootPlacedSlots,
          Band3PathTemplateRes.placedSlots, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hxLt : x.1 < 2 * (r_pre.len.1 + 1) + 1
        · have hNotT : x ∉ (if r.template.midPlaced ⟨r.len.1, by omega⟩ = true then ({⟨2 * r.len.1 + 1, by omega⟩} : Finset _) else ∅) := by
            split_ifs
            · rw [Finset.mem_singleton]; intro h; have := congrArg Fin.val h; dsimp [r_pre, stkResPrefix] at *; omega
            · exact Finset.notMem_empty _
          rw [or_iff_left hNotT, hIsPlPre x hxLt]; constructor
          · intro hx; exact ⟨⟨x.1, hxLt⟩, ⟨hx.1, hx.2⟩, Fin.ext rfl⟩
          · rintro ⟨a, ha, rfl⟩
            have haEq : (⟨(emb a).1, hxLt⟩ : Fin (2 * (r_pre.len.1 + 1) + 1)) = a := Fin.ext (hEmbVal a)
            rw [haEq, hEmbVal]; exact ha
        · have hNotM : ¬ ∃ a, (r_pre.template.isPlaced a = true ∧ a.1 ≠ 0) ∧ emb a = x := by rintro ⟨a, _, rfl⟩; exact hxLt a.2
          rw [or_iff_right hNotM]
          rcases (by have := x.2; dsimp [r_pre, stkResPrefix] at hxLt; omega : x.1 = 2 * r.len.1 + 1 ∨ x.1 = 2 * r.len.1 + 2) with h1 | h2
          · have hE : x = ⟨2 * r.len.1 + 1, by omega⟩ := Fin.ext h1; rw [hE]
            have hPlIff : r.template.isPlaced ⟨2 * r.len.1 + 1, by omega⟩ = r.template.midPlaced ⟨r.len.1, by omega⟩ := by
              unfold Band3PathTemplateRes.isPlaced; simp [show (2 * r.len.1 + 1) % 2 = 1 by omega, show (2 * r.len.1 + 1) / 2 = r.len.1 by omega]
            rw [hPlIff]; cases r.template.midPlaced ⟨r.len.1, by omega⟩ <;> simp
          · have hE : x = ⟨2 * r.len.1 + 2, by omega⟩ := Fin.ext h2; rw [hE]
            have hPlF : r.template.isPlaced ⟨2 * r.len.1 + 2, by omega⟩ = false := by
              unfold Band3PathTemplateRes.isPlaced; simp [show (2 * r.len.1 + 2) % 2 = 0 by omega]
            rw [hPlF]; split_ifs <;> simp [Fin.ext_iff]
      have hPlDisj : Disjoint (r_pre.template.nonRootPlacedSlots.map emb)
          (if r.template.midPlaced ⟨r.len.1, by omega⟩ = true then ({⟨2 * r.len.1 + 1, by omega⟩} : Finset _) else ∅) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
        split_ifs at hx2
        · have h1 := congrArg Fin.val (Finset.mem_singleton.mp hx2)
          have ha2 : a.1 < 2 * (r.len.1 - 1 + 1) + 1 := a.2
          rw [hEmbVal] at h1; dsimp at h1; omega
        · exact Finset.notMem_empty _ hx2
      have hOpSplit : r.template.nonRootOpenSlots =
          r_pre.template.nonRootOpenSlots.map emb ∪
            (insert ⟨2 * r.len.1 + 2, by omega⟩ (if r.template.midPlaced ⟨r.len.1, by omega⟩ = false then ({⟨2 * r.len.1 + 1, by omega⟩} : Finset _) else ∅)) := by
        ext x; simp only [Finset.mem_union, Finset.mem_map, Band3PathTemplateRes.nonRootOpenSlots,
          Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hxLt : x.1 < 2 * (r_pre.len.1 + 1) + 1
        · have hNotT : ¬ (x = ⟨2 * r.len.1 + 2, by omega⟩ ∨ x ∈ (if r.template.midPlaced ⟨r.len.1, by omega⟩ = false then ({⟨2 * r.len.1 + 1, by omega⟩} : Finset _) else ∅)) := by
            rintro (hEq | hIn)
            · have := congrArg Fin.val hEq; dsimp [r_pre, stkResPrefix] at *; omega
            · split_ifs at hIn
              · have := congrArg Fin.val (Finset.mem_singleton.mp hIn); dsimp [r_pre, stkResPrefix] at *; omega
              · exact Finset.notMem_empty _ hIn
          rw [or_iff_left hNotT, hIsPlPre x hxLt]; constructor
          · intro hx; exact ⟨⟨x.1, hxLt⟩, ⟨hx.1, hx.2⟩, Fin.ext rfl⟩
          · rintro ⟨a, ha, rfl⟩
            have haEq : (⟨(emb a).1, hxLt⟩ : Fin (2 * (r_pre.len.1 + 1) + 1)) = a := Fin.ext (hEmbVal a)
            rw [haEq, hEmbVal]; exact ha
        · have hNotM : ¬ ∃ a, (r_pre.template.isPlaced a = false ∧ a.1 ≠ 0) ∧ emb a = x := by rintro ⟨a, _, rfl⟩; exact hxLt a.2
          rw [or_iff_right hNotM]
          rcases (by have := x.2; dsimp [r_pre, stkResPrefix] at hxLt; omega : x.1 = 2 * r.len.1 + 1 ∨ x.1 = 2 * r.len.1 + 2) with h1 | h2
          · have hE : x = ⟨2 * r.len.1 + 1, by omega⟩ := Fin.ext h1; rw [hE]
            have hPlIff : r.template.isPlaced ⟨2 * r.len.1 + 1, by omega⟩ = r.template.midPlaced ⟨r.len.1, by omega⟩ := by
              unfold Band3PathTemplateRes.isPlaced; simp [show (2 * r.len.1 + 1) % 2 = 1 by omega, show (2 * r.len.1 + 1) / 2 = r.len.1 by omega]
            rw [hPlIff]; cases r.template.midPlaced ⟨r.len.1, by omega⟩ <;> simp [Fin.ext_iff]
          · have hE : x = ⟨2 * r.len.1 + 2, by omega⟩ := Fin.ext h2; rw [hE]
            have hPlF : r.template.isPlaced ⟨2 * r.len.1 + 2, by omega⟩ = false := by
              unfold Band3PathTemplateRes.isPlaced; simp [show (2 * r.len.1 + 2) % 2 = 0 by omega]
            rw [hPlF]; simp
      have hOpDisj : Disjoint (r_pre.template.nonRootOpenSlots.map emb)
          (insert ⟨2 * r.len.1 + 2, by omega⟩ (if r.template.midPlaced ⟨r.len.1, by omega⟩ = false then ({⟨2 * r.len.1 + 1, by omega⟩} : Finset _) else ∅)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
        rcases Finset.mem_insert.mp hx2 with hEq | hIn
        · have h1 := congrArg Fin.val hEq
          have ha2 : a.1 < 2 * (r.len.1 - 1 + 1) + 1 := a.2
          rw [hEmbVal] at h1; dsimp at h1; omega
        · split_ifs at hIn
          · have h1 := congrArg Fin.val (Finset.mem_singleton.mp hIn)
            have ha2 : a.1 < 2 * (r.len.1 - 1 + 1) + 1 := a.2
            rw [hEmbVal] at h1; dsimp at h1; omega
          · exact Finset.notMem_empty _ hIn
      have hNotInTail : (⟨2 * r.len.1 + 2, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∉
          (if r.template.midPlaced ⟨r.len.1, by omega⟩ = false then ({⟨2 * r.len.1 + 1, by omega⟩} : Finset (Fin (2 * (r.len.1 + 1) + 1))) else ∅) := by
        split_ifs
        · rw [Finset.mem_singleton]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        · exact Finset.notMem_empty _
      rw [hPlSplit, Finset.prod_union hPlDisj, Finset.prod_map, hOpSplit, Finset.prod_union hOpDisj, Finset.prod_map,
          Finset.prod_insert hNotInTail]
      have hRegPre : ∀ a : Fin (2 * (r_pre.len.1 + 1) + 1),
          r.template.region (emb a) = r_pre.template.region a := fun _ => rfl
      simp_rw [hRegPre]
      dsimp only [tailFac]
      cases r.template.midPlaced ⟨r.len.1, by omega⟩ <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Finset.prod_empty, Finset.prod_singleton, one_mul, mul_one] <;> ring
    unfold stkResVScale
    have hW0 : 0 ≤ (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    have hEnvLeNum : stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r ≤
        ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by linarith [Nat.cast_nonneg (α := ℝ) (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card]
    calc _ = ((((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre).card : ℝ) +
                stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre) * ((n : ℝ) ^ 2 * Real.log (n : ℝ))) *
              (((∏ _i ∈ r_pre.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
                (∏ i ∈ r_pre.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_pre.template.region i)))) * tailFac) := by ring
      _ = ((((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre).card : ℝ) +
                stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre) * ((n : ℝ) ^ 2 * Real.log (n : ℝ))) *
              ((∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
               (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) := by rw [hProdSplit]
      _ ≤ (((24 : ℝ) ^ p.Mstk + 1) * stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r) *
              ((∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
               (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) :=
            mul_le_mul_of_nonneg_right hGeoStep hW0
      _ ≤ (((24 : ℝ) ^ p.Mstk + 1) * (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
              stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r)) *
              ((∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
               (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEnvLeNum (by positivity)) hW0
      _ = _ := by ring
  exact ⟨hPart1, hPart2, hPart3⟩

/-- Helper: `st.placed` has at most 2 points on any primitive lattice line `primLinePts a b` (general position!). -/
lemma card_placed_inter_primLinePts_le_two {n k : ℕ}
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    {a b : Fin n × Fin n} (hab : a ≠ b) :
    (st.placed ∩ primLinePts a b).card ≤ 2 := by
  by_contra hGt; push Not at hGt
  obtain ⟨S, hSub, hCard3⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hGt)
  rw [Finset.card_eq_three] at hCard3
  rcases hCard3 with ⟨p₁, p₂, p₃, h12, h13, h23, rfl⟩
  have hm1 := Finset.mem_inter.mp (hSub (show p₁ ∈ ({p₁, p₂, p₃} : Finset _) by simp))
  have hm2 := Finset.mem_inter.mp (hSub (show p₂ ∈ ({p₁, p₂, p₃} : Finset _) by simp))
  have hm3 := Finset.mem_inter.mp (hSub (show p₃ ∈ ({p₁, p₂, p₃} : Finset _) by simp))
  have hc1 : Collinear (toZ a) (toZ b) (toZ p₁) := (Finset.mem_filter.mp hm1.2).2
  have hc2 : Collinear (toZ a) (toZ b) (toZ p₂) := (Finset.mem_filter.mp hm2.2).2
  have hc3 : Collinear (toZ a) (toZ b) (toZ p₃) := (Finset.mem_filter.mp hm3.2).2
  have hCol123 : Collinear (toZ p₁) (toZ p₂) (toZ p₃) := by
    rw [collinear_iff_det2_eq_zero] at hc1 hc2 hc3 ⊢; unfold det2 at hc1 hc2 hc3 ⊢
    have hNe : (toZ b).1 - (toZ a).1 ≠ 0 ∨ (toZ b).2 - (toZ a).2 ≠ 0 := by
      by_contra hAll; push Not at hAll; apply hab; apply toZ_injective; exact Prod.ext (by omega) (by omega)
    rcases hNe with hdx | hdy
    · apply mul_left_cancel₀ hdx
      linear_combination ((toZ p₃).1 - (toZ p₂).1) * hc1 - ((toZ p₃).1 - (toZ p₁).1) * hc2 + ((toZ p₂).1 - (toZ p₁).1) * hc3
    · apply mul_left_cancel₀ hdy
      linear_combination ((toZ p₃).2 - (toZ p₂).2) * hc1 - ((toZ p₃).2 - (toZ p₁).2) * hc2 + ((toZ p₂).2 - (toZ p₁).2) * hc3
  exact hInv.1 p₁ hm1.1 p₂ hm2.1 p₃ hm3.1 h12 h23 h13 hCol123

/-- Helper: every distinct pair `(u, w)` with `bdyLineHeight (u, w) ≤ R0` (`1 ≤ R0`) lies on a
    canonical Band-1 line `band1LineOfPtDir d u` for some `d : PaperBand1DirIdx R0`. -/
lemma exists_band1Dir_of_bdyLineHeight_le {n R0 : ℕ} (hR0 : 1 ≤ R0)
    {u w : Fin n × Fin n} (hne : u ≠ w) (hLe : bdyLineHeight (u, w) ≤ R0) :
    ∃ d : PaperBand1DirIdx R0,
      w ∈ latticeLinePts d.1 (band1LineOfPtDir d u).toLatticeIntercept := by
  set v : ℤ × ℤ := ((w.1.1 : ℤ) - (u.1.1 : ℤ), (w.2.1 : ℤ) - (u.2.1 : ℤ))
  have hvNe : v ≠ (0, 0) := fun h0 => hne (by
    have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
    dsimp [v] at h1 h2; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hDetMem : ∀ d : PaperBand1DirIdx R0, d.1.1 * v.2 - d.1.2 * v.1 = 0 →
      w ∈ latticeLinePts d.1 (band1LineOfPtDir d u).toLatticeIntercept := fun d hDet => by
    have huL := (Finset.mem_filter.mp (mem_latticeLinePts_band1LineOfPtDir d u)).2
    rw [band1LineOfPtDir_dir] at huL
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp [v] at hDet; linarith
  by_cases hv2 : v.2 = 0
  · let d : PaperBand1DirIdx R0 := ⟨(1, 0), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
       Or.inl ⟨hR0, Or.inl rfl⟩⟩⟩
    exact ⟨d, hDetMem d (by simp [d, hv2])⟩
  · by_cases hv1 : v.1 = 0
    · let d : PaperBand1DirIdx R0 := ⟨(0, 1), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
         Or.inl ⟨hR0, Or.inr rfl⟩⟩⟩
      exact ⟨d, hDetMem d (by simp [d, hv1])⟩
    · set pv := primVec v
      have hPr : IsPrimitiveVec pv := isPrimitiveVec_primVec hvNe
      have hMul : ((gcdVec v : ℤ) * pv.1, (gcdVec v : ℤ) * pv.2) = v := mul_primVec_eq v
      have hGPos : 0 < gcdVec v := gcdVec_pos_of_ne_zero hvNe
      have hGInt : (0 : ℤ) < (gcdVec v : ℤ) := by exact_mod_cast hGPos
      have hpv1 : pv.1 ≠ 0 := fun h => hv1 (by have := congrArg Prod.fst hMul; simp [h] at this; exact this.symm)
      have hpv2 : pv.2 ≠ 0 := fun h => hv2 (by have := congrArg Prod.snd hMul; simp [h] at this; exact this.symm)
      have hRInfLe : rInfVec pv ≤ R0 := hLe
      have hRInfGe1 : 1 ≤ rInfVec pv := by
        unfold rInfVec; have : 1 ≤ pv.2.natAbs := Int.natAbs_pos.mpr hpv2; omega
      have hDetPv : pv.1 * v.2 - pv.2 * v.1 = 0 := by
        have h1 : (gcdVec v : ℤ) * pv.1 = v.1 := congrArg Prod.fst hMul
        have h2 : (gcdVec v : ℤ) * pv.2 = v.2 := congrArg Prod.snd hMul
        rw [← h1, ← h2]; ring
      by_cases hPos2 : 0 < pv.2
      · have hMem : pv ∈ paperBand1DirFinset R0 := by
          unfold paperBand1DirFinset
          have hA1 : pv.1.natAbs ≤ R0 := le_trans (le_max_left _ _) hRInfLe
          have hA2 : pv.2.natAbs ≤ R0 := le_trans (le_max_right _ _) hRInfLe
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
            Or.inr ⟨hPr, hRInfGe1, hRInfLe, hPos2, hpv1⟩⟩
        exact ⟨⟨pv, hMem⟩, hDetMem ⟨pv, hMem⟩ hDetPv⟩
      · set qv : ℤ × ℤ := (-pv.1, -pv.2)
        have hQPr : IsPrimitiveVec qv := by
          unfold IsPrimitiveVec at hPr ⊢; dsimp [qv]; simpa [Int.natAbs_neg] using hPr
        have hQRInf : rInfVec qv = rInfVec pv := by unfold rInfVec; dsimp [qv]; simp [Int.natAbs_neg]
        have hQPos2 : 0 < qv.2 := by dsimp [qv]; omega
        have hQNe1 : qv.1 ≠ 0 := by dsimp [qv]; omega
        have hMem : qv ∈ paperBand1DirFinset R0 := by
          unfold paperBand1DirFinset
          have hA1 : qv.1.natAbs ≤ R0 := le_trans (le_max_left _ _) (hQRInf ▸ hRInfLe)
          have hA2 : qv.2.natAbs ≤ R0 := le_trans (le_max_right _ _) (hQRInf ▸ hRInfLe)
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
            Or.inr ⟨hQPr, hQRInf ▸ hRInfGe1, hQRInf ▸ hRInfLe, hQPos2, hQNe1⟩⟩
        exact ⟨⟨qv, hMem⟩, hDetMem ⟨qv, hMem⟩ (by dsimp [qv]; linarith)⟩

lemma paperBand1DirIdx_ne_zero {R0 : ℕ} (d : PaperBand1DirIdx R0) : d.1 ≠ (0, 0) := by
  intro h0
  have hDir := (Finset.mem_filter.mp d.2).2
  rw [h0] at hDir
  rcases hDir with ⟨_, h1 | h2⟩ | ⟨_, _, _, hPos, _⟩
  · cases h1
  · cases h2
  · simp at hPos


end NoThreeInLine.Closure
