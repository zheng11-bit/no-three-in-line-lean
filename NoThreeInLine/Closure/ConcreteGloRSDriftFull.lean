import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloRSDriftAssembly

/-!
# Concrete `I_glo` Full Linear-Reference Increments & 1-Step Normalized Drifts (`ConcreteGloRSDriftFull`)

Builds on `ConcreteGloRSDriftAssembly` to provide, with **ZERO `sorry`, ZERO `native_decide`,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Polymorphic Weighted-Sum Normalized Factor Helpers**:
   - `weightedSum_egloNormFactor_abs_le` (in `L¹` over `σ`, ZERO `2^D` loss!);
   - `weightedSum_egloNormFactor_step_diff_le` (disjoint micro-cell union, ZERO `1/qSl` loss!);
   - `weightedSum_egloNormFactor_condExp_abs_diff_le`.
2. **Normalized Increment (`B_norm`) & Conditional-`L¹` (`A_step`) Bounds for `TRHat`, `TSClean`, `TSHat`**:
   - `egloTRHat_norm_step_diff_le`, `egloTRHat_norm_condExp_abs_diff_le`;
   - `egloTSClean_norm_step_diff_le`, `egloTSClean_norm_condExp_abs_diff_le`;
   - `egloTSHat_norm_step_diff_le`, `egloTSHat_norm_condExp_abs_diff_le`.
3. **Assembled 1-Step Normalized Drift Bounds (`hStepDrift`)**:
   - `weightedSum_egloWeightedDelta_norm_oneStep_drift`;
   - `egloR_stepDrift_le`, `egloRHat_stepDrift_le`, `egloS_stepDrift_le`, `egloSHat_stepDrift_le`.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Polymorphic Weighted-Sum Normalized Factor Helpers -/

private lemma df_condExp_finset_sum {Ω ι : Type*} [Fintype Ω] (μ : FinProbSpace Ω)
    (ℱ : FinFiltration Ω) (k : ℕ) (s : Finset ι) (f : ι → Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ k (fun ω' => ∑ i ∈ s, f i ω') ω = ∑ i ∈ s, μ.condExp ℱ k (f i) ω := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    unfold FinProbSpace.condExp; split_ifs <;> simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    rw [μ.condExp_add ℱ k, ih]

private lemma df_mul_le_one {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := (mul_le_mul ha1 hb1 hb0 zero_le_one).trans (le_of_eq (one_mul 1))

private lemma df_inv_qDen_step_diff_le {q0 q1 x0 x1 : ℝ} (hq0 : 0 < q0) (hq1 : 0 < q1) :
    |(1 / q1) * (x1 - x0)| ≤ |x1 / q1 - x0 / q0| + |q0 / q1 - 1| * |x0 / q0| := by
  have hId : (1 / q1) * (x1 - x0) = (x1 / q1 - x0 / q0) - (q0 / q1 - 1) * (x0 / q0) := by
    field_simp [hq0.ne', hq1.ne']; ring
  rw [hId]
  calc _ ≤ |x1 / q1 - x0 / q0| + |(q0 / q1 - 1) * (x0 / q0)| := abs_sub _ _
    _ = _ := by rw [abs_mul]

private lemma df_abs_mul_step_diff_le {f0 f1 g0 g1 : ℝ} :
    |f1 * g1 - f0 * g0| ≤ |f1| * |g1 - g0| + |f1 - f0| * |g0| := by
  have hId : f1 * g1 - f0 * g0 = f1 * (g1 - g0) + (f1 - f0) * g0 := by ring
  rw [hId]
  calc _ ≤ |f1 * (g1 - g0)| + |(f1 - f0) * g0| := abs_add_le _ _
    _ = |f1| * |g1 - g0| + |f1 - f0| * |g0| := by rw [abs_mul, abs_mul]

private lemma df_prod2_sig_step_diff_le {a0 a1 b0 b1 varB : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : a0 ≤ 1) (hb0 : 0 ≤ b1) (hb1 : b1 ≤ 1)
    (hVa : |a1 - a0| ≤ varB) (hVb : |b1 - b0| ≤ varB) :
    |a1 * b1 - a0 * b0| ≤ 2 * varB := by
  have hV0 : 0 ≤ varB := le_trans (abs_nonneg _) hVa
  have hId : a1 * b1 - a0 * b0 = (a1 - a0) * b1 + a0 * (b1 - b0) := by ring
  rw [hId]
  calc _ ≤ |(a1 - a0) * b1| + |a0 * (b1 - b0)| := abs_add_le _ _
    _ = |a1 - a0| * b1 + a0 * |b1 - b0| := by rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg ha0]
    _ ≤ varB * 1 + 1 * varB := add_le_add (mul_le_mul hVa hb1 hb0 hV0) (mul_le_mul ha1 hVb (abs_nonneg _) zero_le_one)
    _ = 2 * varB := by ring

/-- Exact `L¹` (over `σ`) and pointwise bound for a weighted sum of normalized factors `U_i(k, st, σ)`. -/
lemma weightedSum_egloNormFactor_sum_abs_le {n k R0 M_dir RB2 : ℕ} {ι : Type*} [Fintype ι]
    (hn : 0 < n) (C0 uMax eta1 : ℝ)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1) (subBase : Bool)
    (c : PaperRefinedCell R0) (w : ι → ℝ) (A : ι → Finset (Fin n × Fin n))
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    {W_cap : ℝ}
    (hWtot : (∑ i : ι, |w i| * ((A i).card : ℝ)) ≤ W_cap)
    (hOpen : (∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) :
    let qSl : ℝ := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
    let U : ι → Band1StateSig R0 → ℝ := fun i σ =>
      weightedStateOpenCount wt st (A i) σ / qSl -
      (if subBase then ((A i).card : ℝ) * band1SigProbStep M_dir n k c σ else 0)
    (∑ σ : Band1StateSig R0, |∑ i : ι, w i * U i σ|) ≤ 3 * W_cap := by
  intro qSl U
  have hQPos : 0 < qSl := Real.exp_pos _
  have hEach : ∀ i : ι, (∑ σ : Band1StateSig R0, |U i σ|) ≤
      ((st.openSet ∩ A i).card : ℝ) / qSl + ((A i).card : ℝ) := fun i => by
    have h1 : (∑ σ : Band1StateSig R0, |weightedStateOpenCount wt st (A i) σ / qSl|) ≤
        ((st.openSet ∩ A i).card : ℝ) / qSl := by
      have hW : ∀ σ, |weightedStateOpenCount wt st (A i) σ| ≤ ((stateLabeledOpenSet st (A i) σ).card : ℝ) := fun σ => by
        unfold weightedStateOpenCount
        calc _ ≤ ∑ _u ∈ stateLabeledOpenSet st (A i) σ, (1 : ℝ) :=
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun u _ => hwt u)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      calc ∑ σ, |weightedStateOpenCount wt st (A i) σ / qSl|
          = (∑ σ, |weightedStateOpenCount wt st (A i) σ|) / qSl := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ => by rw [abs_div, abs_of_pos hQPos]
        _ ≤ (∑ σ, ((stateLabeledOpenSet st (A i) σ).card : ℝ)) / qSl :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => hW σ) hQPos.le
        _ = ((st.openSet ∩ A i).card : ℝ) / qSl := by
            congr 1; exact_mod_cast sum_stateLabeledOpenSet_card st (A i)
    have h2 : (∑ σ : Band1StateSig R0,
        |if subBase then ((A i).card : ℝ) * band1SigProbStep M_dir n k c σ else 0|) ≤ ((A i).card : ℝ) := by
      cases subBase
      · simp
      · simp only [↓reduceIte]
        calc ∑ σ, |((A i).card : ℝ) * band1SigProbStep M_dir n k c σ|
            = ((A i).card : ℝ) * ∑ σ, band1SigProbStep M_dir n k c σ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by
                rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (band1SigProbStep_bounds c σ).1)]
          _ ≤ ((A i).card : ℝ) * 1 := mul_le_mul_of_nonneg_left (sum_band1SigProbStep_le_one c) (Nat.cast_nonneg _)
          _ = ((A i).card : ℝ) := mul_one _
    calc ∑ σ, |U i σ|
        ≤ ∑ σ, (|weightedStateOpenCount wt st (A i) σ / qSl| +
            |if subBase then ((A i).card : ℝ) * band1SigProbStep M_dir n k c σ else 0|) :=
          Finset.sum_le_sum fun σ _ => abs_sub _ _
      _ = (∑ σ, |weightedStateOpenCount wt st (A i) σ / qSl|) +
          (∑ σ, |if subBase then ((A i).card : ℝ) * band1SigProbStep M_dir n k c σ else 0|) := Finset.sum_add_distrib
      _ ≤ _ := add_le_add h1 h2
  have hOpenDiv : (∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) / qSl ≤ 2 * W_cap :=
    (div_le_iff₀ hQPos).mpr hOpen
  calc ∑ σ : Band1StateSig R0, |∑ i : ι, w i * U i σ|
      ≤ ∑ σ : Band1StateSig R0, ∑ i : ι, |w i| * |U i σ| :=
        Finset.sum_le_sum fun σ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun i _ => by rw [abs_mul])
    _ = ∑ i : ι, |w i| * ∑ σ : Band1StateSig R0, |U i σ| := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i : ι, |w i| * (((st.openSet ∩ A i).card : ℝ) / qSl + ((A i).card : ℝ)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hEach i) (abs_nonneg _)
    _ = (∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) / qSl + ∑ i : ι, |w i| * ((A i).card : ℝ) := by
        rw [Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 2 * W_cap + W_cap := add_le_add hOpenDiv hWtot
    _ = 3 * W_cap := by ring

lemma weightedSum_egloNormFactor_abs_le {n k R0 M_dir RB2 : ℕ} {ι : Type*} [Fintype ι]
    (hn : 0 < n) (C0 uMax eta1 : ℝ)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1) (subBase : Bool)
    (c : PaperRefinedCell R0) (w : ι → ℝ) (A : ι → Finset (Fin n × Fin n))
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    {W_cap : ℝ}
    (hWtot : (∑ i : ι, |w i| * ((A i).card : ℝ)) ≤ W_cap)
    (hOpen : (∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c)
    (σ : Band1StateSig R0) :
    let qSl : ℝ := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
    let U : ι → ℝ := fun i =>
      weightedStateOpenCount wt st (A i) σ / qSl -
      (if subBase then ((A i).card : ℝ) * band1SigProbStep M_dir n k c σ else 0)
    |∑ i : ι, w i * U i| ≤ 3 * W_cap := by
  have hS := weightedSum_egloNormFactor_sum_abs_le hn C0 uMax eta1 wt hwt subBase c w A st hWtot hOpen
  exact le_trans (Finset.single_le_sum (f := fun τ : Band1StateSig R0 => |∑ i : ι, w i *
    (weightedStateOpenCount wt st (A i) τ /
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c -
     (if subBase then ((A i).card : ℝ) * band1SigProbStep M_dir n k c τ else 0))|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)) hS

/-- Polymorphic weighted-sum affected-set step-difference bound (disjoint subsets `A i ⊆ C`). -/
lemma weightedSum_egloNormFactor_step_diff_le {n k R0 M_dir RB2 : ℕ} {ι : Type*} [Fintype ι]
    (hn3 : 3 ≤ n) {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1) (subBase : Bool)
    (c : PaperRefinedCell R0) (C : Finset (Fin n × Fin n))
    (w : ι → ℝ) (A : ι → Finset (Fin n × Fin n))
    (hDisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint A)
    (hSub : ∀ i : ι, A i ⊆ C)
    (st st' : FullProcessState n (PaperBand1LineIdx n R0)) (hSubOpen : st'.openSet ⊆ st.openSet)
    {W_cap B_aff T_max Δ_max varB : ℝ}
    (hTmax0 : 0 ≤ T_max) (hΔ1 : Δ_max ≤ 1)
    (hwLe : ∀ i : ι, |w i| ≤ T_max)
    (hAffC : ((cellAffectedSet st st' C).card : ℝ) /
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c ≤ B_aff)
    (hWtot : (∑ i : ι, |w i| * ((A i).card : ℝ)) ≤ W_cap)
    (hOpen : (∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c)
    (hΔLe :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (σ : Band1StateSig R0)
    (hVar : |band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ| ≤ varB) :
    let hn : 0 < n := by omega
    let qSl : ℕ → ℝ := fun t => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let U : ι → ℕ → FullProcessState n (PaperBand1LineIdx n R0) → ℝ := fun i t s =>
      weightedStateOpenCount wt s (A i) σ / qSl t -
      (if subBase then ((A i).card : ℝ) * band1SigProbStep M_dir n t c σ else 0)
    |(∑ i : ι, w i * U i (k + 1) st') - (∑ i : ι, w i * U i k st)| ≤
      T_max * B_aff + (4 * Δ_max + varB) * W_cap := by
  intro hn qSl U
  have hQPos : ∀ t, 0 < qSl t := fun _ => Real.exp_pos _
  have hRat := concreteQSlHatGen_step_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c (le_trans hΔLe hΔ1)
  dsimp only at hRat
  have hΔ0 : 0 ≤ Δ_max := le_trans hRat.1 hΔLe
  have hVar0 : 0 ≤ varB := le_trans (abs_nonneg _) hVar
  have hAffSum : (∑ i : ι, ((cellAffectedSet st st' (A i)).card : ℝ)) ≤ ((cellAffectedSet st st' C).card : ℝ) := by
    have hD : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint (fun i => cellAffectedSet st st' (A i)) :=
      fun a ha b hb hne => by
        rw [Function.onFun, Finset.disjoint_left]; intro u hua hub
        exact Finset.disjoint_left.mp (hDisj ha hb hne)
          (Finset.mem_inter.mp (Finset.mem_filter.mp hua).1).2
          (Finset.mem_inter.mp (Finset.mem_filter.mp hub).1).2
    have hBiSub : (Finset.univ : Finset ι).biUnion (fun i => cellAffectedSet st st' (A i)) ⊆
        cellAffectedSet st st' C := by
      intro u hu; rcases Finset.mem_biUnion.mp hu with ⟨i, _, hui⟩
      exact cellAffectedSet_mono st st' (hSub i) hui
    have hNat : ∑ i : ι, (cellAffectedSet st st' (A i)).card ≤ (cellAffectedSet st st' C).card := by
      rw [← Finset.card_biUnion hD]; exact Finset.card_le_card hBiSub
    exact_mod_cast hNat
  have hEach : ∀ i : ι,
      |w i * U i (k + 1) st' - w i * U i k st| ≤
      T_max * (((cellAffectedSet st st' (A i)).card : ℝ) / qSl (k + 1)) +
      (2 * Δ_max) * ((|w i| * ((st.openSet ∩ A i).card : ℝ)) / qSl k) +
      varB * (|w i| * ((A i).card : ℝ)) := fun i => by
    rw [← mul_sub, abs_mul]
    have hF := egloNormFactor_step_diff_le hn3 hC0 huMax heta1 wt hwt subBase c (A i) st st' hSubOpen hΔLe hΔ1 σ hVar
    dsimp only at hF
    have hIf : (if subBase then ((A i).card : ℝ) * varB else 0) ≤ ((A i).card : ℝ) * varB := by
      cases subBase <;> simp [mul_nonneg (Nat.cast_nonneg (α := ℝ) _) hVar0]
    have hStep : |U i (k + 1) st' - U i k st| ≤
        ((cellAffectedSet st st' (A i)).card : ℝ) / qSl (k + 1) +
        (2 * Δ_max) * (((st.openSet ∩ A i).card : ℝ) / qSl k) + varB * ((A i).card : ℝ) := by linarith
    calc |w i| * |U i (k + 1) st' - U i k st|
        ≤ |w i| * (((cellAffectedSet st st' (A i)).card : ℝ) / qSl (k + 1) +
            (2 * Δ_max) * (((st.openSet ∩ A i).card : ℝ) / qSl k) + varB * ((A i).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hStep (abs_nonneg _)
      _ = |w i| * (((cellAffectedSet st st' (A i)).card : ℝ) / qSl (k + 1)) +
          (2 * Δ_max) * ((|w i| * ((st.openSet ∩ A i).card : ℝ)) / qSl k) +
          varB * (|w i| * ((A i).card : ℝ)) := by ring
      _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hwLe i) (div_nonneg (Nat.cast_nonneg _) (hQPos (k + 1)).le)) le_rfl) le_rfl
  have hOpenDiv : (∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) / qSl k ≤ 2 * W_cap :=
    (div_le_iff₀ (hQPos k)).mpr hOpen
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i : ι, _ := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => hEach i)
    _ = T_max * ((∑ i : ι, ((cellAffectedSet st st' (A i)).card : ℝ)) / qSl (k + 1)) +
        (2 * Δ_max) * ((∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) / qSl k) +
        varB * ∑ i : ι, |w i| * ((A i).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_div, Finset.sum_div]
    _ ≤ T_max * B_aff + (2 * Δ_max) * (2 * W_cap) + varB * W_cap :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (le_trans (div_le_div_of_nonneg_right hAffSum (hQPos (k + 1)).le) hAffC) hTmax0)
          (mul_le_mul_of_nonneg_left hOpenDiv (by linarith)))
          (mul_le_mul_of_nonneg_left hWtot hVar0)
    _ = _ := by ring

/-- Polymorphic weighted-sum conditional-`L¹` step-difference bound. -/
lemma weightedSum_egloNormFactor_condExp_abs_diff_le {n N k R0 M_dir RB2 : ℕ} {ι : Type*} [Fintype ι]
    (hn3 : 3 ≤ n) (hR0 : 0 < R0) (hR0RB2 : R0 ≤ RB2) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1) (subBase : Bool)
    (c : PaperRefinedCell R0) (w : ι → ℝ) (A : ι → Finset (Fin n × Fin n))
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0, ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {W_cap R1_max H_sl_max P_thin_max Δ_max varB : ℝ}
    (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPtNN : 0 ≤ P_thin_max) (hΔ1 : Δ_max ≤ 1)
    (hR1 : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1_max)
    (hSl : ∀ i : ι, ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ A i,
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st u + band3DelProb spec k st u ≤ H_sl_max ∧
      pThinOfState spec k st u ≤ P_thin_max)
    (hWtot : (∑ i : ι, |w i| * ((A i).card : ℝ)) ≤ W_cap)
    (hOpen : (∑ i : ι, |w i| * (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ A i).card : ℝ)) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c)
    (hΔLe :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (σ : Band1StateSig R0)
    (hVar : |band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ| ≤ varB) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let qSl : ℕ → ℝ := fun t => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let U : ι → ℕ → FullProcessState n (PaperBand1LineIdx n R0) → ℝ := fun i t s =>
      weightedStateOpenCount wt s (A i) σ / qSl t -
      (if subBase then ((A i).card : ℝ) * band1SigProbStep M_dir n t c σ else 0)
    μ.condExp ℱ k (fun ω' =>
      |(∑ i : ι, w i * U i (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) - (∑ i : ι, w i * U i k st)|) ω ≤
      (6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) * W_cap := by
  intro hn spec μ ℱ st qSl U
  have hQPos : ∀ t, 0 < qSl t := fun _ => Real.exp_pos _
  have hRat := concreteQSlHatGen_step_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c (le_trans hΔLe hΔ1)
  dsimp only at hRat
  have hΔ0 : 0 ≤ Δ_max := le_trans hRat.1 hΔLe
  have hVar0 : 0 ≤ varB := le_trans (abs_nonneg _) hVar
  have hRate0 : 0 ≤ (Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max := by positivity
  have hRat3 : qSl k / qSl (k + 1) ≤ 3 := by linarith [hRat.2.2.2.2.2, hΔLe, hΔ1]
  have hPt : ∀ ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0),
      |(∑ i : ι, w i * U i (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) - (∑ i : ι, w i * U i k st)| ≤
        ∑ i : ι, |w i| * |U i (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) - U i k st| := fun ω' => by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul]
  have hMono := μ.condExp_mono ℱ k hPt ω
  rw [df_condExp_finset_sum] at hMono
  have hOpenDiv : (∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) / qSl k ≤ 2 * W_cap :=
    (div_le_iff₀ (hQPos k)).mpr hOpen
  refine le_trans hMono ?_
  calc ∑ i : ι, μ.condExp ℱ k (fun ω' => |w i| * |U i (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) - U i k st|) ω
      ≤ ∑ i : ι, ((3 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 2 * Δ_max) *
            ((|w i| * ((st.openSet ∩ A i).card : ℝ)) / qSl k) +
          varB * (|w i| * ((A i).card : ℝ))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [μ.condExp_const_mul ℱ k]
        have hF := egloNormFactor_condExp_abs_diff_le hn3 hR0 hR0RB2 hk hC0 huMax heta1 wt hwt subBase
          c (A i) ω hProb hNotAb hNonempty hSlackAll hR1 (hSl i) hΔLe hΔ1 σ hVar
        dsimp only at hF
        have hOn : ((st.openSet ∩ A i).card : ℝ) / qSl (k + 1) ≤ 3 * (((st.openSet ∩ A i).card : ℝ) / qSl k) := by
          have hEq : ((st.openSet ∩ A i).card : ℝ) / qSl (k + 1) =
              (((st.openSet ∩ A i).card : ℝ) / qSl k) * (qSl k / qSl (k + 1)) := by
            rw [div_mul_div_comm, mul_comm (qSl k) (qSl (k + 1)), mul_div_mul_right _ _ (hQPos k).ne']
          rw [hEq]
          have := mul_le_mul_of_nonneg_left hRat3 (div_nonneg (Nat.cast_nonneg ((st.openSet ∩ A i).card)) (hQPos k).le)
          linarith
        have hIf : (if subBase then ((A i).card : ℝ) * varB else 0) ≤ ((A i).card : ℝ) * varB := by
          cases subBase <;> simp [mul_nonneg (Nat.cast_nonneg (α := ℝ) _) hVar0]
        have hIn : μ.condExp ℱ k (fun ω' => |U i (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) - U i k st|) ω ≤
            (3 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 2 * Δ_max) *
              (((st.openSet ∩ A i).card : ℝ) / qSl k) + varB * ((A i).card : ℝ) := by
          have t1 := mul_le_mul_of_nonneg_left hOn hRate0
          linarith
        calc _ ≤ |w i| * ((3 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 2 * Δ_max) *
                (((st.openSet ∩ A i).card : ℝ) / qSl k) + varB * ((A i).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hIn (abs_nonneg _)
          _ = _ := by ring
    _ = (3 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 2 * Δ_max) *
          ((∑ i : ι, |w i| * ((st.openSet ∩ A i).card : ℝ)) / qSl k) +
        varB * ∑ i : ι, |w i| * ((A i).card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_div]
    _ ≤ (3 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 2 * Δ_max) * (2 * W_cap) +
        varB * W_cap :=
        add_le_add (mul_le_mul_of_nonneg_left hOpenDiv (by linarith)) (mul_le_mul_of_nonneg_left hWtot hVar0)
    _ = _ := by ring

/-! ### 2. Normalized Increment (`B_norm`) & Conditional-`L¹` (`A_step`) Bounds for `TRHat`, `TSClean`, `TSHat` -/

private lemma microSubCellPts_pairwiseDisjoint {n R0 M_dir m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (c : PaperRefinedCell R0) :
    ((Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).PairwiseDisjoint
      (fun ij => microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) := fun a _ b _ hNe => by
  apply microSubCellPts_disjoint hn R0 M_dir hm
  intro hEq; exact hNe (Prod.ext (congrArg MicroSubCell.ix hEq) (congrArg MicroSubCell.iy hEq))

/-- **EXACT `TRHat` NORMALIZED AFFECTED-SET INCREMENT BOUND (`B_norm` FOR `R̂_k`)**! -/
lemma egloTRHat_norm_step_diff_le {n k R0 M_dir RB2 D₀ m : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (st st' : FullProcessState n (PaperBand1LineIdx n R0)) (hSubOpen : st'.openSet ⊆ st.openSet)
    {W_cap B_aff T_max Δ_max varB : ℝ}
    (hTmax0 : 0 ≤ T_max) (hΔ1 : 3 * Δ_max ≤ 1)
    (hAff1 : ((cellAffectedSet st st' (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁)).card : ℝ) /
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c₁ ≤ B_aff)
    (hAff2 : ((cellAffectedSet st st' (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂)).card : ℝ) /
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ ≤ B_aff)
    (hAff3 : ((cellAffectedSet st st' (paperRefinedCellPts (by omega : 0 < n) R0 M_dir B₃.cell)).card : ℝ) /
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell ≤ B_aff)
    (hB0Le : egloBTrip (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ W_cap)
    (hOpenWt3 : egloT3 (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ *
      ((st.openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃).card : ℝ) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpenWt2 : (∑ ij : Fin m × Fin m,
      egloT2 (by omega : 0 < n) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((st.openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOpenWt1 : (∑ ij : Fin m × Fin m,
      egloT1 (by omega : 0 < n) R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        ((st.openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₁)
    (hT3Le : egloT3 (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ T_max)
    (hT2Le : ∀ ij : Fin m × Fin m, egloT2 (by omega : 0 < n) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ ≤ T_max)
    (hT1Le : ∀ ij : Fin m × Fin m, egloT1 (by omega : 0 < n) R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ ≤ T_max)
    (hΔLe : ∀ c ∈ ({c₁, c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (σ₁ σ₂ σ₃ : Band1StateSig R0) (a : NonTrivCharIdx D₀) (isIm : Bool)
    (hVar1 : |band1SigProbStep M_dir n (k + 1) c₁ σ₁ - band1SigProbStep M_dir n k c₁ σ₁| ≤ varB)
    (hVar2 : |band1SigProbStep M_dir n (k + 1) c₂ σ₂ - band1SigProbStep M_dir n k c₂ σ₂| ≤ varB)
    (hVar3 : |band1SigProbStep M_dir n (k + 1) B₃.cell σ₃ - band1SigProbStep M_dir n k B₃.cell σ₃| ≤ varB) :
    let hn : 0 < n := by omega
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₁ * qSl t c₂ * qSl t B₃.cell
    |(1 / qDen (k + 1)) *
      (egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (k + 1) st' c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm -
       egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm)| ≤
      3 * T_max * B_aff + (66 * Δ_max + 21 * varB) * W_cap := by
  intro hn qSl qDen
  have hQPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
  have hQDenPos : ∀ t, 0 < qDen t := fun t => mul_pos (mul_pos (hQPos t c₁) (hQPos t c₂)) (hQPos t B₃.cell)
  have hB0 : 0 ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hΔSum1 :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₁ -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁) * Real.log (n : ℝ) +
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) * Real.log (n : ℝ) +
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell) * Real.log (n : ℝ) ≤ 1 := by
    linarith [hΔLe c₁ (by simp), hΔLe c₂ (by simp), hΔLe B₃.cell (by simp), hΔ1]
  have hRat3 := concreteQSlHatGen_prod3_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c₁ c₂ B₃.cell hΔSum1
  dsimp only at hRat3
  have hΔ0 : 0 ≤ Δ_max := by linarith [hRat3.1, hΔLe c₁ (by simp), hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
  have hΔEach1 : Δ_max ≤ 1 := by linarith
  have hVar0 : 0 ≤ varB := le_trans (abs_nonneg _) hVar1
  let wt : (Fin n × Fin n) → ℝ := egloCharWeight D₀ a isIm
  have hwt : ∀ v, |wt v| ≤ 1 := egloCharWeight_abs_le_one D₀ a isIm
  let b1 := fun t => band1SigProbStep M_dir n t c₁ σ₁
  let b2 := fun t => band1SigProbStep M_dir n t c₂ σ₂
  let b3 := fun t => band1SigProbStep M_dir n t B₃.cell σ₃
  have hb1 : ∀ t, 0 ≤ b1 t ∧ b1 t ≤ 1 := fun _ => band1SigProbStep_bounds c₁ σ₁
  have hb2 : ∀ t, 0 ≤ b2 t ∧ b2 t ≤ 1 := fun _ => band1SigProbStep_bounds c₂ σ₂
  have hb3 : ∀ t, 0 ≤ b3 t ∧ b3 t ≤ 1 := fun _ => band1SigProbStep_bounds B₃.cell σ₃
  let U : (c : PaperRefinedCell R0) → (A : Finset (Fin n × Fin n)) → (σ : Band1StateSig R0) →
      ℕ → FullProcessState n (PaperBand1LineIdx n R0) → ℝ := fun c A σ t s =>
    weightedStateOpenCount wt s A σ / qSl t c - (if false then (A.card : ℝ) * band1SigProbStep M_dir n t c σ else 0)
  have hU3Sum : ∀ t s,
      (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ t s) =
      egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (egloQHat hn R0 M_dir hm D₀ s B₃ σ₃ a isIm / qSl t B₃.cell) := fun t s => by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, U, Bool.false_eq_true, ↓reduceIte, sub_zero]
    rfl
  have hNormEq : ∀ t s,
      egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 t s c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm / qDen t =
      (b1 t * b2 t) * (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ t s) +
      (b1 t * b3 t) * (∑ ij : Fin m × Fin m,
        egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ t s) +
      (b2 t * b3 t) * (∑ ij : Fin m × Fin m,
        egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ t s) := by
    intro t s
    rw [hU3Sum]
    unfold egloTRHat; dsimp only [qDen, qSl, b1, b2, b3, U, wt]
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c₁
    set q2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c₂
    set q3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t B₃.cell
    have hq1 : q1 ≠ 0 := (Real.exp_pos _).ne'
    have hq2 : q2 ≠ 0 := (Real.exp_pos _).ne'
    have hq3 : q3 ≠ 0 := (Real.exp_pos _).ne'
    have hS2 : (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          (weightedStateOpenCount (egloCharWeight D₀ a isIm) s (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ / q2)) =
        (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          egloQHat hn R0 M_dir hm D₀ s ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm) / q2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ij _ => by rw [mul_div_assoc]; rfl
    have hS1 : (∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          (weightedStateOpenCount (egloCharWeight D₀ a isIm) s (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ / q1)) =
        (∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          egloQHat hn R0 M_dir hm D₀ s ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm) / q1 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ij _ => by rw [mul_div_assoc]; rfl
    rw [hS2, hS1]; field_simp [hq1, hq2, hq3] <;> ring
  have hT3NN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    unfold egloT3; dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg hB0 (Nat.cast_nonneg _)
  have hW3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) =
      egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]
    exact egloT3_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hW2 : (∑ ij : Fin m × Fin m, |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    rw [← sum_egloT2_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃]
    exact Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_right (abs_egloT2Hat_le_egloT2 hn hm a isIm c₁ _ B₃) (Nat.cast_nonneg _)
  have hW1 : (∑ ij : Fin m × Fin m, |egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    rw [← sum_egloT1_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃]
    exact Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_right (abs_egloT1Hat_le_egloT1 hn hm a isIm _ c₂ B₃) (Nat.cast_nonneg _)
  have hW3Cap : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ W_cap := hW3.le.trans hB0Le
  have hW2Cap : (∑ ij : Fin m × Fin m, |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ W_cap := hW2.trans hB0Le
  have hW1Cap : (∑ ij : Fin m × Fin m, |egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤ W_cap := hW1.trans hB0Le
  have hO3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ 2 * W_cap * qSl k B₃.cell := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]; exact hOpenWt3
  have hO2 : (∑ ij : Fin m × Fin m, |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ 2 * W_cap * qSl k c₂ :=
    (Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_right (abs_egloT2Hat_le_egloT2 hn hm a isIm c₁ _ B₃) (Nat.cast_nonneg _)).trans hOpenWt2
  have hO1 : (∑ ij : Fin m × Fin m, |egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤ 2 * W_cap * qSl k c₁ :=
    (Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_right (abs_egloT1Hat_le_egloT1 hn hm a isIm _ c₂ B₃) (Nat.cast_nonneg _)).trans hOpenWt1
  have hA3 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 wt hwt false B₃.cell
    (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) (fun _ => microSubCellPts hn R0 M_dir hm B₃) st hW3Cap hO3 σ₃
  have hA2 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 wt hwt false c₂
    (fun ij : Fin m × Fin m => egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) st hW2Cap hO2 σ₂
  have hA1 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 wt hwt false c₁
    (fun ij : Fin m × Fin m => egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) st hW1Cap hO1 σ₁
  have hD3_in := weightedSum_egloNormFactor_step_diff_le hn3 hC0 huMax heta1 wt hwt false B₃.cell
    (paperRefinedCellPts hn R0 M_dir B₃.cell) (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃)
    (fun _ => microSubCellPts hn R0 M_dir hm B₃) (fun _ _ _ _ h => absurd (Subsingleton.elim _ _) h)
    (fun _ => microSubCellPts_subset_cell hn R0 M_dir hm B₃) st st' hSubOpen hTmax0 hΔEach1
    (fun _ => by rw [abs_of_nonneg hT3NN]; exact hT3Le) hAff3 hW3Cap hO3 (hΔLe B₃.cell (by simp)) σ₃ hVar3
  have hD2_in := weightedSum_egloNormFactor_step_diff_le hn3 hC0 huMax heta1 wt hwt false c₂
    (paperRefinedCellPts hn R0 M_dir c₂) (fun ij : Fin m × Fin m => egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) (microSubCellPts_pairwiseDisjoint hn hm c₂)
    (fun ij => microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) st st' hSubOpen hTmax0 hΔEach1
    (fun ij => (abs_egloT2Hat_le_egloT2 hn hm a isIm c₁ _ B₃).trans (hT2Le ij)) hAff2 hW2Cap hO2 (hΔLe c₂ (by simp)) σ₂ hVar2
  have hD1_in := weightedSum_egloNormFactor_step_diff_le hn3 hC0 huMax heta1 wt hwt false c₁
    (paperRefinedCellPts hn R0 M_dir c₁) (fun ij : Fin m × Fin m => egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) (microSubCellPts_pairwiseDisjoint hn hm c₁)
    (fun ij => microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) st st' hSubOpen hTmax0 hΔEach1
    (fun ij => (abs_egloT1Hat_le_egloT1 hn hm a isIm _ c₂ B₃).trans (hT1Le ij)) hAff1 hW1Cap hO1 (hΔLe c₁ (by simp)) σ₁ hVar1
  dsimp only at hA3 hA2 hA1 hD3_in hD2_in hD1_in
  -- Combine via `df_abs_mul_step_diff_le` + `df_inv_qDen_step_diff_le`:
  have hCur : |egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm / qDen k| ≤
      9 * W_cap := by
    rw [hNormEq k st]
    set z3 := (b1 k * b2 k) * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st
    set z2 := (b1 k * b3 k) * ∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st
    set z1 := (b2 k * b3 k) * ∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st
    have p3 : |z3| ≤ 3 * W_cap := by
      dsimp only [z3]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb1 k).1 (hb2 k).1)]
      exact (mul_le_mul (df_mul_le_one (hb1 k).2 (hb2 k).1 (hb2 k).2) hA3 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    have p2 : |z2| ≤ 3 * W_cap := by
      dsimp only [z2]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb1 k).1 (hb3 k).1)]
      exact (mul_le_mul (df_mul_le_one (hb1 k).2 (hb3 k).1 (hb3 k).2) hA2 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    have p1 : |z1| ≤ 3 * W_cap := by
      dsimp only [z1]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb2 k).1 (hb3 k).1)]
      exact (mul_le_mul (df_mul_le_one (hb2 k).2 (hb3 k).1 (hb3 k).2) hA1 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    linarith [abs_add_le (z3 + z2) z1, abs_add_le z3 z2]
  have hStep : |egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (k + 1) st' c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm / qDen (k + 1) -
      egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm / qDen k| ≤
      3 * T_max * B_aff + (12 * Δ_max + 21 * varB) * W_cap := by
    rw [hNormEq (k + 1) st', hNormEq k st]
    have hMulB : ∀ {f0 f1 g0 g1 : ℝ}, |f1| ≤ 1 → |f1 - f0| ≤ 2 * varB → |g0| ≤ 3 * W_cap →
        |g1 - g0| ≤ T_max * B_aff + (4 * Δ_max + varB) * W_cap →
        |f1 * g1 - f0 * g0| ≤ T_max * B_aff + (4 * Δ_max + 7 * varB) * W_cap := by
      intro f0 f1 g0 g1 hf1 hfd hg0 hgd
      have hM := df_abs_mul_step_diff_le (f0 := f0) (f1 := f1) (g0 := g0) (g1 := g1)
      have t1 := (mul_le_mul hf1 hgd (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      have t2 := mul_le_mul hfd hg0 (abs_nonneg _) (by linarith : 0 ≤ 2 * varB)
      linarith
    have d3 := hMulB (by rw [abs_of_nonneg (mul_nonneg (hb1 (k + 1)).1 (hb2 (k + 1)).1)]; exact df_mul_le_one (hb1 (k + 1)).2 (hb2 (k + 1)).1 (hb2 (k + 1)).2)
      (df_prod2_sig_step_diff_le (hb1 k).1 (hb1 k).2 (hb2 (k + 1)).1 (hb2 (k + 1)).2 hVar1 hVar2) hA3 hD3_in
    have d2 := hMulB (by rw [abs_of_nonneg (mul_nonneg (hb1 (k + 1)).1 (hb3 (k + 1)).1)]; exact df_mul_le_one (hb1 (k + 1)).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2)
      (df_prod2_sig_step_diff_le (hb1 k).1 (hb1 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar1 hVar3) hA2 hD2_in
    have d1 := hMulB (by rw [abs_of_nonneg (mul_nonneg (hb2 (k + 1)).1 (hb3 (k + 1)).1)]; exact df_mul_le_one (hb2 (k + 1)).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2)
      (df_prod2_sig_step_diff_le (hb2 k).1 (hb2 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar2 hVar3) hA1 hD1_in
    set X3 := (b1 (k + 1) * b2 (k + 1)) * (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st') -
      (b1 k * b2 k) * (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)
    set X2 := (b1 (k + 1) * b3 (k + 1)) * (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
      (b1 k * b3 k) * (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)
    set X1 := (b2 (k + 1) * b3 (k + 1)) * (∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st') -
      (b2 k * b3 k) * (∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st)
    refine le_trans (b := |(X3 + X2) + X1|) (le_of_eq (congrArg abs (by dsimp only [X3, X2, X1]; ring))) ?_
    linarith [abs_add_le (X3 + X2) X1, abs_add_le X3 X2]
  have hSplit := df_inv_qDen_step_diff_le (hQDenPos k) (hQDenPos (k + 1))
    (x0 := egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm)
    (x1 := egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (k + 1) st' c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm)
  have hRatDiff : |qDen k / qDen (k + 1) - 1| ≤ 6 * Δ_max := by
    rw [abs_of_nonneg (by linarith [hRat3.2.2.2.1])]
    linarith [hRat3.2.2.2.2, hΔLe c₁ (by simp), hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
  have hRem := mul_le_mul hRatDiff hCur (abs_nonneg _) (by linarith : 0 ≤ 6 * Δ_max)
  linarith

/-- **EXACT `TRHat` CONDITIONAL-`L¹` STEP-DIFFERENCE BOUND (`A_step` FOR `R̂_k`)**! -/
lemma egloTRHat_norm_condExp_abs_diff_le {n N k R0 M_dir RB2 D₀ m : ℕ} (hn3 : 3 ≤ n) (hR0 : 0 < R0)
    (hR0RB2 : R0 ≤ RB2) (hm : 0 < m) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0, ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {W_cap R1_max H_sl_max P_thin_max Δ_max varB : ℝ}
    (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPtNN : 0 ≤ P_thin_max) (hΔ1 : 3 * Δ_max ≤ 1)
    (hR1 : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1_max)
    (hSl : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      (u ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁ ∨
       u ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂ ∨
       u ∈ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃) →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st u + band3DelProb spec k st u ≤ H_sl_max ∧
      pThinOfState spec k st u ≤ P_thin_max)
    (hB0Le : egloBTrip (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ W_cap)
    (hOpenWt3 : egloT3 (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ *
      (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃).card : ℝ) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpenWt2 : (∑ ij : Fin m × Fin m,
      egloT2 (by omega : 0 < n) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOpenWt1 : (∑ ij : Fin m × Fin m,
      egloT1 (by omega : 0 < n) R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₁)
    (hΔLe : ∀ c ∈ ({c₁, c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (σ₁ σ₂ σ₃ : Band1StateSig R0) (a : NonTrivCharIdx D₀) (isIm : Bool)
    (hVar1 : |band1SigProbStep M_dir n (k + 1) c₁ σ₁ - band1SigProbStep M_dir n k c₁ σ₁| ≤ varB)
    (hVar2 : |band1SigProbStep M_dir n (k + 1) c₂ σ₂ - band1SigProbStep M_dir n k c₂ σ₂| ≤ varB)
    (hVar3 : |band1SigProbStep M_dir n (k + 1) B₃.cell σ₃ - band1SigProbStep M_dir n k B₃.cell σ₃| ≤ varB) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₁ * qSl t c₂ * qSl t B₃.cell
    μ.condExp ℱ k (fun ω' =>
      |(1 / qDen (k + 1)) *
        (egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm -
         egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm)|) ω ≤
      (18 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) +
       66 * Δ_max + 21 * varB) * W_cap := by
  intro hn spec μ ℱ st qSl qDen
  have hFib : μ.fiberProb ℱ k ω ≠ 0 := by
    have hLe : μ.prob ω ≤ μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      have hT : μ.prob ω = if ℱ.hist k ω = ℱ.hist k ω then μ.prob ω else 0 := by simp
      rw [hT]; exact Finset.single_le_sum (f := fun ω' => if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
    linarith
  have hQPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
  have hQDenPos : ∀ t, 0 < qDen t := fun t => mul_pos (mul_pos (hQPos t c₁) (hQPos t c₂)) (hQPos t B₃.cell)
  have hB0 : 0 ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hΔSum1 :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₁ -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁) * Real.log (n : ℝ) +
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) * Real.log (n : ℝ) +
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell) * Real.log (n : ℝ) ≤ 1 := by
    linarith [hΔLe c₁ (by simp), hΔLe c₂ (by simp), hΔLe B₃.cell (by simp), hΔ1]
  have hRat3 := concreteQSlHatGen_prod3_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c₁ c₂ B₃.cell hΔSum1
  dsimp only at hRat3
  have hΔ0 : 0 ≤ Δ_max := by linarith [hRat3.1, hΔLe c₁ (by simp), hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
  have hΔEach1 : Δ_max ≤ 1 := by linarith
  have hVar0 : 0 ≤ varB := le_trans (abs_nonneg _) hVar1
  have hRate0 : 0 ≤ (Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max := by positivity
  let wt : (Fin n × Fin n) → ℝ := egloCharWeight D₀ a isIm
  have hwt : ∀ v, |wt v| ≤ 1 := egloCharWeight_abs_le_one D₀ a isIm
  let b1 := fun t => band1SigProbStep M_dir n t c₁ σ₁
  let b2 := fun t => band1SigProbStep M_dir n t c₂ σ₂
  let b3 := fun t => band1SigProbStep M_dir n t B₃.cell σ₃
  have hb1 : ∀ t, 0 ≤ b1 t ∧ b1 t ≤ 1 := fun _ => band1SigProbStep_bounds c₁ σ₁
  have hb2 : ∀ t, 0 ≤ b2 t ∧ b2 t ≤ 1 := fun _ => band1SigProbStep_bounds c₂ σ₂
  have hb3 : ∀ t, 0 ≤ b3 t ∧ b3 t ≤ 1 := fun _ => band1SigProbStep_bounds B₃.cell σ₃
  let U : (c : PaperRefinedCell R0) → (A : Finset (Fin n × Fin n)) → (σ : Band1StateSig R0) →
      ℕ → FullProcessState n (PaperBand1LineIdx n R0) → ℝ := fun c A σ t s =>
    weightedStateOpenCount wt s A σ / qSl t c - (if false then (A.card : ℝ) * band1SigProbStep M_dir n t c σ else 0)
  have hU3Sum : ∀ t s,
      (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ t s) =
      egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (egloQHat hn R0 M_dir hm D₀ s B₃ σ₃ a isIm / qSl t B₃.cell) := fun t s => by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, U, Bool.false_eq_true, ↓reduceIte, sub_zero]; rfl
  have hNormEq : ∀ t s,
      egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 t s c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm / qDen t =
      (b1 t * b2 t) * (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ t s) +
      (b1 t * b3 t) * (∑ ij : Fin m × Fin m,
        egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ t s) +
      (b2 t * b3 t) * (∑ ij : Fin m × Fin m,
        egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ t s) := by
    intro t s; rw [hU3Sum]
    unfold egloTRHat; dsimp only [qDen, qSl, b1, b2, b3, U, wt]
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c₁
    set q2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c₂
    set q3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t B₃.cell
    have hq1 : q1 ≠ 0 := (Real.exp_pos _).ne'; have hq2 : q2 ≠ 0 := (Real.exp_pos _).ne'; have hq3 : q3 ≠ 0 := (Real.exp_pos _).ne'
    have hS2 : (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          (weightedStateOpenCount (egloCharWeight D₀ a isIm) s (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ / q2)) =
        (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          egloQHat hn R0 M_dir hm D₀ s ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm) / q2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ij _ => by rw [mul_div_assoc]; rfl
    have hS1 : (∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          (weightedStateOpenCount (egloCharWeight D₀ a isIm) s (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ / q1)) =
        (∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          egloQHat hn R0 M_dir hm D₀ s ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm) / q1 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ij _ => by rw [mul_div_assoc]; rfl
    rw [hS2, hS1]; field_simp [hq1, hq2, hq3] <;> ring
  have hT3NN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    unfold egloT3; dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg hB0 (Nat.cast_nonneg _)
  have hW3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) =
      egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]
    exact egloT3_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hW2 : (∑ ij : Fin m × Fin m, |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    rw [← sum_egloT2_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃]
    exact Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_right (abs_egloT2Hat_le_egloT2 hn hm a isIm c₁ _ B₃) (Nat.cast_nonneg _)
  have hW1 : (∑ ij : Fin m × Fin m, |egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    rw [← sum_egloT1_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃]
    exact Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_right (abs_egloT1Hat_le_egloT1 hn hm a isIm _ c₂ B₃) (Nat.cast_nonneg _)
  have hW3Cap : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ W_cap := hW3.le.trans hB0Le
  have hW2Cap : (∑ ij : Fin m × Fin m, |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ W_cap := hW2.trans hB0Le
  have hW1Cap : (∑ ij : Fin m × Fin m, |egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤ W_cap := hW1.trans hB0Le
  have hO3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ 2 * W_cap * qSl k B₃.cell := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]; exact hOpenWt3
  have hO2 : (∑ ij : Fin m × Fin m, |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ 2 * W_cap * qSl k c₂ :=
    (Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_right (abs_egloT2Hat_le_egloT2 hn hm a isIm c₁ _ B₃) (Nat.cast_nonneg _)).trans hOpenWt2
  have hO1 : (∑ ij : Fin m × Fin m, |egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤ 2 * W_cap * qSl k c₁ :=
    (Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_right (abs_egloT1Hat_le_egloT1 hn hm a isIm _ c₂ B₃) (Nat.cast_nonneg _)).trans hOpenWt1
  have hA3 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 wt hwt false B₃.cell
    (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) (fun _ => microSubCellPts hn R0 M_dir hm B₃) st hW3Cap hO3 σ₃
  have hA2 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 wt hwt false c₂
    (fun ij : Fin m × Fin m => egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) st hW2Cap hO2 σ₂
  have hA1 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 wt hwt false c₁
    (fun ij : Fin m × Fin m => egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) st hW1Cap hO1 σ₁
  dsimp only at hA3 hA2 hA1
  set C_det : ℝ := (54 * Δ_max + 18 * varB) * W_cap
  have hPt : ∀ ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0),
      |(1 / qDen (k + 1)) *
        (egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm -
         egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm)| ≤
      |(∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
       (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)| +
      |(∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
       (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)| +
      |(∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
       (∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st)| +
      C_det := by
    intro ω'; set st' := ω' ⟨k + 1, Nat.succ_lt_succ hk⟩
    have hCur : |egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm / qDen k| ≤
        9 * W_cap := by
      rw [hNormEq k st]
      set z3 := (b1 k * b2 k) * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st
      set z2 := (b1 k * b3 k) * ∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st
      set z1 := (b2 k * b3 k) * ∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st
      have p3 : |z3| ≤ 3 * W_cap := by
        dsimp only [z3]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb1 k).1 (hb2 k).1)]
        exact (mul_le_mul (df_mul_le_one (hb1 k).2 (hb2 k).1 (hb2 k).2) hA3 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      have p2 : |z2| ≤ 3 * W_cap := by
        dsimp only [z2]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb1 k).1 (hb3 k).1)]
        exact (mul_le_mul (df_mul_le_one (hb1 k).2 (hb3 k).1 (hb3 k).2) hA2 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      have p1 : |z1| ≤ 3 * W_cap := by
        dsimp only [z1]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb2 k).1 (hb3 k).1)]
        exact (mul_le_mul (df_mul_le_one (hb2 k).2 (hb3 k).1 (hb3 k).2) hA1 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      linarith [abs_add_le (z3 + z2) z1, abs_add_le z3 z2]
    have hSplit := df_inv_qDen_step_diff_le (hQDenPos k) (hQDenPos (k + 1))
      (x0 := egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm)
      (x1 := egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (k + 1) st' c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm)
    have hRatDiff : |qDen k / qDen (k + 1) - 1| ≤ 6 * Δ_max := by
      rw [abs_of_nonneg (by linarith [hRat3.2.2.2.1])]
      linarith [hRat3.2.2.2.2, hΔLe c₁ (by simp), hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
    have hRem := mul_le_mul hRatDiff hCur (abs_nonneg _) (by linarith : 0 ≤ 6 * Δ_max)
    have hMulB : ∀ {f0 f1 g0 g1 : ℝ}, |f1| ≤ 1 → |f1 - f0| ≤ 2 * varB → |g0| ≤ 3 * W_cap →
        |f1 * g1 - f0 * g0| ≤ |g1 - g0| + 6 * varB * W_cap := by
      intro f0 f1 g0 g1 hf1 hfd hg0
      have hM := df_abs_mul_step_diff_le (f0 := f0) (f1 := f1) (g0 := g0) (g1 := g1)
      have t1 := (mul_le_mul_of_nonneg_right hf1 (abs_nonneg (g1 - g0))).trans (le_of_eq (one_mul _))
      have t2 := mul_le_mul hfd hg0 (abs_nonneg _) (by linarith : 0 ≤ 2 * varB)
      linarith
    have d3 := hMulB (g1 := ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st')
      (by rw [abs_of_nonneg (mul_nonneg (hb1 (k + 1)).1 (hb2 (k + 1)).1)]; exact df_mul_le_one (hb1 (k + 1)).2 (hb2 (k + 1)).1 (hb2 (k + 1)).2)
      (df_prod2_sig_step_diff_le (hb1 k).1 (hb1 k).2 (hb2 (k + 1)).1 (hb2 (k + 1)).2 hVar1 hVar2) hA3
    have d2 := hMulB (g1 := ∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st')
      (by rw [abs_of_nonneg (mul_nonneg (hb1 (k + 1)).1 (hb3 (k + 1)).1)]; exact df_mul_le_one (hb1 (k + 1)).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2)
      (df_prod2_sig_step_diff_le (hb1 k).1 (hb1 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar1 hVar3) hA2
    have d1 := hMulB (g1 := ∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st')
      (by rw [abs_of_nonneg (mul_nonneg (hb2 (k + 1)).1 (hb3 (k + 1)).1)]; exact df_mul_le_one (hb2 (k + 1)).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2)
      (df_prod2_sig_step_diff_le (hb2 k).1 (hb2 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar2 hVar3) hA1
    have hND : |egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (k + 1) st' c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm / qDen (k + 1) -
        egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm / qDen k| ≤
        |(∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st') -
         (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)| +
        |(∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
         (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)| +
        |(∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st') -
         (∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st)| +
        18 * varB * W_cap := by
      rw [hNormEq (k + 1) st', hNormEq k st]
      set X3 := (b1 (k + 1) * b2 (k + 1)) * (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st') -
        (b1 k * b2 k) * (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)
      set X2 := (b1 (k + 1) * b3 (k + 1)) * (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
        (b1 k * b3 k) * (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)
      set X1 := (b2 (k + 1) * b3 (k + 1)) * (∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st') -
        (b2 k * b3 k) * (∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st)
      refine le_trans (b := |(X3 + X2) + X1|) (le_of_eq (congrArg abs (by dsimp only [X3, X2, X1]; ring))) ?_
      linarith [abs_add_le (X3 + X2) X1, abs_add_le X3 X2, d3, d2, d1]
    dsimp only [C_det]; linarith
  have hMono := μ.condExp_mono ℱ k hPt ω
  rw [μ.condExp_add ℱ k, μ.condExp_add ℱ k, μ.condExp_add ℱ k, μ.condExp_const ℱ k C_det ω hFib] at hMono
  have hC3 := weightedSum_egloNormFactor_condExp_abs_diff_le hn3 hR0 hR0RB2 hk hC0 huMax heta1 wt hwt false B₃.cell
    (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) (fun _ => microSubCellPts hn R0 M_dir hm B₃) ω
    hProb hNotAb hNonempty hSlackAll hR1NN hHslNN hPtNN hΔEach1 hR1
    (fun _ u hu => hSl u (Finset.mem_inter.mp hu).1 (Or.inr (Or.inr (Finset.mem_inter.mp hu).2)))
    hW3Cap hO3 (hΔLe B₃.cell (by simp)) σ₃ hVar3
  have hC2 := weightedSum_egloNormFactor_condExp_abs_diff_le hn3 hR0 hR0RB2 hk hC0 huMax heta1 wt hwt false c₂
    (fun ij : Fin m × Fin m => egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) ω hProb hNotAb hNonempty hSlackAll
    hR1NN hHslNN hPtNN hΔEach1 hR1
    (fun ij u hu => hSl u (Finset.mem_inter.mp hu).1 (Or.inr (Or.inl (microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ (Finset.mem_inter.mp hu).2))))
    hW2Cap hO2 (hΔLe c₂ (by simp)) σ₂ hVar2
  have hC1 := weightedSum_egloNormFactor_condExp_abs_diff_le hn3 hR0 hR0RB2 hk hC0 huMax heta1 wt hwt false c₁
    (fun ij : Fin m × Fin m => egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) ω hProb hNotAb hNonempty hSlackAll
    hR1NN hHslNN hPtNN hΔEach1 hR1
    (fun ij u hu => hSl u (Finset.mem_inter.mp hu).1 (Or.inl (microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩ (Finset.mem_inter.mp hu).2)))
    hW1Cap hO1 (hΔLe c₁ (by simp)) σ₁ hVar1
  dsimp only [C_det] at hMono hC3 hC2 hC1; linarith

/-- **EXACT `TSClean` NORMALIZED AFFECTED-SET INCREMENT BOUND (`B_norm` FOR `S_k`)**! -/
lemma egloTSClean_norm_step_diff_le {n N k R0 M_dir RB2 m : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hSubOpen : (ω ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ⊆ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet)
    {W_cap B_aff T_max Δ_max varB M_whTot M_whStep ρ_next_max u_max : ℝ}
    (hTmax0 : 0 ≤ T_max) (hΔ1 : 2 * Δ_max ≤ 1) (hρMax0 : 0 ≤ ρ_next_max) (huMax0 : 0 ≤ u_max)
    (hWhTot : |egloWhRho (N := N) (by omega : 0 < n) R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
      (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃| ≤ M_whTot)
    (hWhStep : |egloWhRho (N := N) (by omega : 0 < n) R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
      (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ -
      egloWhRho (N := N) (by omega : 0 < n) R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
      (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃| ≤ M_whStep)
    (hρNextLe : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n (k + 1) c₁ ≤ ρ_next_max)
    (hU1Le : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₁ ≤ u_max)
    (hAff2 : ((cellAffectedSet (ω ⟨k, Nat.lt_succ_of_le hk.le⟩) (ω ⟨k + 1, Nat.succ_lt_succ hk⟩)
        (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂)).card : ℝ) /
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ ≤ B_aff)
    (hAff3 : ((cellAffectedSet (ω ⟨k, Nat.lt_succ_of_le hk.le⟩) (ω ⟨k + 1, Nat.succ_lt_succ hk⟩)
        (paperRefinedCellPts (by omega : 0 < n) R0 M_dir B₃.cell)).card : ℝ) /
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell ≤ B_aff)
    (hB0Le : egloBTrip (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ W_cap)
    (hOpenWt3 : egloT3 (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ *
      (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃).card : ℝ) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpenWt2 : (∑ ij : Fin m × Fin m,
      egloT2 (by omega : 0 < n) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hT3Le : egloT3 (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ T_max)
    (hT2Le : ∀ ij : Fin m × Fin m, egloT2 (by omega : 0 < n) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ ≤ T_max)
    (hΔLe : ∀ c ∈ ({c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (σ₂ σ₃ : Band1StateSig R0)
    (hVar2 : |band1SigProbStep M_dir n (k + 1) c₂ σ₂ - band1SigProbStep M_dir n k c₂ σ₂| ≤ varB)
    (hVar3 : |band1SigProbStep M_dir n (k + 1) B₃.cell σ₃ - band1SigProbStep M_dir n k B₃.cell σ₃| ≤ varB) :
    let hn : 0 < n := by omega
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₂ * qSl t B₃.cell
    |(1 / qDen (k + 1)) *
      (egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
          (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₂ σ₃ -
       egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
          (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃)| ≤
      M_whStep + (4 * Δ_max + 2 * varB) * M_whTot +
      (ρ_next_max / (n : ℝ)) * (2 * T_max * B_aff + (32 * Δ_max + 8 * varB) * W_cap) +
      (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap) := by
  intro hn qSl qDen
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hQPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
  have hQDenPos : ∀ t, 0 < qDen t := fun t => mul_pos (hQPos t c₂) (hQPos t B₃.cell)
  have hB0 : 0 ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃
  set st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
  set st' := ω ⟨k + 1, Nat.succ_lt_succ hk⟩
  have hΔSum1 :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) * Real.log (n : ℝ) +
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell) * Real.log (n : ℝ) ≤ 1 := by
    linarith [hΔLe c₂ (by simp), hΔLe B₃.cell (by simp), hΔ1]
  have hRat2 := concreteQSlHatGen_prod2_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c₂ B₃.cell hΔSum1
  dsimp only at hRat2
  have hΔ0 : 0 ≤ Δ_max := by linarith [hRat2.1, hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
  have hΔEach1 : Δ_max ≤ 1 := by linarith
  have hVar0 : 0 ≤ varB := le_trans (abs_nonneg _) hVar2
  let ρ1 : ℕ → ℝ := fun t => unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) n t c₁ / (n : ℝ)
  have hρSub : ρ1 (k + 1) - ρ1 k = unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₁ / ((n : ℝ) ^ 2) := unifiedStepCellDensity_step_sub hn c₁
  have hU10 : 0 ≤ unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₁ := unifiedStageCellVelGen_nonneg _ _ _ _ _
  have hρDiff : 0 ≤ ρ1 (k + 1) - ρ1 k ∧ ρ1 (k + 1) - ρ1 k ≤ u_max / ((n : ℝ) ^ 2) := by
    rw [hρSub]; exact ⟨div_nonneg hU10 (sq_nonneg _), div_le_div_of_nonneg_right hU1Le (sq_nonneg _)⟩
  have hρNext0 : 0 ≤ ρ1 (k + 1) := div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ n (k + 1) c₁) hnPos.le
  have hρCur0 : 0 ≤ ρ1 k := div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ n k c₁) hnPos.le
  have hρNextB : ρ1 (k + 1) ≤ ρ_next_max / (n : ℝ) := div_le_div_of_nonneg_right hρNextLe hnPos.le
  have hρCurB : ρ1 k ≤ ρ_next_max / (n : ℝ) := le_trans (by linarith [hρDiff.1]) hρNextB
  let b2 := fun t => band1SigProbStep M_dir n t c₂ σ₂
  let b3 := fun t => band1SigProbStep M_dir n t B₃.cell σ₃
  have hb2 : ∀ t, 0 ≤ b2 t ∧ b2 t ≤ 1 := fun _ => band1SigProbStep_bounds c₂ σ₂
  have hb3 : ∀ t, 0 ≤ b3 t ∧ b3 t ≤ 1 := fun _ => band1SigProbStep_bounds B₃.cell σ₃
  let U : (c : PaperRefinedCell R0) → (A : Finset (Fin n × Fin n)) → (σ : Band1StateSig R0) →
      ℕ → FullProcessState n (PaperBand1LineIdx n R0) → ℝ := fun c A σ t s =>
    weightedStateOpenCount (fun _ => 1) s A σ / qSl t c - (if true then (A.card : ℝ) * band1SigProbStep M_dir n t c σ else 0)
  have hW1 : ∀ (s : FullProcessState n (PaperBand1LineIdx n R0)) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0),
      weightedStateOpenCount (fun _ => 1) s A σ = ((stateLabeledOpenSet s A σ).card : ℝ) := fun s A σ => by
    unfold weightedStateOpenCount; rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hNormEq : ∀ (t : Fin (N + 1)),
      egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 t (pathPrefix ω t) c₁ c₂ B₃ σ₂ σ₃ / qDen t.1 =
      egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 t (pathPrefix ω t) c₁ c₂ B₃ * (b2 t.1 * b3 t.1) +
      ρ1 t.1 * (b2 t.1 * (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ t.1 (ω t))) +
      ρ1 t.1 * (b3 t.1 * (∑ ij : Fin m × Fin m,
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ t.1 (ω t))) := by
    intro t
    have hDQ : ∀ (B : MicroSubCell R0 m) (σ : Band1StateSig R0),
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t.1 (ω t) B σ / qSl t.1 B.cell =
          U B.cell (microSubCellPts hn R0 M_dir hm B) σ t.1 (ω t) := fun B σ => by
      unfold egloDeltaQ egloQOpen; dsimp only [U, qSl]; simp only [↓reduceIte]; rw [hW1]
      set qB := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t.1 B.cell
      have hqB : qB ≠ 0 := (Real.exp_pos _).ne'; field_simp [hqB]
    have hLast : pathPrefix ω t (Fin.last t.1) = ω t := rfl
    unfold egloTSClean; dsimp only [qDen, qSl, ρ1, b2, b3]; rw [hLast]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
    set q2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t.1 c₂
    set q3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t.1 B₃.cell
    have hq2 : q2 ≠ 0 := (Real.exp_pos _).ne'; have hq3 : q3 ≠ 0 := (Real.exp_pos _).ne'
    have hS2 : (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t.1 (ω t) ⟨c₂, ij.1, ij.2⟩ σ₂) / q2 =
        ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ t.1 (ω t) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ij _ => by rw [mul_div_assoc, hDQ]
    have hDQ3 : U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ t.1 (ω t) =
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t.1 (ω t) B₃ σ₃ / q3 := (hDQ B₃ σ₃).symm
    rw [← hS2, hDQ3]; field_simp [hq2, hq3] <;> ring
  have hT3NN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    unfold egloT3; dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg hB0 (Nat.cast_nonneg _)
  have hW3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) =
      egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]
    exact egloT3_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hW2 : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    rw [← sum_egloT2_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃]
    refine Finset.sum_congr rfl fun ij _ => by rw [abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)]
  have hW3Cap : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ W_cap := hW3.le.trans hB0Le
  have hW2Cap : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ W_cap := hW2.le.trans hB0Le
  have hO3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ 2 * W_cap * qSl k B₃.cell := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]; exact hOpenWt3
  have hO2 : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ 2 * W_cap * qSl k c₂ := by
    have hEq : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) =
        ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) :=
      Finset.sum_congr rfl fun ij _ => by rw [abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)]
    rw [hEq]; exact hOpenWt2
  have hA3 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 (fun _ => 1) (fun _ => by norm_num) true B₃.cell
    (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) (fun _ => microSubCellPts hn R0 M_dir hm B₃) st hW3Cap hO3 σ₃
  have hA2 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 (fun _ => 1) (fun _ => by norm_num) true c₂
    (fun ij : Fin m × Fin m => egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) st hW2Cap hO2 σ₂
  have hD3_in := weightedSum_egloNormFactor_step_diff_le hn3 hC0 huMax heta1 (fun _ => 1) (fun _ => by norm_num) true B₃.cell
    (paperRefinedCellPts hn R0 M_dir B₃.cell) (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃)
    (fun _ => microSubCellPts hn R0 M_dir hm B₃) (fun _ _ _ _ h => absurd (Subsingleton.elim _ _) h)
    (fun _ => microSubCellPts_subset_cell hn R0 M_dir hm B₃) st st' hSubOpen hTmax0 hΔEach1
    (fun _ => by rw [abs_of_nonneg hT3NN]; exact hT3Le) hAff3 hW3Cap hO3 (hΔLe B₃.cell (by simp)) σ₃ hVar3
  have hD2_in := weightedSum_egloNormFactor_step_diff_le hn3 hC0 huMax heta1 (fun _ => 1) (fun _ => by norm_num) true c₂
    (paperRefinedCellPts hn R0 M_dir c₂) (fun ij : Fin m × Fin m => egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) (microSubCellPts_pairwiseDisjoint hn hm c₂)
    (fun ij => microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) st st' hSubOpen hTmax0 hΔEach1
    (fun ij => by rw [abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)]; exact hT2Le ij) hAff2 hW2Cap hO2 (hΔLe c₂ (by simp)) σ₂ hVar2
  dsimp only at hA3 hA2 hD3_in hD2_in
  -- Current norm bound `|TSClean(k)/qDen(k)| ≤ M_whTot + (ρ_next_max / n) * (6 * egloBTrip)`:
  have hCur : |egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
      (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃ / qDen k| ≤
      M_whTot + (ρ_next_max / (n : ℝ)) * (6 * W_cap) := by
    rw [hNormEq ⟨k, Nat.lt_succ_of_lt hk⟩]
    have hMwh0 : 0 ≤ M_whTot := le_trans (abs_nonneg _) hWhTot
    set z0 := egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ * (b2 k * b3 k)
    set z3 := ρ1 k * (b2 k * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)
    set z2 := ρ1 k * (b3 k * ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)
    have p0 : |z0| ≤ M_whTot := by
      dsimp only [z0]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb2 k).1 (hb3 k).1)]
      exact (mul_le_mul hWhTot (df_mul_le_one (hb2 k).2 (hb3 k).1 (hb3 k).2) (mul_nonneg (hb2 k).1 (hb3 k).1) hMwh0).trans (le_of_eq (mul_one _))
    have p3 : |z3| ≤ (ρ_next_max / (n : ℝ)) * (3 * W_cap) := by
      dsimp only [z3]; rw [abs_mul, abs_of_nonneg hρCur0, abs_mul, abs_of_nonneg (hb2 k).1]
      exact mul_le_mul hρCurB ((mul_le_mul (hb2 k).2 hA3 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _)))
        (mul_nonneg (hb2 k).1 (abs_nonneg _)) (div_nonneg hρMax0 hnPos.le)
    have p2 : |z2| ≤ (ρ_next_max / (n : ℝ)) * (3 * W_cap) := by
      dsimp only [z2]; rw [abs_mul, abs_of_nonneg hρCur0, abs_mul, abs_of_nonneg (hb3 k).1]
      exact mul_le_mul hρCurB ((mul_le_mul (hb3 k).2 hA2 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _)))
        (mul_nonneg (hb3 k).1 (abs_nonneg _)) (div_nonneg hρMax0 hnPos.le)
    linarith [abs_add_le (z0 + z3) z2, abs_add_le z0 z3]
  -- Step difference of the 3 normalized terms:
  have hStep : |egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
      (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₂ σ₃ / qDen (k + 1) -
      egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
      (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃ / qDen k| ≤
      M_whStep + 2 * varB * M_whTot +
      (ρ_next_max / (n : ℝ)) * (2 * T_max * B_aff + (8 * Δ_max + 8 * varB) * W_cap) +
      (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap) := by
    rw [hNormEq ⟨k + 1, Nat.succ_lt_succ hk⟩, hNormEq ⟨k, Nat.lt_succ_of_lt hk⟩]
    have hD0 : |egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ * (b2 (k + 1) * b3 (k + 1)) -
        egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ * (b2 k * b3 k)| ≤
        M_whStep + 2 * varB * M_whTot := by
      have hM := df_abs_mul_step_diff_le (f0 := b2 k * b3 k) (f1 := b2 (k + 1) * b3 (k + 1))
        (g0 := egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃)
        (g1 := egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃)
      rw [mul_comm _ (b2 (k + 1) * b3 (k + 1)), mul_comm _ (b2 k * b3 k)]
      have hf1 : |b2 (k + 1) * b3 (k + 1)| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg (hb2 (k + 1)).1 (hb3 (k + 1)).1)]
        exact df_mul_le_one (hb2 (k + 1)).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2
      have hfd := df_prod2_sig_step_diff_le (hb2 k).1 (hb2 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar2 hVar3
      have t1 := (mul_le_mul hf1 hWhStep (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      have t2 := mul_le_mul hfd hWhTot (abs_nonneg _) (by linarith : 0 ≤ 2 * varB)
      linarith
    have hMulRho : ∀ {b0 b1 g0 g1 : ℝ}, 0 ≤ b0 → b0 ≤ 1 → 0 ≤ b1 → b1 ≤ 1 → |b1 - b0| ≤ varB →
        |g0| ≤ 3 * W_cap →
        |g1 - g0| ≤ T_max * B_aff + (4 * Δ_max + varB) * W_cap →
        |ρ1 (k + 1) * (b1 * g1) - ρ1 k * (b0 * g0)| ≤
          (ρ_next_max / (n : ℝ)) * (T_max * B_aff + (4 * Δ_max + 4 * varB) * W_cap) +
          (u_max / ((n : ℝ) ^ 2)) * (3 * W_cap) := by
      intro b0 b1 g0 g1 hb00 hb01 hb10 hb11 hbd hg0 hgd
      have hM1 := df_abs_mul_step_diff_le (f0 := ρ1 k) (f1 := ρ1 (k + 1)) (g0 := b0 * g0) (g1 := b1 * g1)
      have hM2 := df_abs_mul_step_diff_le (f0 := b0) (f1 := b1) (g0 := g0) (g1 := g1)
      have hBg : |b1 * g1 - b0 * g0| ≤ T_max * B_aff + (4 * Δ_max + 4 * varB) * W_cap := by
        have t1 := (mul_le_mul (le_of_eq_of_le (abs_of_nonneg hb10) hb11) hgd (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
        have t2 := mul_le_mul hbd hg0 (abs_nonneg _) hVar0
        linarith
      have hB0g : |b0 * g0| ≤ 3 * W_cap := by
        rw [abs_mul, abs_of_nonneg hb00]
        exact (mul_le_mul hb01 hg0 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      have s1 := mul_le_mul (le_of_eq_of_le (abs_of_nonneg hρNext0) hρNextB) hBg (abs_nonneg _) (div_nonneg hρMax0 hnPos.le)
      have s2 := mul_le_mul (le_of_eq_of_le (abs_of_nonneg hρDiff.1) hρDiff.2) hB0g (abs_nonneg _) (div_nonneg huMax0 (sq_nonneg _))
      linarith
    have hD3 := hMulRho (hb2 k).1 (hb2 k).2 (hb2 (k + 1)).1 (hb2 (k + 1)).2 hVar2 hA3 hD3_in
    have hD2 := hMulRho (hb3 k).1 (hb3 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar3 hA2 hD2_in
    set X0 := egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ * (b2 (k + 1) * b3 (k + 1)) -
      egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ * (b2 k * b3 k)
    set X3 := ρ1 (k + 1) * (b2 (k + 1) * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st') -
      ρ1 k * (b2 k * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)
    set X2 := ρ1 (k + 1) * (b3 (k + 1) * ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
      ρ1 k * (b3 k * ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)
    refine le_trans (b := |(X0 + X3) + X2|) (le_of_eq (congrArg abs (by dsimp only [X0, X3, X2]; ring))) ?_
    have hComb : (M_whStep + 2 * varB * M_whTot) +
        ((ρ_next_max / (n : ℝ)) * (T_max * B_aff + (4 * Δ_max + 4 * varB) * W_cap) +
          (u_max / ((n : ℝ) ^ 2)) * (3 * W_cap)) +
        ((ρ_next_max / (n : ℝ)) * (T_max * B_aff + (4 * Δ_max + 4 * varB) * W_cap) +
          (u_max / ((n : ℝ) ^ 2)) * (3 * W_cap)) =
        M_whStep + 2 * varB * M_whTot +
        (ρ_next_max / (n : ℝ)) * (2 * T_max * B_aff + (8 * Δ_max + 8 * varB) * W_cap) +
        (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap) := by ring
    linarith [abs_add_le (X0 + X3) X2, abs_add_le X0 X3, hD0, hD3, hD2, hComb]
  have hSplit := df_inv_qDen_step_diff_le (hQDenPos k) (hQDenPos (k + 1))
    (x0 := egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃)
    (x1 := egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₂ σ₃)
  have hRatDiff : |qDen k / qDen (k + 1) - 1| ≤ 4 * Δ_max := by
    rw [abs_of_nonneg (by linarith [hRat2.2.2.2.1])]
    linarith [hRat2.2.2.2.2, hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
  have hRem := mul_le_mul hRatDiff hCur (abs_nonneg _) (by linarith : 0 ≤ 4 * Δ_max)
  have hAlg : (M_whStep + 2 * varB * M_whTot +
      (ρ_next_max / (n : ℝ)) * (2 * T_max * B_aff + (8 * Δ_max + 8 * varB) * W_cap) +
      (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap)) +
      (4 * Δ_max) * (M_whTot + (ρ_next_max / (n : ℝ)) * (6 * W_cap)) =
      M_whStep + (4 * Δ_max + 2 * varB) * M_whTot +
      (ρ_next_max / (n : ℝ)) * (2 * T_max * B_aff + (32 * Δ_max + 8 * varB) * W_cap) +
      (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap) := by ring
  linarith

/-- **EXACT `TSClean` CONDITIONAL-`L¹` STEP-DIFFERENCE BOUND (`A_step` FOR `S_k`)**! -/
lemma egloTSClean_norm_condExp_abs_diff_le {n N k R0 M_dir RB2 m : ℕ} (hn3 : 3 ≤ n) (hR0 : 0 < R0)
    (hR0RB2 : R0 ≤ RB2) (hm : 0 < m) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0, ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {W_cap R1_max H_sl_max P_thin_max Δ_max varB M_whTot M_whStep ρ_next_max u_max : ℝ}
    (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPtNN : 0 ≤ P_thin_max) (hΔ1 : 2 * Δ_max ≤ 1)
    (hρMax0 : 0 ≤ ρ_next_max) (huMax0 : 0 ≤ u_max)
    (hWhTot : |egloWhRho (N := N) (by omega : 0 < n) R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
      (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃| ≤ M_whTot)
    (hWhStep : |egloWhRho (N := N) (by omega : 0 < n) R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
      (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ -
      egloWhRho (N := N) (by omega : 0 < n) R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
      (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃| ≤ M_whStep)
    (hρNextLe : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n (k + 1) c₁ ≤ ρ_next_max)
    (hU1Le : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₁ ≤ u_max)
    (hR1 : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1_max)
    (hSl : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      (u ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂ ∨
       u ∈ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃) →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st u + band3DelProb spec k st u ≤ H_sl_max ∧
      pThinOfState spec k st u ≤ P_thin_max)
    (hB0Le : egloBTrip (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ W_cap)
    (hOpenWt3 : egloT3 (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ *
      (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃).card : ℝ) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpenWt2 : (∑ ij : Fin m × Fin m,
      egloT2 (by omega : 0 < n) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hΔLe : ∀ c ∈ ({c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (σ₂ σ₃ : Band1StateSig R0)
    (hVar2 : |band1SigProbStep M_dir n (k + 1) c₂ σ₂ - band1SigProbStep M_dir n k c₂ σ₂| ≤ varB)
    (hVar3 : |band1SigProbStep M_dir n (k + 1) B₃.cell σ₃ - band1SigProbStep M_dir n k B₃.cell σ₃| ≤ varB) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₂ * qSl t B₃.cell
    μ.condExp ℱ k (fun ω' =>
      |(1 / qDen (k + 1)) *
        (egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
            (pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₂ σ₃ -
         egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
            (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃)|) ω ≤
      M_whStep + (4 * Δ_max + 2 * varB) * M_whTot +
      (ρ_next_max / (n : ℝ)) *
        ((12 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) +
          32 * Δ_max + 8 * varB) * W_cap) +
      (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap) := by
  intro hn spec μ ℱ qSl qDen
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hFib : μ.fiberProb ℱ k ω ≠ 0 := by
    have hLe : μ.prob ω ≤ μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      have hT : μ.prob ω = if ℱ.hist k ω = ℱ.hist k ω then μ.prob ω else 0 := by simp
      rw [hT]; exact Finset.single_le_sum (f := fun ω' => if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
    linarith
  have hQPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
  have hQDenPos : ∀ t, 0 < qDen t := fun t => mul_pos (hQPos t c₂) (hQPos t B₃.cell)
  have hB0 : 0 ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃
  set st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
  have hΔSum1 :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) * Real.log (n : ℝ) +
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell) * Real.log (n : ℝ) ≤ 1 := by
    linarith [hΔLe c₂ (by simp), hΔLe B₃.cell (by simp), hΔ1]
  have hRat2 := concreteQSlHatGen_prod2_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c₂ B₃.cell hΔSum1
  dsimp only at hRat2
  have hΔ0 : 0 ≤ Δ_max := by linarith [hRat2.1, hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
  have hΔEach1 : Δ_max ≤ 1 := by linarith
  have hVar0 : 0 ≤ varB := le_trans (abs_nonneg _) hVar2
  let ρ1 : ℕ → ℝ := fun t => unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) n t c₁ / (n : ℝ)
  have hρSub : ρ1 (k + 1) - ρ1 k = unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₁ / ((n : ℝ) ^ 2) := unifiedStepCellDensity_step_sub hn c₁
  have hU10 : 0 ≤ unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₁ := unifiedStageCellVelGen_nonneg _ _ _ _ _
  have hρDiff : 0 ≤ ρ1 (k + 1) - ρ1 k ∧ ρ1 (k + 1) - ρ1 k ≤ u_max / ((n : ℝ) ^ 2) := by
    rw [hρSub]; exact ⟨div_nonneg hU10 (sq_nonneg _), div_le_div_of_nonneg_right hU1Le (sq_nonneg _)⟩
  have hρNext0 : 0 ≤ ρ1 (k + 1) := div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ n (k + 1) c₁) hnPos.le
  have hρCur0 : 0 ≤ ρ1 k := div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ n k c₁) hnPos.le
  have hρNextB : ρ1 (k + 1) ≤ ρ_next_max / (n : ℝ) := div_le_div_of_nonneg_right hρNextLe hnPos.le
  have hρCurB : ρ1 k ≤ ρ_next_max / (n : ℝ) := le_trans (by linarith [hρDiff.1]) hρNextB
  let b2 := fun t => band1SigProbStep M_dir n t c₂ σ₂
  let b3 := fun t => band1SigProbStep M_dir n t B₃.cell σ₃
  have hb2 : ∀ t, 0 ≤ b2 t ∧ b2 t ≤ 1 := fun _ => band1SigProbStep_bounds c₂ σ₂
  have hb3 : ∀ t, 0 ≤ b3 t ∧ b3 t ≤ 1 := fun _ => band1SigProbStep_bounds B₃.cell σ₃
  let U : (c : PaperRefinedCell R0) → (A : Finset (Fin n × Fin n)) → (σ : Band1StateSig R0) →
      ℕ → FullProcessState n (PaperBand1LineIdx n R0) → ℝ := fun c A σ t s =>
    weightedStateOpenCount (fun _ => 1) s A σ / qSl t c - (if true then (A.card : ℝ) * band1SigProbStep M_dir n t c σ else 0)
  have hW1 : ∀ (s : FullProcessState n (PaperBand1LineIdx n R0)) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0),
      weightedStateOpenCount (fun _ => 1) s A σ = ((stateLabeledOpenSet s A σ).card : ℝ) := fun s A σ => by
    unfold weightedStateOpenCount; rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hNormEq : ∀ (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) (t : Fin (N + 1)),
      egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 t (pathPrefix ω' t) c₁ c₂ B₃ σ₂ σ₃ / qDen t.1 =
      egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 t (pathPrefix ω' t) c₁ c₂ B₃ * (b2 t.1 * b3 t.1) +
      ρ1 t.1 * (b2 t.1 * (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ t.1 (ω' t))) +
      ρ1 t.1 * (b3 t.1 * (∑ ij : Fin m × Fin m,
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ t.1 (ω' t))) := by
    intro ω' t
    have hDQ : ∀ (B : MicroSubCell R0 m) (σ : Band1StateSig R0),
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t.1 (ω' t) B σ / qSl t.1 B.cell =
          U B.cell (microSubCellPts hn R0 M_dir hm B) σ t.1 (ω' t) := fun B σ => by
      unfold egloDeltaQ egloQOpen; dsimp only [U, qSl]; simp only [↓reduceIte]; rw [hW1]
      set qB := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t.1 B.cell
      have hqB : qB ≠ 0 := (Real.exp_pos _).ne'; field_simp [hqB]
    have hLast : pathPrefix ω' t (Fin.last t.1) = ω' t := rfl
    unfold egloTSClean; dsimp only [qDen, qSl, ρ1, b2, b3]; rw [hLast]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
    set q2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t.1 c₂
    set q3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t.1 B₃.cell
    have hq2 : q2 ≠ 0 := (Real.exp_pos _).ne'; have hq3 : q3 ≠ 0 := (Real.exp_pos _).ne'
    have hS2 : (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t.1 (ω' t) ⟨c₂, ij.1, ij.2⟩ σ₂) / q2 =
        ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ t.1 (ω' t) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ij _ => by rw [mul_div_assoc, hDQ]
    have hDQ3 : U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ t.1 (ω' t) =
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t.1 (ω' t) B₃ σ₃ / q3 := (hDQ B₃ σ₃).symm
    rw [← hS2, hDQ3]; field_simp [hq2, hq3] <;> ring
  have hT3NN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    unfold egloT3; dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg hB0 (Nat.cast_nonneg _)
  have hW3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) =
      egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]
    exact egloT3_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hW2 : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    rw [← sum_egloT2_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃]
    refine Finset.sum_congr rfl fun ij _ => by rw [abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)]
  have hW3Cap : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ W_cap := hW3.le.trans hB0Le
  have hW2Cap : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ W_cap := hW2.le.trans hB0Le
  have hO3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ 2 * W_cap * qSl k B₃.cell := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]; exact hOpenWt3
  have hO2 : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ 2 * W_cap * qSl k c₂ := by
    have hEq : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) =
        ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) :=
      Finset.sum_congr rfl fun ij _ => by rw [abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)]
    rw [hEq]; exact hOpenWt2
  have hA3 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 (fun _ => 1) (fun _ => by norm_num) true B₃.cell
    (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) (fun _ => microSubCellPts hn R0 M_dir hm B₃) st hW3Cap hO3 σ₃
  have hA2 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 (fun _ => 1) (fun _ => by norm_num) true c₂
    (fun ij : Fin m × Fin m => egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) st hW2Cap hO2 σ₂
  dsimp only at hA3 hA2
  -- Key measurability: on the fiber `ℱ.hist k ω' = ℱ.hist k ω`, `egloWhRho(k)` AND `egloWhRho(k+1)` AND `ω' k` equal those of `ω`!
  set C_det : ℝ := M_whStep + (4 * Δ_max + 2 * varB) * M_whTot +
    (ρ_next_max / (n : ℝ)) * ((24 * Δ_max + 6 * varB) * W_cap) +
    (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap)
  have hFibBound : ∀ ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0),
      ℱ.hist k ω' = ℱ.hist k ω →
      |(1 / qDen (k + 1)) *
        (egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
            (pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₂ σ₃ -
         egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
            (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃)| ≤
      (ρ_next_max / (n : ℝ)) *
        |(∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
         (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)| +
      (ρ_next_max / (n : ℝ)) *
        |(∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
         (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)| +
      C_det := by
    intro ω' hH
    have hEqAt : ∀ (j : ℕ) (hj : j ≤ k), ω' ⟨j, Nat.lt_succ_of_le (le_trans hj hk.le)⟩ = ω ⟨j, Nat.lt_succ_of_le (le_trans hj hk.le)⟩ := by
      intro j hj
      exact congrFun hH ⟨j, by omega⟩
    have hEqK : ω' ⟨k, Nat.lt_succ_of_le hk.le⟩ = st := hEqAt k le_rfl
    have hWhK : egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ =
        egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ := by
      unfold egloWhRho; refine Finset.sum_congr rfl fun j _ => ?_
      have hJ : pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ =
          pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := hEqAt j.1 (Nat.le_of_lt j.2)
      simp only [hJ]
    have hWhK1 : egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ =
        egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ := by
      unfold egloWhRho; refine Finset.sum_congr rfl fun j _ => ?_
      have hJ : pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ =
          pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := hEqAt j.1 (Nat.le_of_lt_succ j.2)
      simp only [hJ]
    set st' := ω' ⟨k + 1, Nat.succ_lt_succ hk⟩
    have hSplit := df_inv_qDen_step_diff_le (hQDenPos k) (hQDenPos (k + 1))
      (x0 := egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃)
      (x1 := egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₂ σ₃)
    have hRatDiff : |qDen k / qDen (k + 1) - 1| ≤ 4 * Δ_max := by
      rw [abs_of_nonneg (by linarith [hRat2.2.2.2.1])]
      linarith [hRat2.2.2.2.2, hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
    have hMwh0 : 0 ≤ M_whTot := le_trans (abs_nonneg _) hWhTot
    have hCur : |egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃ / qDen k| ≤
        M_whTot + (ρ_next_max / (n : ℝ)) * (6 * W_cap) := by
      rw [hNormEq ω' ⟨k, Nat.lt_succ_of_lt hk⟩, hWhK, hEqK]
      set z0 := egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ * (b2 k * b3 k)
      set z3 := ρ1 k * (b2 k * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)
      set z2 := ρ1 k * (b3 k * ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)
      have p0 : |z0| ≤ M_whTot := by
        dsimp only [z0]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb2 k).1 (hb3 k).1)]
        exact (mul_le_mul hWhTot (df_mul_le_one (hb2 k).2 (hb3 k).1 (hb3 k).2) (mul_nonneg (hb2 k).1 (hb3 k).1) hMwh0).trans (le_of_eq (mul_one _))
      have p3 : |z3| ≤ (ρ_next_max / (n : ℝ)) * (3 * W_cap) := by
        dsimp only [z3]; rw [abs_mul, abs_of_nonneg hρCur0, abs_mul, abs_of_nonneg (hb2 k).1]
        exact mul_le_mul hρCurB ((mul_le_mul (hb2 k).2 hA3 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _)))
          (mul_nonneg (hb2 k).1 (abs_nonneg _)) (div_nonneg hρMax0 hnPos.le)
      have p2 : |z2| ≤ (ρ_next_max / (n : ℝ)) * (3 * W_cap) := by
        dsimp only [z2]; rw [abs_mul, abs_of_nonneg hρCur0, abs_mul, abs_of_nonneg (hb3 k).1]
        exact mul_le_mul hρCurB ((mul_le_mul (hb3 k).2 hA2 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _)))
          (mul_nonneg (hb3 k).1 (abs_nonneg _)) (div_nonneg hρMax0 hnPos.le)
      linarith [abs_add_le (z0 + z3) z2, abs_add_le z0 z3]
    have hRem := mul_le_mul hRatDiff hCur (abs_nonneg _) (by linarith : 0 ≤ 4 * Δ_max)
    have hMulRho : ∀ {b0 b1 g0 g1 : ℝ}, 0 ≤ b0 → b0 ≤ 1 → 0 ≤ b1 → b1 ≤ 1 → |b1 - b0| ≤ varB →
        |g0| ≤ 3 * W_cap →
        |ρ1 (k + 1) * (b1 * g1) - ρ1 k * (b0 * g0)| ≤
          (ρ_next_max / (n : ℝ)) * (|g1 - g0| + 3 * varB * W_cap) +
          (u_max / ((n : ℝ) ^ 2)) * (3 * W_cap) := by
      intro b0 b1 g0 g1 hb00 hb01 hb10 hb11 hbd hg0
      have hM1 := df_abs_mul_step_diff_le (f0 := ρ1 k) (f1 := ρ1 (k + 1)) (g0 := b0 * g0) (g1 := b1 * g1)
      have hM2 := df_abs_mul_step_diff_le (f0 := b0) (f1 := b1) (g0 := g0) (g1 := g1)
      have hBg : |b1 * g1 - b0 * g0| ≤ |g1 - g0| + 3 * varB * W_cap := by
        have t1 := (mul_le_mul_of_nonneg_right (le_of_eq_of_le (abs_of_nonneg hb10) hb11) (abs_nonneg (g1 - g0))).trans (le_of_eq (one_mul _))
        have t2 := mul_le_mul hbd hg0 (abs_nonneg _) hVar0
        linarith
      have hB0g : |b0 * g0| ≤ 3 * W_cap := by
        rw [abs_mul, abs_of_nonneg hb00]
        exact (mul_le_mul hb01 hg0 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      have s1 := mul_le_mul (le_of_eq_of_le (abs_of_nonneg hρNext0) hρNextB) hBg (abs_nonneg _) (div_nonneg hρMax0 hnPos.le)
      have s2 := mul_le_mul (le_of_eq_of_le (abs_of_nonneg hρDiff.1) hρDiff.2) hB0g (abs_nonneg _) (div_nonneg huMax0 (sq_nonneg _))
      linarith
    have hND : |egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₂ σ₃ / qDen (k + 1) -
        egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃ / qDen k| ≤
        M_whStep + 2 * varB * M_whTot +
        (ρ_next_max / (n : ℝ)) *
          |(∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st') -
           (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)| +
        (ρ_next_max / (n : ℝ)) *
          |(∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
           (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)| +
        (ρ_next_max / (n : ℝ)) * (6 * varB * W_cap) +
        (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap) := by
      rw [hNormEq ω' ⟨k + 1, Nat.succ_lt_succ hk⟩, hNormEq ω' ⟨k, Nat.lt_succ_of_lt hk⟩, hWhK1, hWhK, hEqK]
      have hD0 : |egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ * (b2 (k + 1) * b3 (k + 1)) -
          egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ * (b2 k * b3 k)| ≤
          M_whStep + 2 * varB * M_whTot := by
        have hM := df_abs_mul_step_diff_le (f0 := b2 k * b3 k) (f1 := b2 (k + 1) * b3 (k + 1))
          (g0 := egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃)
          (g1 := egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃)
        rw [mul_comm _ (b2 (k + 1) * b3 (k + 1)), mul_comm _ (b2 k * b3 k)]
        have hf1 : |b2 (k + 1) * b3 (k + 1)| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg (hb2 (k + 1)).1 (hb3 (k + 1)).1)]
          exact df_mul_le_one (hb2 (k + 1)).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2
        have hfd := df_prod2_sig_step_diff_le (hb2 k).1 (hb2 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar2 hVar3
        have t1 := (mul_le_mul hf1 hWhStep (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
        have t2 := mul_le_mul hfd hWhTot (abs_nonneg _) (by linarith : 0 ≤ 2 * varB)
        linarith
      have hD3 := hMulRho (g1 := ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st')
        (hb2 k).1 (hb2 k).2 (hb2 (k + 1)).1 (hb2 (k + 1)).2 hVar2 hA3
      have hD2 := hMulRho (g1 := ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st')
        (hb3 k).1 (hb3 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar3 hA2
      set X0 := egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ * (b2 (k + 1) * b3 (k + 1)) -
        egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ * (b2 k * b3 k)
      set X3 := ρ1 (k + 1) * (b2 (k + 1) * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st') -
        ρ1 k * (b2 k * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)
      set X2 := ρ1 (k + 1) * (b3 (k + 1) * ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
        ρ1 k * (b3 k * ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)
      have hD3' : |X3| ≤ (ρ_next_max / (n : ℝ)) *
            (|(∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st') -
              (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)| +
              3 * varB * W_cap) +
          (u_max / ((n : ℝ) ^ 2)) * (3 * W_cap) := hD3
      have hD2' : |X2| ≤ (ρ_next_max / (n : ℝ)) *
            (|(∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
              (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)| +
              3 * varB * W_cap) +
          (u_max / ((n : ℝ) ^ 2)) * (3 * W_cap) := hD2
      refine le_trans (b := |(X0 + X3) + X2|) (le_of_eq (congrArg abs (by dsimp only [X0, X3, X2]; ring))) ?_
      rw [mul_add] at hD3' hD2'
      have hComb : (ρ_next_max / (n : ℝ)) * (3 * varB * W_cap) +
          (ρ_next_max / (n : ℝ)) * (3 * varB * W_cap) =
          (ρ_next_max / (n : ℝ)) * (6 * varB * W_cap) := by ring
      have hComb2 : (u_max / ((n : ℝ) ^ 2)) * (3 * W_cap) +
          (u_max / ((n : ℝ) ^ 2)) * (3 * W_cap) =
          (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap) := by ring
      linarith [abs_add_le (X0 + X3) X2, abs_add_le X0 X3, hD0, hD3', hD2', hComb, hComb2]
    have hAlgF : (M_whStep + 2 * varB * M_whTot +
        (ρ_next_max / (n : ℝ)) * (6 * varB * W_cap) +
        (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap)) +
        (4 * Δ_max) * (M_whTot + (ρ_next_max / (n : ℝ)) * (6 * W_cap)) =
        C_det := by dsimp only [C_det]; ring
    linarith
  -- Take `condExp ℱ k` on the fiber `ℱ.hist k ω' = ℱ.hist k ω`:
  have hCondLe : μ.condExp ℱ k (fun ω' =>
      |(1 / qDen (k + 1)) *
        (egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
            (pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₂ σ₃ -
         egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
            (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃)|) ω ≤
      μ.condExp ℱ k (fun ω' =>
        (ρ_next_max / (n : ℝ)) *
          |(∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
           (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)| +
        (ρ_next_max / (n : ℝ)) *
          |(∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
           (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)| +
        C_det) ω := by
    unfold FinProbSpace.condExp
    rw [if_neg hFib, if_neg hFib]
    have hFibPos : 0 < μ.fiberProb ℱ k ω := lt_of_le_of_ne (Finset.sum_nonneg fun ω' _ => by
      split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Ne.symm hFib)
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω' _ => ?_) hFibPos.le
    by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
    · rw [if_pos hH, if_pos hH]
      exact mul_le_mul_of_nonneg_left (hFibBound ω' hH) (μ.prob_nonneg ω')
    · rw [if_neg hH, if_neg hH]
  rw [μ.condExp_add ℱ k, μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k, μ.condExp_const_mul ℱ k,
      μ.condExp_const ℱ k C_det ω hFib] at hCondLe
  have hC3 := weightedSum_egloNormFactor_condExp_abs_diff_le hn3 hR0 hR0RB2 hk hC0 huMax heta1 (fun _ => 1)
    (fun _ => by norm_num) true B₃.cell (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃)
    (fun _ => microSubCellPts hn R0 M_dir hm B₃) ω hProb hNotAb hNonempty hSlackAll hR1NN hHslNN hPtNN hΔEach1 hR1
    (fun _ u hu => hSl u (Finset.mem_inter.mp hu).1 (Or.inr (Finset.mem_inter.mp hu).2))
    hW3Cap hO3 (hΔLe B₃.cell (by simp)) σ₃ hVar3
  have hC2 := weightedSum_egloNormFactor_condExp_abs_diff_le hn3 hR0 hR0RB2 hk hC0 huMax heta1 (fun _ => 1)
    (fun _ => by norm_num) true c₂ (fun ij : Fin m × Fin m => egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) ω hProb hNotAb hNonempty hSlackAll
    hR1NN hHslNN hPtNN hΔEach1 hR1
    (fun ij u hu => hSl u (Finset.mem_inter.mp hu).1 (Or.inl (microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ (Finset.mem_inter.mp hu).2)))
    hW2Cap hO2 (hΔLe c₂ (by simp)) σ₂ hVar2
  have hC3' : μ.condExp ℱ k (fun ω' =>
      |(∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
       (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)|) ω ≤
      (6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
        W_cap := hC3
  have hC2' : μ.condExp ℱ k (fun ω' =>
      |(∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
       (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)|) ω ≤
      (6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
        W_cap := hC2
  dsimp only [C_det] at hCondLe
  have hM3 := mul_le_mul_of_nonneg_left hC3' (div_nonneg hρMax0 hnPos.le)
  have hM2 := mul_le_mul_of_nonneg_left hC2' (div_nonneg hρMax0 hnPos.le)
  have hAlg : (ρ_next_max / (n : ℝ)) *
        ((6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
          W_cap) +
      (ρ_next_max / (n : ℝ)) *
        ((6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
          W_cap) +
      (M_whStep + (4 * Δ_max + 2 * varB) * M_whTot +
        (ρ_next_max / (n : ℝ)) * ((24 * Δ_max + 6 * varB) * W_cap) +
        (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap)) =
      M_whStep + (4 * Δ_max + 2 * varB) * M_whTot +
      (ρ_next_max / (n : ℝ)) *
        ((12 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) +
          32 * Δ_max + 8 * varB) * W_cap) +
      (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap) := by ring
  linarith

/-- **EXACT `TSHat` NORMALIZED AFFECTED-SET INCREMENT BOUND (`B_norm` FOR `Ŝ_k`)**! -/
lemma egloTSHat_norm_step_diff_le {n N k R0 M_dir RB2 D₀ m : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hSubOpen : (ω ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ⊆ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet)
    {W_cap B_aff T_max Δ_max varB M_whTot M_whStep ρ_next_max u_max : ℝ}
    (hTmax0 : 0 ≤ T_max) (hΔ1 : 2 * Δ_max ≤ 1) (hρMax0 : 0 ≤ ρ_next_max) (huMax0 : 0 ≤ u_max)
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (hWhTot : |egloWhRhoHat (N := N) (by omega : 0 < n) R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
      (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm| ≤ M_whTot)
    (hWhStep : |egloWhRhoHat (N := N) (by omega : 0 < n) R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
      (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ a isIm -
      egloWhRhoHat (N := N) (by omega : 0 < n) R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
      (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm| ≤ M_whStep)
    (hρNextLe : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n (k + 1) c₁ ≤ ρ_next_max)
    (hU1Le : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₁ ≤ u_max)
    (hAff2 : ((cellAffectedSet (ω ⟨k, Nat.lt_succ_of_le hk.le⟩) (ω ⟨k + 1, Nat.succ_lt_succ hk⟩)
        (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂)).card : ℝ) /
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ ≤ B_aff)
    (hAff3 : ((cellAffectedSet (ω ⟨k, Nat.lt_succ_of_le hk.le⟩) (ω ⟨k + 1, Nat.succ_lt_succ hk⟩)
        (paperRefinedCellPts (by omega : 0 < n) R0 M_dir B₃.cell)).card : ℝ) /
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell ≤ B_aff)
    (hB0Le : egloBTrip (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ W_cap)
    (hOpenWt3 : egloT3 (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ *
      (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃).card : ℝ) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpenWt2 : (∑ ij : Fin m × Fin m,
      egloT2 (by omega : 0 < n) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hT3Le : egloT3 (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ T_max)
    (hT2Le : ∀ ij : Fin m × Fin m, egloT2 (by omega : 0 < n) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ ≤ T_max)
    (hΔLe : ∀ c ∈ ({c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (σ₂ σ₃ : Band1StateSig R0)
    (hVar2 : |band1SigProbStep M_dir n (k + 1) c₂ σ₂ - band1SigProbStep M_dir n k c₂ σ₂| ≤ varB)
    (hVar3 : |band1SigProbStep M_dir n (k + 1) B₃.cell σ₃ - band1SigProbStep M_dir n k B₃.cell σ₃| ≤ varB) :
    let hn : 0 < n := by omega
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₂ * qSl t B₃.cell
    |(1 / qDen (k + 1)) *
      (egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
          (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₂ σ₃ a isIm -
       egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
          (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃ a isIm)| ≤
      M_whStep + (4 * Δ_max + 2 * varB) * M_whTot +
      (ρ_next_max / (n : ℝ)) * (2 * T_max * B_aff + (32 * Δ_max + 8 * varB) * W_cap) +
      (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap) := by
  intro hn qSl qDen
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hQPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
  have hQDenPos : ∀ t, 0 < qDen t := fun t => mul_pos (hQPos t c₂) (hQPos t B₃.cell)
  have hB0 : 0 ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃
  set st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
  set st' := ω ⟨k + 1, Nat.succ_lt_succ hk⟩
  have hΔSum1 :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) * Real.log (n : ℝ) +
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell) * Real.log (n : ℝ) ≤ 1 := by
    linarith [hΔLe c₂ (by simp), hΔLe B₃.cell (by simp), hΔ1]
  have hRat2 := concreteQSlHatGen_prod2_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c₂ B₃.cell hΔSum1
  dsimp only at hRat2
  have hΔ0 : 0 ≤ Δ_max := by linarith [hRat2.1, hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
  have hΔEach1 : Δ_max ≤ 1 := by linarith
  have hVar0 : 0 ≤ varB := le_trans (abs_nonneg _) hVar2
  let ρ1 : ℕ → ℝ := fun t => unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) n t c₁ / (n : ℝ)
  have hρSub : ρ1 (k + 1) - ρ1 k = unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₁ / ((n : ℝ) ^ 2) := unifiedStepCellDensity_step_sub hn c₁
  have hU10 : 0 ≤ unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₁ := unifiedStageCellVelGen_nonneg _ _ _ _ _
  have hρDiff : 0 ≤ ρ1 (k + 1) - ρ1 k ∧ ρ1 (k + 1) - ρ1 k ≤ u_max / ((n : ℝ) ^ 2) := by
    rw [hρSub]; exact ⟨div_nonneg hU10 (sq_nonneg _), div_le_div_of_nonneg_right hU1Le (sq_nonneg _)⟩
  have hρNext0 : 0 ≤ ρ1 (k + 1) := div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ n (k + 1) c₁) hnPos.le
  have hρCur0 : 0 ≤ ρ1 k := div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ n k c₁) hnPos.le
  have hρNextB : ρ1 (k + 1) ≤ ρ_next_max / (n : ℝ) := div_le_div_of_nonneg_right hρNextLe hnPos.le
  have hρCurB : ρ1 k ≤ ρ_next_max / (n : ℝ) := le_trans (by linarith [hρDiff.1]) hρNextB
  let wt : (Fin n × Fin n) → ℝ := egloCharWeight D₀ a isIm
  have hwt : ∀ v, |wt v| ≤ 1 := egloCharWeight_abs_le_one D₀ a isIm
  let b2 := fun t => band1SigProbStep M_dir n t c₂ σ₂
  let b3 := fun t => band1SigProbStep M_dir n t B₃.cell σ₃
  have hb2 : ∀ t, 0 ≤ b2 t ∧ b2 t ≤ 1 := fun _ => band1SigProbStep_bounds c₂ σ₂
  have hb3 : ∀ t, 0 ≤ b3 t ∧ b3 t ≤ 1 := fun _ => band1SigProbStep_bounds B₃.cell σ₃
  let U : (c : PaperRefinedCell R0) → (A : Finset (Fin n × Fin n)) → (σ : Band1StateSig R0) →
      ℕ → FullProcessState n (PaperBand1LineIdx n R0) → ℝ := fun c A σ t s =>
    weightedStateOpenCount wt s A σ / qSl t c - (if false then (A.card : ℝ) * band1SigProbStep M_dir n t c σ else 0)
  have hNormEq : ∀ (t : Fin (N + 1)),
      egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 t (pathPrefix ω t) c₁ c₂ B₃ σ₂ σ₃ a isIm / qDen t.1 =
      egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 t (pathPrefix ω t) c₁ c₂ B₃ a isIm * (b2 t.1 * b3 t.1) +
      ρ1 t.1 * (b2 t.1 * (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ t.1 (ω t))) +
      ρ1 t.1 * (b3 t.1 * (∑ ij : Fin m × Fin m,
        egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ t.1 (ω t))) := by
    intro t
    have hLast : pathPrefix ω t (Fin.last t.1) = ω t := rfl
    unfold egloTSHat; dsimp only [qDen, qSl, ρ1, b2, b3, U, wt]; rw [hLast]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, Bool.false_eq_true, ↓reduceIte, sub_zero]
    set q2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t.1 c₂
    set q3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t.1 B₃.cell
    have hq2 : q2 ≠ 0 := (Real.exp_pos _).ne'; have hq3 : q3 ≠ 0 := (Real.exp_pos _).ne'
    have hS2 : (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          (weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω t) (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ / q2)) =
        (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          egloQHat hn R0 M_dir hm D₀ (ω t) ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm) / q2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ij _ => by rw [mul_div_assoc]; rfl
    have hQ3Eq : weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω t) (microSubCellPts hn R0 M_dir hm B₃) σ₃ =
        egloQHat hn R0 M_dir hm D₀ (ω t) B₃ σ₃ a isIm := rfl
    rw [hS2, hQ3Eq]; field_simp [hq2, hq3] <;> ring
  have hT3NN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    unfold egloT3; dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg hB0 (Nat.cast_nonneg _)
  have hW3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) =
      egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]
    exact egloT3_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hW2 : (∑ ij : Fin m × Fin m, |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    rw [← sum_egloT2_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃]
    exact Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_right (abs_egloT2Hat_le_egloT2 hn hm a isIm c₁ _ B₃) (Nat.cast_nonneg _)
  have hW3Cap : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ W_cap := hW3.le.trans hB0Le
  have hW2Cap : (∑ ij : Fin m × Fin m, |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ W_cap := hW2.trans hB0Le
  have hO3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ 2 * W_cap * qSl k B₃.cell := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]; exact hOpenWt3
  have hO2 : (∑ ij : Fin m × Fin m, |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ 2 * W_cap * qSl k c₂ :=
    (Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_right (abs_egloT2Hat_le_egloT2 hn hm a isIm c₁ _ B₃) (Nat.cast_nonneg _)).trans hOpenWt2
  have hA3 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 wt hwt false B₃.cell
    (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) (fun _ => microSubCellPts hn R0 M_dir hm B₃) st hW3Cap hO3 σ₃
  have hA2 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 wt hwt false c₂
    (fun ij : Fin m × Fin m => egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) st hW2Cap hO2 σ₂
  have hD3_in := weightedSum_egloNormFactor_step_diff_le hn3 hC0 huMax heta1 wt hwt false B₃.cell
    (paperRefinedCellPts hn R0 M_dir B₃.cell) (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃)
    (fun _ => microSubCellPts hn R0 M_dir hm B₃) (fun _ _ _ _ h => absurd (Subsingleton.elim _ _) h)
    (fun _ => microSubCellPts_subset_cell hn R0 M_dir hm B₃) st st' hSubOpen hTmax0 hΔEach1
    (fun _ => by rw [abs_of_nonneg hT3NN]; exact hT3Le) hAff3 hW3Cap hO3 (hΔLe B₃.cell (by simp)) σ₃ hVar3
  have hD2_in := weightedSum_egloNormFactor_step_diff_le hn3 hC0 huMax heta1 wt hwt false c₂
    (paperRefinedCellPts hn R0 M_dir c₂) (fun ij : Fin m × Fin m => egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) (microSubCellPts_pairwiseDisjoint hn hm c₂)
    (fun ij => microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) st st' hSubOpen hTmax0 hΔEach1
    (fun ij => (abs_egloT2Hat_le_egloT2 hn hm a isIm c₁ _ B₃).trans (hT2Le ij)) hAff2 hW2Cap hO2 (hΔLe c₂ (by simp)) σ₂ hVar2
  dsimp only at hA3 hA2 hD3_in hD2_in
  have hMwh0 : 0 ≤ M_whTot := le_trans (abs_nonneg _) hWhTot
  have hCur : |egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
      (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃ a isIm / qDen k| ≤
      M_whTot + (ρ_next_max / (n : ℝ)) * (6 * W_cap) := by
    rw [hNormEq ⟨k, Nat.lt_succ_of_lt hk⟩]
    set z0 := egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm * (b2 k * b3 k)
    set z3 := ρ1 k * (b2 k * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)
    set z2 := ρ1 k * (b3 k * ∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)
    have p0 : |z0| ≤ M_whTot := by
      dsimp only [z0]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb2 k).1 (hb3 k).1)]
      exact (mul_le_mul hWhTot (df_mul_le_one (hb2 k).2 (hb3 k).1 (hb3 k).2) (mul_nonneg (hb2 k).1 (hb3 k).1) hMwh0).trans (le_of_eq (mul_one _))
    have p3 : |z3| ≤ (ρ_next_max / (n : ℝ)) * (3 * W_cap) := by
      dsimp only [z3]; rw [abs_mul, abs_of_nonneg hρCur0, abs_mul, abs_of_nonneg (hb2 k).1]
      exact mul_le_mul hρCurB ((mul_le_mul (hb2 k).2 hA3 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _)))
        (mul_nonneg (hb2 k).1 (abs_nonneg _)) (div_nonneg hρMax0 hnPos.le)
    have p2 : |z2| ≤ (ρ_next_max / (n : ℝ)) * (3 * W_cap) := by
      dsimp only [z2]; rw [abs_mul, abs_of_nonneg hρCur0, abs_mul, abs_of_nonneg (hb3 k).1]
      exact mul_le_mul hρCurB ((mul_le_mul (hb3 k).2 hA2 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _)))
        (mul_nonneg (hb3 k).1 (abs_nonneg _)) (div_nonneg hρMax0 hnPos.le)
    linarith [abs_add_le (z0 + z3) z2, abs_add_le z0 z3]
  have hStep : |egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
      (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₂ σ₃ a isIm / qDen (k + 1) -
      egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
      (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃ a isIm / qDen k| ≤
      M_whStep + 2 * varB * M_whTot +
      (ρ_next_max / (n : ℝ)) * (2 * T_max * B_aff + (8 * Δ_max + 8 * varB) * W_cap) +
      (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap) := by
    rw [hNormEq ⟨k + 1, Nat.succ_lt_succ hk⟩, hNormEq ⟨k, Nat.lt_succ_of_lt hk⟩]
    have hD0 : |egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ a isIm * (b2 (k + 1) * b3 (k + 1)) -
        egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm * (b2 k * b3 k)| ≤
        M_whStep + 2 * varB * M_whTot := by
      have hM := df_abs_mul_step_diff_le (f0 := b2 k * b3 k) (f1 := b2 (k + 1) * b3 (k + 1))
        (g0 := egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm)
        (g1 := egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ a isIm)
      rw [mul_comm _ (b2 (k + 1) * b3 (k + 1)), mul_comm _ (b2 k * b3 k)]
      have hf1 : |b2 (k + 1) * b3 (k + 1)| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg (hb2 (k + 1)).1 (hb3 (k + 1)).1)]
        exact df_mul_le_one (hb2 (k + 1)).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2
      have hfd := df_prod2_sig_step_diff_le (hb2 k).1 (hb2 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar2 hVar3
      have t1 := (mul_le_mul hf1 hWhStep (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      have t2 := mul_le_mul hfd hWhTot (abs_nonneg _) (by linarith : 0 ≤ 2 * varB)
      linarith
    have hMulRho : ∀ {b0 b1 g0 g1 : ℝ}, 0 ≤ b0 → b0 ≤ 1 → 0 ≤ b1 → b1 ≤ 1 → |b1 - b0| ≤ varB →
        |g0| ≤ 3 * W_cap →
        |g1 - g0| ≤ T_max * B_aff + (4 * Δ_max + varB) * W_cap →
        |ρ1 (k + 1) * (b1 * g1) - ρ1 k * (b0 * g0)| ≤
          (ρ_next_max / (n : ℝ)) * (T_max * B_aff + (4 * Δ_max + 4 * varB) * W_cap) +
          (u_max / ((n : ℝ) ^ 2)) * (3 * W_cap) := by
      intro b0 b1 g0 g1 hb00 hb01 hb10 hb11 hbd hg0 hgd
      have hM1 := df_abs_mul_step_diff_le (f0 := ρ1 k) (f1 := ρ1 (k + 1)) (g0 := b0 * g0) (g1 := b1 * g1)
      have hM2 := df_abs_mul_step_diff_le (f0 := b0) (f1 := b1) (g0 := g0) (g1 := g1)
      have hBg : |b1 * g1 - b0 * g0| ≤ T_max * B_aff + (4 * Δ_max + 4 * varB) * W_cap := by
        have t1 := (mul_le_mul (le_of_eq_of_le (abs_of_nonneg hb10) hb11) hgd (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
        have t2 := mul_le_mul hbd hg0 (abs_nonneg _) hVar0
        linarith
      have hB0g : |b0 * g0| ≤ 3 * W_cap := by
        rw [abs_mul, abs_of_nonneg hb00]
        exact (mul_le_mul hb01 hg0 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      have s1 := mul_le_mul (le_of_eq_of_le (abs_of_nonneg hρNext0) hρNextB) hBg (abs_nonneg _) (div_nonneg hρMax0 hnPos.le)
      have s2 := mul_le_mul (le_of_eq_of_le (abs_of_nonneg hρDiff.1) hρDiff.2) hB0g (abs_nonneg _) (div_nonneg huMax0 (sq_nonneg _))
      linarith
    have hD3 := hMulRho (hb2 k).1 (hb2 k).2 (hb2 (k + 1)).1 (hb2 (k + 1)).2 hVar2 hA3 hD3_in
    have hD2 := hMulRho (hb3 k).1 (hb3 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar3 hA2 hD2_in
    set X0 := egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ a isIm * (b2 (k + 1) * b3 (k + 1)) -
      egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm * (b2 k * b3 k)
    set X3 := ρ1 (k + 1) * (b2 (k + 1) * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st') -
      ρ1 k * (b2 k * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)
    set X2 := ρ1 (k + 1) * (b3 (k + 1) * ∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
      ρ1 k * (b3 k * ∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)
    refine le_trans (b := |(X0 + X3) + X2|) (le_of_eq (congrArg abs (by dsimp only [X0, X3, X2]; ring))) ?_
    have hComb : (M_whStep + 2 * varB * M_whTot) +
        ((ρ_next_max / (n : ℝ)) * (T_max * B_aff + (4 * Δ_max + 4 * varB) * W_cap) +
          (u_max / ((n : ℝ) ^ 2)) * (3 * W_cap)) +
        ((ρ_next_max / (n : ℝ)) * (T_max * B_aff + (4 * Δ_max + 4 * varB) * W_cap) +
          (u_max / ((n : ℝ) ^ 2)) * (3 * W_cap)) =
        M_whStep + 2 * varB * M_whTot +
        (ρ_next_max / (n : ℝ)) * (2 * T_max * B_aff + (8 * Δ_max + 8 * varB) * W_cap) +
        (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap) := by ring
    linarith [abs_add_le (X0 + X3) X2, abs_add_le X0 X3, hD0, hD3, hD2, hComb]
  have hSplit := df_inv_qDen_step_diff_le (hQDenPos k) (hQDenPos (k + 1))
    (x0 := egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃ a isIm)
    (x1 := egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₂ σ₃ a isIm)
  have hRatDiff : |qDen k / qDen (k + 1) - 1| ≤ 4 * Δ_max := by
    rw [abs_of_nonneg (by linarith [hRat2.2.2.2.1])]
    linarith [hRat2.2.2.2.2, hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
  have hRem := mul_le_mul hRatDiff hCur (abs_nonneg _) (by linarith : 0 ≤ 4 * Δ_max)
  have hAlg : (M_whStep + 2 * varB * M_whTot +
      (ρ_next_max / (n : ℝ)) * (2 * T_max * B_aff + (8 * Δ_max + 8 * varB) * W_cap) +
      (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap)) +
      (4 * Δ_max) * (M_whTot + (ρ_next_max / (n : ℝ)) * (6 * W_cap)) =
      M_whStep + (4 * Δ_max + 2 * varB) * M_whTot +
      (ρ_next_max / (n : ℝ)) * (2 * T_max * B_aff + (32 * Δ_max + 8 * varB) * W_cap) +
      (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap) := by ring
  linarith

/-- **EXACT `TSHat` CONDITIONAL-`L¹` STEP-DIFFERENCE BOUND (`A_step` FOR `Ŝ_k`)**! -/
lemma egloTSHat_norm_condExp_abs_diff_le {n N k R0 M_dir RB2 D₀ m : ℕ} (hn3 : 3 ≤ n) (hR0 : 0 < R0)
    (hR0RB2 : R0 ≤ RB2) (hm : 0 < m) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0, ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {W_cap R1_max H_sl_max P_thin_max Δ_max varB M_whTot M_whStep ρ_next_max u_max : ℝ}
    (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPtNN : 0 ≤ P_thin_max) (hΔ1 : 2 * Δ_max ≤ 1)
    (hρMax0 : 0 ≤ ρ_next_max) (huMax0 : 0 ≤ u_max)
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (hWhTot : |egloWhRhoHat (N := N) (by omega : 0 < n) R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
      (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm| ≤ M_whTot)
    (hWhStep : |egloWhRhoHat (N := N) (by omega : 0 < n) R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
      (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ a isIm -
      egloWhRhoHat (N := N) (by omega : 0 < n) R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
      (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm| ≤ M_whStep)
    (hρNextLe : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n (k + 1) c₁ ≤ ρ_next_max)
    (hU1Le : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₁ ≤ u_max)
    (hR1 : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1_max)
    (hSl : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      (u ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂ ∨
       u ∈ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃) →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st u + band3DelProb spec k st u ≤ H_sl_max ∧
      pThinOfState spec k st u ≤ P_thin_max)
    (hB0Le : egloBTrip (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ W_cap)
    (hOpenWt3 : egloT3 (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ *
      (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃).card : ℝ) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpenWt2 : (∑ ij : Fin m × Fin m,
      egloT2 (by omega : 0 < n) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hΔLe : ∀ c ∈ ({c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (σ₂ σ₃ : Band1StateSig R0)
    (hVar2 : |band1SigProbStep M_dir n (k + 1) c₂ σ₂ - band1SigProbStep M_dir n k c₂ σ₂| ≤ varB)
    (hVar3 : |band1SigProbStep M_dir n (k + 1) B₃.cell σ₃ - band1SigProbStep M_dir n k B₃.cell σ₃| ≤ varB) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₂ * qSl t B₃.cell
    μ.condExp ℱ k (fun ω' =>
      |(1 / qDen (k + 1)) *
        (egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
            (pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₂ σ₃ a isIm -
         egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
            (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃ a isIm)|) ω ≤
      M_whStep + (4 * Δ_max + 2 * varB) * M_whTot +
      (ρ_next_max / (n : ℝ)) *
        ((12 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) +
          32 * Δ_max + 8 * varB) * W_cap) +
      (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap) := by
  intro hn spec μ ℱ qSl qDen
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hFib : μ.fiberProb ℱ k ω ≠ 0 := by
    have hLe : μ.prob ω ≤ μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      have hT : μ.prob ω = if ℱ.hist k ω = ℱ.hist k ω then μ.prob ω else 0 := by simp
      rw [hT]; exact Finset.single_le_sum (f := fun ω' => if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
    linarith
  have hQPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
  have hQDenPos : ∀ t, 0 < qDen t := fun t => mul_pos (hQPos t c₂) (hQPos t B₃.cell)
  have hB0 : 0 ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃
  set st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
  have hΔSum1 :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) * Real.log (n : ℝ) +
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell) * Real.log (n : ℝ) ≤ 1 := by
    linarith [hΔLe c₂ (by simp), hΔLe B₃.cell (by simp), hΔ1]
  have hRat2 := concreteQSlHatGen_prod2_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c₂ B₃.cell hΔSum1
  dsimp only at hRat2
  have hΔ0 : 0 ≤ Δ_max := by linarith [hRat2.1, hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
  have hΔEach1 : Δ_max ≤ 1 := by linarith
  have hVar0 : 0 ≤ varB := le_trans (abs_nonneg _) hVar2
  have hRate0 : 0 ≤ (Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max := by positivity
  let ρ1 : ℕ → ℝ := fun t => unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) n t c₁ / (n : ℝ)
  have hρSub : ρ1 (k + 1) - ρ1 k = unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₁ / ((n : ℝ) ^ 2) := unifiedStepCellDensity_step_sub hn c₁
  have hU10 : 0 ≤ unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₁ := unifiedStageCellVelGen_nonneg _ _ _ _ _
  have hρDiff : 0 ≤ ρ1 (k + 1) - ρ1 k ∧ ρ1 (k + 1) - ρ1 k ≤ u_max / ((n : ℝ) ^ 2) := by
    rw [hρSub]; exact ⟨div_nonneg hU10 (sq_nonneg _), div_le_div_of_nonneg_right hU1Le (sq_nonneg _)⟩
  have hρNext0 : 0 ≤ ρ1 (k + 1) := div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ n (k + 1) c₁) hnPos.le
  have hρCur0 : 0 ≤ ρ1 k := div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ n k c₁) hnPos.le
  have hρNextB : ρ1 (k + 1) ≤ ρ_next_max / (n : ℝ) := div_le_div_of_nonneg_right hρNextLe hnPos.le
  have hρCurB : ρ1 k ≤ ρ_next_max / (n : ℝ) := le_trans (by linarith [hρDiff.1]) hρNextB
  let wt : (Fin n × Fin n) → ℝ := egloCharWeight D₀ a isIm
  have hwt : ∀ v, |wt v| ≤ 1 := egloCharWeight_abs_le_one D₀ a isIm
  let b2 := fun t => band1SigProbStep M_dir n t c₂ σ₂
  let b3 := fun t => band1SigProbStep M_dir n t B₃.cell σ₃
  have hb2 : ∀ t, 0 ≤ b2 t ∧ b2 t ≤ 1 := fun _ => band1SigProbStep_bounds c₂ σ₂
  have hb3 : ∀ t, 0 ≤ b3 t ∧ b3 t ≤ 1 := fun _ => band1SigProbStep_bounds B₃.cell σ₃
  let U : (c : PaperRefinedCell R0) → (A : Finset (Fin n × Fin n)) → (σ : Band1StateSig R0) →
      ℕ → FullProcessState n (PaperBand1LineIdx n R0) → ℝ := fun c A σ t s =>
    weightedStateOpenCount wt s A σ / qSl t c - (if false then (A.card : ℝ) * band1SigProbStep M_dir n t c σ else 0)
  have hNormEq : ∀ (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) (t : Fin (N + 1)),
      egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 t (pathPrefix ω' t) c₁ c₂ B₃ σ₂ σ₃ a isIm / qDen t.1 =
      egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 t (pathPrefix ω' t) c₁ c₂ B₃ a isIm * (b2 t.1 * b3 t.1) +
      ρ1 t.1 * (b2 t.1 * (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ t.1 (ω' t))) +
      ρ1 t.1 * (b3 t.1 * (∑ ij : Fin m × Fin m,
        egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ t.1 (ω' t))) := by
    intro ω' t
    have hLast : pathPrefix ω' t (Fin.last t.1) = ω' t := rfl
    unfold egloTSHat; dsimp only [qDen, qSl, ρ1, b2, b3, U, wt]; rw [hLast]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, Bool.false_eq_true, ↓reduceIte, sub_zero]
    set q2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t.1 c₂
    set q3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t.1 B₃.cell
    have hq2 : q2 ≠ 0 := (Real.exp_pos _).ne'; have hq3 : q3 ≠ 0 := (Real.exp_pos _).ne'
    have hS2 : (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          (weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' t) (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ / q2)) =
        (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          egloQHat hn R0 M_dir hm D₀ (ω' t) ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm) / q2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ij _ => by rw [mul_div_assoc]; rfl
    have hQ3Eq : weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' t) (microSubCellPts hn R0 M_dir hm B₃) σ₃ =
        egloQHat hn R0 M_dir hm D₀ (ω' t) B₃ σ₃ a isIm := rfl
    rw [hS2, hQ3Eq]; field_simp [hq2, hq3] <;> ring
  have hT3NN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    unfold egloT3; dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg hB0 (Nat.cast_nonneg _)
  have hW3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) =
      egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]
    exact egloT3_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hW2 : (∑ ij : Fin m × Fin m, |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    rw [← sum_egloT2_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃]
    exact Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_right (abs_egloT2Hat_le_egloT2 hn hm a isIm c₁ _ B₃) (Nat.cast_nonneg _)
  have hW3Cap : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ W_cap := hW3.le.trans hB0Le
  have hW2Cap : (∑ ij : Fin m × Fin m, |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ W_cap := hW2.trans hB0Le
  have hO3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ 2 * W_cap * qSl k B₃.cell := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]; exact hOpenWt3
  have hO2 : (∑ ij : Fin m × Fin m, |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ 2 * W_cap * qSl k c₂ :=
    (Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_right (abs_egloT2Hat_le_egloT2 hn hm a isIm c₁ _ B₃) (Nat.cast_nonneg _)).trans hOpenWt2
  have hA3 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 wt hwt false B₃.cell
    (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) (fun _ => microSubCellPts hn R0 M_dir hm B₃) st hW3Cap hO3 σ₃
  have hA2 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 wt hwt false c₂
    (fun ij : Fin m × Fin m => egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) st hW2Cap hO2 σ₂
  dsimp only at hA3 hA2
  set C_det : ℝ := M_whStep + (4 * Δ_max + 2 * varB) * M_whTot +
    (ρ_next_max / (n : ℝ)) * ((24 * Δ_max + 6 * varB) * W_cap) +
    (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap)
  have hFibBound : ∀ ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0),
      ℱ.hist k ω' = ℱ.hist k ω →
      |(1 / qDen (k + 1)) *
        (egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
            (pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₂ σ₃ a isIm -
         egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
            (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃ a isIm)| ≤
      (ρ_next_max / (n : ℝ)) *
        |(∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
         (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)| +
      (ρ_next_max / (n : ℝ)) *
        |(∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
         (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)| +
      C_det := by
    intro ω' hH
    have hEqAt : ∀ (j : ℕ) (hj : j ≤ k), ω' ⟨j, Nat.lt_succ_of_le (le_trans hj hk.le)⟩ = ω ⟨j, Nat.lt_succ_of_le (le_trans hj hk.le)⟩ :=
      fun j hj => congrFun hH ⟨j, by omega⟩
    have hEqK : ω' ⟨k, Nat.lt_succ_of_le hk.le⟩ = st := hEqAt k le_rfl
    have hWhK : egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm =
        egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm := by
      unfold egloWhRhoHat; refine Finset.sum_congr rfl fun j _ => ?_
      have hJ : pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ =
          pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := hEqAt j.1 (Nat.le_of_lt j.2)
      simp only [hJ]
    have hWhK1 : egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ a isIm =
        egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ a isIm := by
      unfold egloWhRhoHat; refine Finset.sum_congr rfl fun j _ => ?_
      have hJ : pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ =
          pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := hEqAt j.1 (Nat.le_of_lt_succ j.2)
      simp only [hJ]
    set st' := ω' ⟨k + 1, Nat.succ_lt_succ hk⟩
    have hSplit := df_inv_qDen_step_diff_le (hQDenPos k) (hQDenPos (k + 1))
      (x0 := egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃ a isIm)
      (x1 := egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₂ σ₃ a isIm)
    have hRatDiff : |qDen k / qDen (k + 1) - 1| ≤ 4 * Δ_max := by
      rw [abs_of_nonneg (by linarith [hRat2.2.2.2.1])]
      linarith [hRat2.2.2.2.2, hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
    have hMwh0 : 0 ≤ M_whTot := le_trans (abs_nonneg _) hWhTot
    have hCur : |egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃ a isIm / qDen k| ≤
        M_whTot + (ρ_next_max / (n : ℝ)) * (6 * W_cap) := by
      rw [hNormEq ω' ⟨k, Nat.lt_succ_of_lt hk⟩, hWhK, hEqK]
      set z0 := egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm * (b2 k * b3 k)
      set z3 := ρ1 k * (b2 k * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)
      set z2 := ρ1 k * (b3 k * ∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)
      have p0 : |z0| ≤ M_whTot := by
        dsimp only [z0]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb2 k).1 (hb3 k).1)]
        exact (mul_le_mul hWhTot (df_mul_le_one (hb2 k).2 (hb3 k).1 (hb3 k).2) (mul_nonneg (hb2 k).1 (hb3 k).1) hMwh0).trans (le_of_eq (mul_one _))
      have p3 : |z3| ≤ (ρ_next_max / (n : ℝ)) * (3 * W_cap) := by
        dsimp only [z3]; rw [abs_mul, abs_of_nonneg hρCur0, abs_mul, abs_of_nonneg (hb2 k).1]
        exact mul_le_mul hρCurB ((mul_le_mul (hb2 k).2 hA3 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _)))
          (mul_nonneg (hb2 k).1 (abs_nonneg _)) (div_nonneg hρMax0 hnPos.le)
      have p2 : |z2| ≤ (ρ_next_max / (n : ℝ)) * (3 * W_cap) := by
        dsimp only [z2]; rw [abs_mul, abs_of_nonneg hρCur0, abs_mul, abs_of_nonneg (hb3 k).1]
        exact mul_le_mul hρCurB ((mul_le_mul (hb3 k).2 hA2 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _)))
          (mul_nonneg (hb3 k).1 (abs_nonneg _)) (div_nonneg hρMax0 hnPos.le)
      linarith [abs_add_le (z0 + z3) z2, abs_add_le z0 z3]
    have hRem := mul_le_mul hRatDiff hCur (abs_nonneg _) (by linarith : 0 ≤ 4 * Δ_max)
    have hMulRho : ∀ {b0 b1 g0 g1 : ℝ}, 0 ≤ b0 → b0 ≤ 1 → 0 ≤ b1 → b1 ≤ 1 → |b1 - b0| ≤ varB →
        |g0| ≤ 3 * W_cap →
        |ρ1 (k + 1) * (b1 * g1) - ρ1 k * (b0 * g0)| ≤
          (ρ_next_max / (n : ℝ)) * (|g1 - g0| + 3 * varB * W_cap) +
          (u_max / ((n : ℝ) ^ 2)) * (3 * W_cap) := by
      intro b0 b1 g0 g1 hb00 hb01 hb10 hb11 hbd hg0
      have hM1 := df_abs_mul_step_diff_le (f0 := ρ1 k) (f1 := ρ1 (k + 1)) (g0 := b0 * g0) (g1 := b1 * g1)
      have hM2 := df_abs_mul_step_diff_le (f0 := b0) (f1 := b1) (g0 := g0) (g1 := g1)
      have hBg : |b1 * g1 - b0 * g0| ≤ |g1 - g0| + 3 * varB * W_cap := by
        have t1 := (mul_le_mul_of_nonneg_right (le_of_eq_of_le (abs_of_nonneg hb10) hb11) (abs_nonneg (g1 - g0))).trans (le_of_eq (one_mul _))
        have t2 := mul_le_mul hbd hg0 (abs_nonneg _) hVar0
        linarith
      have hB0g : |b0 * g0| ≤ 3 * W_cap := by
        rw [abs_mul, abs_of_nonneg hb00]
        exact (mul_le_mul hb01 hg0 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      have s1 := mul_le_mul (le_of_eq_of_le (abs_of_nonneg hρNext0) hρNextB) hBg (abs_nonneg _) (div_nonneg hρMax0 hnPos.le)
      have s2 := mul_le_mul (le_of_eq_of_le (abs_of_nonneg hρDiff.1) hρDiff.2) hB0g (abs_nonneg _) (div_nonneg huMax0 (sq_nonneg _))
      linarith
    have hND : |egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₂ σ₃ a isIm / qDen (k + 1) -
        egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃ a isIm / qDen k| ≤
        M_whStep + 2 * varB * M_whTot +
        (ρ_next_max / (n : ℝ)) *
          |(∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st') -
           (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)| +
        (ρ_next_max / (n : ℝ)) *
          |(∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
           (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)| +
        (ρ_next_max / (n : ℝ)) * (6 * varB * W_cap) +
        (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap) := by
      rw [hNormEq ω' ⟨k + 1, Nat.succ_lt_succ hk⟩, hNormEq ω' ⟨k, Nat.lt_succ_of_lt hk⟩, hWhK1, hWhK, hEqK]
      have hD0 : |egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ a isIm * (b2 (k + 1) * b3 (k + 1)) -
          egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm * (b2 k * b3 k)| ≤
          M_whStep + 2 * varB * M_whTot := by
        have hM := df_abs_mul_step_diff_le (f0 := b2 k * b3 k) (f1 := b2 (k + 1) * b3 (k + 1))
          (g0 := egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm)
          (g1 := egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ a isIm)
        rw [mul_comm _ (b2 (k + 1) * b3 (k + 1)), mul_comm _ (b2 k * b3 k)]
        have hf1 : |b2 (k + 1) * b3 (k + 1)| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg (hb2 (k + 1)).1 (hb3 (k + 1)).1)]
          exact df_mul_le_one (hb2 (k + 1)).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2
        have hfd := df_prod2_sig_step_diff_le (hb2 k).1 (hb2 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar2 hVar3
        have t1 := (mul_le_mul hf1 hWhStep (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
        have t2 := mul_le_mul hfd hWhTot (abs_nonneg _) (by linarith : 0 ≤ 2 * varB)
        linarith
      have hD3 := hMulRho (g1 := ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st')
        (hb2 k).1 (hb2 k).2 (hb2 (k + 1)).1 (hb2 (k + 1)).2 hVar2 hA3
      have hD2 := hMulRho (g1 := ∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st')
        (hb3 k).1 (hb3 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar3 hA2
      set X0 := egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩ (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ a isIm * (b2 (k + 1) * b3 (k + 1)) -
        egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm * (b2 k * b3 k)
      set X3 := ρ1 (k + 1) * (b2 (k + 1) * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st') -
        ρ1 k * (b2 k * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)
      set X2 := ρ1 (k + 1) * (b3 (k + 1) * ∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
        ρ1 k * (b3 k * ∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)
      have hD3' : |X3| ≤ (ρ_next_max / (n : ℝ)) *
            (|(∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st') -
              (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)| +
              3 * varB * W_cap) +
          (u_max / ((n : ℝ) ^ 2)) * (3 * W_cap) := hD3
      have hD2' : |X2| ≤ (ρ_next_max / (n : ℝ)) *
            (|(∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
              (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)| +
              3 * varB * W_cap) +
          (u_max / ((n : ℝ) ^ 2)) * (3 * W_cap) := hD2
      refine le_trans (b := |(X0 + X3) + X2|) (le_of_eq (congrArg abs (by dsimp only [X0, X3, X2]; ring))) ?_
      rw [mul_add] at hD3' hD2'
      have hComb : (ρ_next_max / (n : ℝ)) * (3 * varB * W_cap) +
          (ρ_next_max / (n : ℝ)) * (3 * varB * W_cap) =
          (ρ_next_max / (n : ℝ)) * (6 * varB * W_cap) := by ring
      have hComb2 : (u_max / ((n : ℝ) ^ 2)) * (3 * W_cap) +
          (u_max / ((n : ℝ) ^ 2)) * (3 * W_cap) =
          (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap) := by ring
      linarith [abs_add_le (X0 + X3) X2, abs_add_le X0 X3, hD0, hD3', hD2', hComb, hComb2]
    have hAlgF : (M_whStep + 2 * varB * M_whTot +
        (ρ_next_max / (n : ℝ)) * (6 * varB * W_cap) +
        (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap)) +
        (4 * Δ_max) * (M_whTot + (ρ_next_max / (n : ℝ)) * (6 * W_cap)) =
        C_det := by dsimp only [C_det]; ring
    linarith
  have hCondLe : μ.condExp ℱ k (fun ω' =>
      |(1 / qDen (k + 1)) *
        (egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
            (pathPrefix ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₂ σ₃ a isIm -
         egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
            (pathPrefix ω' ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ σ₂ σ₃ a isIm)|) ω ≤
      μ.condExp ℱ k (fun ω' =>
        (ρ_next_max / (n : ℝ)) *
          |(∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
           (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)| +
        (ρ_next_max / (n : ℝ)) *
          |(∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
           (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)| +
        C_det) ω := by
    unfold FinProbSpace.condExp
    rw [if_neg hFib, if_neg hFib]
    have hFibPos : 0 < μ.fiberProb ℱ k ω := lt_of_le_of_ne (Finset.sum_nonneg fun ω' _ => by
      split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Ne.symm hFib)
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω' _ => ?_) hFibPos.le
    by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
    · rw [if_pos hH, if_pos hH]
      exact mul_le_mul_of_nonneg_left (hFibBound ω' hH) (μ.prob_nonneg ω')
    · rw [if_neg hH, if_neg hH]
  rw [μ.condExp_add ℱ k, μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k, μ.condExp_const_mul ℱ k,
      μ.condExp_const ℱ k C_det ω hFib] at hCondLe
  have hC3 := weightedSum_egloNormFactor_condExp_abs_diff_le hn3 hR0 hR0RB2 hk hC0 huMax heta1 wt hwt false B₃.cell
    (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) (fun _ => microSubCellPts hn R0 M_dir hm B₃) ω
    hProb hNotAb hNonempty hSlackAll hR1NN hHslNN hPtNN hΔEach1 hR1
    (fun _ u hu => hSl u (Finset.mem_inter.mp hu).1 (Or.inr (Finset.mem_inter.mp hu).2))
    hW3Cap hO3 (hΔLe B₃.cell (by simp)) σ₃ hVar3
  have hC2 := weightedSum_egloNormFactor_condExp_abs_diff_le hn3 hR0 hR0RB2 hk hC0 huMax heta1 wt hwt false c₂
    (fun ij : Fin m × Fin m => egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) ω hProb hNotAb hNonempty hSlackAll
    hR1NN hHslNN hPtNN hΔEach1 hR1
    (fun ij u hu => hSl u (Finset.mem_inter.mp hu).1 (Or.inl (microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ (Finset.mem_inter.mp hu).2)))
    hW2Cap hO2 (hΔLe c₂ (by simp)) σ₂ hVar2
  have hC3' : μ.condExp ℱ k (fun ω' =>
      |(∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
       (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)|) ω ≤
      (6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
        W_cap := hC3
  have hC2' : μ.condExp ℱ k (fun ω' =>
      |(∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
       (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)|) ω ≤
      (6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
        W_cap := hC2
  dsimp only [C_det] at hCondLe
  have hM3 := mul_le_mul_of_nonneg_left hC3' (div_nonneg hρMax0 hnPos.le)
  have hM2 := mul_le_mul_of_nonneg_left hC2' (div_nonneg hρMax0 hnPos.le)
  have hAlg : (ρ_next_max / (n : ℝ)) *
        ((6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
          W_cap) +
      (ρ_next_max / (n : ℝ)) *
        ((6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
          W_cap) +
      (M_whStep + (4 * Δ_max + 2 * varB) * M_whTot +
        (ρ_next_max / (n : ℝ)) * ((24 * Δ_max + 6 * varB) * W_cap) +
        (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap)) =
      M_whStep + (4 * Δ_max + 2 * varB) * M_whTot +
      (ρ_next_max / (n : ℝ)) *
        ((12 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) +
          32 * Δ_max + 8 * varB) * W_cap) +
      (u_max / ((n : ℝ) ^ 2)) * (6 * W_cap) := by ring
  linarith

private lemma df_prod3_sig_step_diff_le {a0 a1 b0 b1 c0 c1 varB : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : a0 ≤ 1) (hb0 : 0 ≤ b0) (hb1 : b0 ≤ 1) (hb10 : 0 ≤ b1) (hb11 : b1 ≤ 1)
    (hc0 : 0 ≤ c1) (hc1 : c1 ≤ 1)
    (hVa : |a1 - a0| ≤ varB) (hVb : |b1 - b0| ≤ varB) (hVc : |c1 - c0| ≤ varB) :
    |a1 * b1 * c1 - a0 * b0 * c0| ≤ 3 * varB := by
  have hV0 : 0 ≤ varB := le_trans (abs_nonneg _) hVa
  have hAB := df_prod2_sig_step_diff_le ha0 ha1 hb10 hb11 hVa hVb
  have hM := df_abs_mul_step_diff_le (f0 := a0 * b0) (f1 := a1 * b1) (g0 := c0) (g1 := c1)
  have hId : a1 * b1 * c1 - a0 * b0 * c0 = (a1 * b1 - a0 * b0) * c1 + (a0 * b0) * (c1 - c0) := by ring
  rw [hId]
  have t1 : |(a1 * b1 - a0 * b0) * c1| ≤ 2 * varB := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact (mul_le_mul hAB hc1 hc0 (by linarith)).trans (le_of_eq (mul_one _))
  have t2 : |(a0 * b0) * (c1 - c0)| ≤ varB := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg ha0 hb0)]
    exact (mul_le_mul (df_mul_le_one ha1 hb0 hb1) hVc (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  linarith [abs_add_le ((a1 * b1 - a0 * b0) * c1) ((a0 * b0) * (c1 - c0))]

/-- **SLIVER-SAFE `TR` NORMALIZED AFFECTED-SET INCREMENT BOUND (`B_norm` FOR `R_k`)**! -/
lemma egloTR_norm_step_diff_le_wt {n k R0 M_dir RB2 m : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (st st' : FullProcessState n (PaperBand1LineIdx n R0)) (hSubOpen : st'.openSet ⊆ st.openSet)
    {W_cap B_aff T_max Δ_max varB : ℝ}
    (hTmax0 : 0 ≤ T_max) (hΔ1 : 3 * Δ_max ≤ 1)
    (hAff1 : ((cellAffectedSet st st' (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁)).card : ℝ) /
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c₁ ≤ B_aff)
    (hAff2 : ((cellAffectedSet st st' (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂)).card : ℝ) /
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ ≤ B_aff)
    (hAff3 : ((cellAffectedSet st st' (paperRefinedCellPts (by omega : 0 < n) R0 M_dir B₃.cell)).card : ℝ) /
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell ≤ B_aff)
    (hB0Le : egloBTrip (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ W_cap)
    (hOpenWt3 : egloT3 (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ *
      ((st.openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃).card : ℝ) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpenWt2 : (∑ ij : Fin m × Fin m,
      egloT2 (by omega : 0 < n) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((st.openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOpenWt1 : (∑ ij : Fin m × Fin m,
      egloT1 (by omega : 0 < n) R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        ((st.openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₁)
    (hT3Le : egloT3 (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ T_max)
    (hT2Le : ∀ ij : Fin m × Fin m, egloT2 (by omega : 0 < n) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ ≤ T_max)
    (hT1Le : ∀ ij : Fin m × Fin m, egloT1 (by omega : 0 < n) R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ ≤ T_max)
    (hΔLe : ∀ c ∈ ({c₁, c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (σ₁ σ₂ σ₃ : Band1StateSig R0)
    (hVar1 : |band1SigProbStep M_dir n (k + 1) c₁ σ₁ - band1SigProbStep M_dir n k c₁ σ₁| ≤ varB)
    (hVar2 : |band1SigProbStep M_dir n (k + 1) c₂ σ₂ - band1SigProbStep M_dir n k c₂ σ₂| ≤ varB)
    (hVar3 : |band1SigProbStep M_dir n (k + 1) B₃.cell σ₃ - band1SigProbStep M_dir n k B₃.cell σ₃| ≤ varB) :
    let hn : 0 < n := by omega
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₁ * qSl t c₂ * qSl t B₃.cell
    |(1 / qDen (k + 1)) *
      (egloTR hn R0 M_dir RB2 hm C0 uMax eta1 (k + 1) st' c₁ c₂ B₃ σ₁ σ₂ σ₃ -
       egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃)| ≤
      3 * T_max * B_aff + (72 * Δ_max + 24 * varB) * W_cap := by
  intro hn qSl qDen
  have hQPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
  have hQDenPos : ∀ t, 0 < qDen t := fun t => mul_pos (mul_pos (hQPos t c₁) (hQPos t c₂)) (hQPos t B₃.cell)
  have hB0 : 0 ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hWcap0 : 0 ≤ W_cap := le_trans hB0 hB0Le
  have hΔSum1 :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₁ -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁) * Real.log (n : ℝ) +
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) * Real.log (n : ℝ) +
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell) * Real.log (n : ℝ) ≤ 1 := by
    linarith [hΔLe c₁ (by simp), hΔLe c₂ (by simp), hΔLe B₃.cell (by simp), hΔ1]
  have hRat3 := concreteQSlHatGen_prod3_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c₁ c₂ B₃.cell hΔSum1
  dsimp only at hRat3
  have hΔ0 : 0 ≤ Δ_max := by linarith [hRat3.1, hΔLe c₁ (by simp), hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
  have hΔEach1 : Δ_max ≤ 1 := by linarith
  have hVar0 : 0 ≤ varB := le_trans (abs_nonneg _) hVar1
  let b1 := fun t => band1SigProbStep M_dir n t c₁ σ₁
  let b2 := fun t => band1SigProbStep M_dir n t c₂ σ₂
  let b3 := fun t => band1SigProbStep M_dir n t B₃.cell σ₃
  have hb1 : ∀ t, 0 ≤ b1 t ∧ b1 t ≤ 1 := fun _ => band1SigProbStep_bounds c₁ σ₁
  have hb2 : ∀ t, 0 ≤ b2 t ∧ b2 t ≤ 1 := fun _ => band1SigProbStep_bounds c₂ σ₂
  have hb3 : ∀ t, 0 ≤ b3 t ∧ b3 t ≤ 1 := fun _ => band1SigProbStep_bounds B₃.cell σ₃
  let U : (c : PaperRefinedCell R0) → (A : Finset (Fin n × Fin n)) → (σ : Band1StateSig R0) →
      ℕ → FullProcessState n (PaperBand1LineIdx n R0) → ℝ := fun c A σ t s =>
    weightedStateOpenCount (fun _ => 1) s A σ / qSl t c - (A.card : ℝ) * band1SigProbStep M_dir n t c σ
  have hNormEq : ∀ t s,
      egloTR hn R0 M_dir RB2 hm C0 uMax eta1 t s c₁ c₂ B₃ σ₁ σ₂ σ₃ / qDen t =
      egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 t * b2 t * b3 t) +
      (b1 t * b2 t) * (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ t s) +
      (b1 t * b3 t) * (∑ ij : Fin m × Fin m,
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ t s) +
      (b2 t * b3 t) * (∑ ij : Fin m × Fin m,
        egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ t s) := by
    intro t s
    have hDQ : ∀ (B : MicroSubCell R0 m) (σ : Band1StateSig R0),
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t s B σ / qSl t B.cell =
          U B.cell (microSubCellPts hn R0 M_dir hm B) σ t s := fun B σ => by
      unfold egloDeltaQ egloQOpen; dsimp only [U, qSl]
      have h1 : weightedStateOpenCount (fun _ => 1) s (microSubCellPts hn R0 M_dir hm B) σ =
          ((stateLabeledOpenSet s (microSubCellPts hn R0 M_dir hm B) σ).card : ℝ) := by
        unfold weightedStateOpenCount; rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]
      set qB := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t B.cell
      have hqB : qB ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hqB]
    unfold egloTR; dsimp only [qDen, qSl, b1, b2, b3]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
    set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c₁
    set q2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c₂
    set q3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t B₃.cell
    have hq1 : q1 ≠ 0 := (Real.exp_pos _).ne'
    have hq2 : q2 ≠ 0 := (Real.exp_pos _).ne'
    have hq3 : q3 ≠ 0 := (Real.exp_pos _).ne'
    have hS2 : (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t s ⟨c₂, ij.1, ij.2⟩ σ₂) / q2 =
        ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ t s := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ij _ => by rw [mul_div_assoc, hDQ]
    have hS1 : (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t s ⟨c₁, ij.1, ij.2⟩ σ₁) / q1 =
        ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ t s := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ij _ => by rw [mul_div_assoc, hDQ]
    have hDQ3 : U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ t s =
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t s B₃ σ₃ / q3 := (hDQ B₃ σ₃).symm
    rw [← hS2, ← hS1, hDQ3]; field_simp [hq1, hq2, hq3]
  have hT3NN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    unfold egloT3; dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg hB0 (Nat.cast_nonneg _)
  have hW3Cap : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ W_cap := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]
    rw [egloT3_mul_card_eq_egloBTrip]; exact hB0Le
  have hW2Cap : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ W_cap := by
    have hEq : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
        ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      rw [← sum_egloT2_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃]
      exact Finset.sum_congr rfl fun ij _ => by rw [abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)]
    rw [hEq]; exact hB0Le
  have hW1Cap : (∑ ij : Fin m × Fin m, |egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤ W_cap := by
    have hEq : (∑ ij : Fin m × Fin m, |egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
        ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      rw [← sum_egloT1_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃]
      exact Finset.sum_congr rfl fun ij _ => by rw [abs_of_nonneg (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)]
    rw [hEq]; exact hB0Le
  have hO3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ 2 * W_cap * qSl k B₃.cell := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]; exact hOpenWt3
  have hO2 : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ 2 * W_cap * qSl k c₂ := by
    have hEq : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) =
        ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) :=
      Finset.sum_congr rfl fun ij _ => by rw [abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)]
    rw [hEq]; exact hOpenWt2
  have hO1 : (∑ ij : Fin m × Fin m, |egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤ 2 * W_cap * qSl k c₁ := by
    have hEq : (∑ ij : Fin m × Fin m, |egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) =
        ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) :=
      Finset.sum_congr rfl fun ij _ => by rw [abs_of_nonneg (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)]
    rw [hEq]; exact hOpenWt1
  have hA3 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 (fun _ => 1) (fun _ => by norm_num) true B₃.cell
    (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) (fun _ => microSubCellPts hn R0 M_dir hm B₃) st hW3Cap hO3 σ₃
  have hA2 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 (fun _ => 1) (fun _ => by norm_num) true c₂
    (fun ij : Fin m × Fin m => egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) st hW2Cap hO2 σ₂
  have hA1 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 (fun _ => 1) (fun _ => by norm_num) true c₁
    (fun ij : Fin m × Fin m => egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) st hW1Cap hO1 σ₁
  have hD3_in := weightedSum_egloNormFactor_step_diff_le hn3 hC0 huMax heta1 (fun _ => 1) (fun _ => by norm_num) true B₃.cell
    (paperRefinedCellPts hn R0 M_dir B₃.cell) (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃)
    (fun _ => microSubCellPts hn R0 M_dir hm B₃) (fun _ _ _ _ h => absurd (Subsingleton.elim _ _) h)
    (fun _ => microSubCellPts_subset_cell hn R0 M_dir hm B₃) st st' hSubOpen hTmax0 hΔEach1
    (fun _ => by rw [abs_of_nonneg hT3NN]; exact hT3Le) hAff3 hW3Cap hO3 (hΔLe B₃.cell (by simp)) σ₃ hVar3
  have hD2_in := weightedSum_egloNormFactor_step_diff_le hn3 hC0 huMax heta1 (fun _ => 1) (fun _ => by norm_num) true c₂
    (paperRefinedCellPts hn R0 M_dir c₂) (fun ij : Fin m × Fin m => egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) (microSubCellPts_pairwiseDisjoint hn hm c₂)
    (fun ij => microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) st st' hSubOpen hTmax0 hΔEach1
    (fun ij => by rw [abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)]; exact hT2Le ij) hAff2 hW2Cap hO2 (hΔLe c₂ (by simp)) σ₂ hVar2
  have hD1_in := weightedSum_egloNormFactor_step_diff_le hn3 hC0 huMax heta1 (fun _ => 1) (fun _ => by norm_num) true c₁
    (paperRefinedCellPts hn R0 M_dir c₁) (fun ij : Fin m × Fin m => egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) (microSubCellPts_pairwiseDisjoint hn hm c₁)
    (fun ij => microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) st st' hSubOpen hTmax0 hΔEach1
    (fun ij => by rw [abs_of_nonneg (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)]; exact hT1Le ij) hAff1 hW1Cap hO1 (hΔLe c₁ (by simp)) σ₁ hVar1
  dsimp only at hA3 hA2 hA1 hD3_in hD2_in hD1_in
  have hCur : |egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ / qDen k| ≤ 10 * W_cap := by
    rw [hNormEq k st]
    set z0 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 k * b2 k * b3 k)
    set z3 := (b1 k * b2 k) * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st
    set z2 := (b1 k * b3 k) * ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st
    set z1 := (b2 k * b3 k) * ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st
    have p0 : |z0| ≤ W_cap := by
      dsimp only [z0]; rw [abs_mul, abs_of_nonneg hB0, abs_of_nonneg (mul_nonneg (mul_nonneg (hb1 k).1 (hb2 k).1) (hb3 k).1)]
      have hP1 : b1 k * b2 k * b3 k ≤ 1 := df_mul_le_one (df_mul_le_one (hb1 k).2 (hb2 k).1 (hb2 k).2) (hb3 k).1 (hb3 k).2
      exact (mul_le_mul hB0Le hP1 (mul_nonneg (mul_nonneg (hb1 k).1 (hb2 k).1) (hb3 k).1) hWcap0).trans (le_of_eq (mul_one _))
    have p3 : |z3| ≤ 3 * W_cap := by
      dsimp only [z3]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb1 k).1 (hb2 k).1)]
      exact (mul_le_mul (df_mul_le_one (hb1 k).2 (hb2 k).1 (hb2 k).2) hA3 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    have p2 : |z2| ≤ 3 * W_cap := by
      dsimp only [z2]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb1 k).1 (hb3 k).1)]
      exact (mul_le_mul (df_mul_le_one (hb1 k).2 (hb3 k).1 (hb3 k).2) hA2 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    have p1 : |z1| ≤ 3 * W_cap := by
      dsimp only [z1]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb2 k).1 (hb3 k).1)]
      exact (mul_le_mul (df_mul_le_one (hb2 k).2 (hb3 k).1 (hb3 k).2) hA1 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    linarith [abs_add_le (z0 + z3 + z2) z1, abs_add_le (z0 + z3) z2, abs_add_le z0 z3]
  have hStep : |egloTR hn R0 M_dir RB2 hm C0 uMax eta1 (k + 1) st' c₁ c₂ B₃ σ₁ σ₂ σ₃ / qDen (k + 1) -
      egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ / qDen k| ≤
      3 * T_max * B_aff + (12 * Δ_max + 24 * varB) * W_cap := by
    rw [hNormEq (k + 1) st', hNormEq k st]
    have hMulB : ∀ {f0 f1 g0 g1 : ℝ}, |f1| ≤ 1 → |f1 - f0| ≤ 2 * varB → |g0| ≤ 3 * W_cap →
        |g1 - g0| ≤ T_max * B_aff + (4 * Δ_max + varB) * W_cap →
        |f1 * g1 - f0 * g0| ≤ T_max * B_aff + (4 * Δ_max + 7 * varB) * W_cap := by
      intro f0 f1 g0 g1 hf1 hfd hg0 hgd
      have hM := df_abs_mul_step_diff_le (f0 := f0) (f1 := f1) (g0 := g0) (g1 := g1)
      have t1 := (mul_le_mul hf1 hgd (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      have t2 := mul_le_mul hfd hg0 (abs_nonneg _) (by linarith : 0 ≤ 2 * varB)
      linarith
    have d0 : |egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 (k + 1) * b2 (k + 1) * b3 (k + 1)) -
        egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 k * b2 k * b3 k)| ≤ 3 * varB * W_cap := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hB0]
      have h3 := df_prod3_sig_step_diff_le (hb1 k).1 (hb1 k).2 (hb2 k).1 (hb2 k).2 (hb2 (k + 1)).1 (hb2 (k + 1)).2
        (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar1 hVar2 hVar3
      have := mul_le_mul hB0Le h3 (abs_nonneg _) hWcap0; linarith
    have d3 := hMulB (by rw [abs_of_nonneg (mul_nonneg (hb1 (k + 1)).1 (hb2 (k + 1)).1)]; exact df_mul_le_one (hb1 (k + 1)).2 (hb2 (k + 1)).1 (hb2 (k + 1)).2)
      (df_prod2_sig_step_diff_le (hb1 k).1 (hb1 k).2 (hb2 (k + 1)).1 (hb2 (k + 1)).2 hVar1 hVar2) hA3 hD3_in
    have d2 := hMulB (by rw [abs_of_nonneg (mul_nonneg (hb1 (k + 1)).1 (hb3 (k + 1)).1)]; exact df_mul_le_one (hb1 (k + 1)).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2)
      (df_prod2_sig_step_diff_le (hb1 k).1 (hb1 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar1 hVar3) hA2 hD2_in
    have d1 := hMulB (by rw [abs_of_nonneg (mul_nonneg (hb2 (k + 1)).1 (hb3 (k + 1)).1)]; exact df_mul_le_one (hb2 (k + 1)).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2)
      (df_prod2_sig_step_diff_le (hb2 k).1 (hb2 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar2 hVar3) hA1 hD1_in
    set X0 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 (k + 1) * b2 (k + 1) * b3 (k + 1)) -
      egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 k * b2 k * b3 k)
    set X3 := (b1 (k + 1) * b2 (k + 1)) * (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st') -
      (b1 k * b2 k) * (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)
    set X2 := (b1 (k + 1) * b3 (k + 1)) * (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
      (b1 k * b3 k) * (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)
    set X1 := (b2 (k + 1) * b3 (k + 1)) * (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st') -
      (b2 k * b3 k) * (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st)
    change |X0| ≤ _ at d0; change |X3| ≤ _ at d3; change |X2| ≤ _ at d2; change |X1| ≤ _ at d1
    refine le_trans (b := |((X0 + X3) + X2) + X1|) (le_of_eq (congrArg abs (by dsimp only [X0, X3, X2, X1]; ring))) ?_
    linarith [abs_add_le ((X0 + X3) + X2) X1, abs_add_le (X0 + X3) X2, abs_add_le X0 X3, d0, d3, d2, d1]
  have hSplit := df_inv_qDen_step_diff_le (hQDenPos k) (hQDenPos (k + 1))
    (x0 := egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃)
    (x1 := egloTR hn R0 M_dir RB2 hm C0 uMax eta1 (k + 1) st' c₁ c₂ B₃ σ₁ σ₂ σ₃)
  have hRatDiff : |qDen k / qDen (k + 1) - 1| ≤ 6 * Δ_max := by
    rw [abs_of_nonneg (by linarith [hRat3.2.2.2.1])]
    linarith [hRat3.2.2.2.2, hΔLe c₁ (by simp), hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
  have hRem := mul_le_mul hRatDiff hCur (abs_nonneg _) (by linarith : 0 ≤ 6 * Δ_max)
  linarith

/-- **SLIVER-SAFE `TR` CONDITIONAL-`L¹` STEP-DIFFERENCE BOUND (`A_step` FOR `R_k`)**! -/
lemma egloTR_norm_condExp_abs_diff_le_wt {n N k R0 M_dir RB2 m : ℕ} (hn3 : 3 ≤ n) (hR0 : 0 < R0)
    (hR0RB2 : R0 ≤ RB2) (hm : 0 < m) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0, ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {W_cap R1_max H_sl_max P_thin_max Δ_max varB : ℝ}
    (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPtNN : 0 ≤ P_thin_max) (hΔ1 : 3 * Δ_max ≤ 1)
    (hR1 : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1_max)
    (hSl : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      (u ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁ ∨
       u ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂ ∨
       u ∈ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃) →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st u + band3DelProb spec k st u ≤ H_sl_max ∧
      pThinOfState spec k st u ≤ P_thin_max)
    (hB0Le : egloBTrip (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ W_cap)
    (hOpenWt3 : egloT3 (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ *
      (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃).card : ℝ) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpenWt2 : (∑ ij : Fin m × Fin m,
      egloT2 (by omega : 0 < n) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOpenWt1 : (∑ ij : Fin m × Fin m,
      egloT1 (by omega : 0 < n) R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤
      2 * W_cap * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₁)
    (hΔLe : ∀ c ∈ ({c₁, c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (σ₁ σ₂ σ₃ : Band1StateSig R0)
    (hVar1 : |band1SigProbStep M_dir n (k + 1) c₁ σ₁ - band1SigProbStep M_dir n k c₁ σ₁| ≤ varB)
    (hVar2 : |band1SigProbStep M_dir n (k + 1) c₂ σ₂ - band1SigProbStep M_dir n k c₂ σ₂| ≤ varB)
    (hVar3 : |band1SigProbStep M_dir n (k + 1) B₃.cell σ₃ - band1SigProbStep M_dir n k B₃.cell σ₃| ≤ varB) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₁ * qSl t c₂ * qSl t B₃.cell
    μ.condExp ℱ k (fun ω' =>
      |(1 / qDen (k + 1)) *
        (egloTR hn R0 M_dir RB2 hm C0 uMax eta1 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₁ σ₂ σ₃ -
         egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃)|) ω ≤
      (18 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) +
       72 * Δ_max + 24 * varB) * W_cap := by
  intro hn spec μ ℱ st qSl qDen
  have hFib : μ.fiberProb ℱ k ω ≠ 0 := by
    have hLe : μ.prob ω ≤ μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      have hT : μ.prob ω = if ℱ.hist k ω = ℱ.hist k ω then μ.prob ω else 0 := by simp
      rw [hT]; exact Finset.single_le_sum (f := fun ω' => if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
    linarith
  have hQPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
  have hQDenPos : ∀ t, 0 < qDen t := fun t => mul_pos (mul_pos (hQPos t c₁) (hQPos t c₂)) (hQPos t B₃.cell)
  have hB0 : 0 ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hWcap0 : 0 ≤ W_cap := le_trans hB0 hB0Le
  have hΔSum1 :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₁ -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁) * Real.log (n : ℝ) +
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) * Real.log (n : ℝ) +
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell) * Real.log (n : ℝ) ≤ 1 := by
    linarith [hΔLe c₁ (by simp), hΔLe c₂ (by simp), hΔLe B₃.cell (by simp), hΔ1]
  have hRat3 := concreteQSlHatGen_prod3_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c₁ c₂ B₃.cell hΔSum1
  dsimp only at hRat3
  have hΔ0 : 0 ≤ Δ_max := by linarith [hRat3.1, hΔLe c₁ (by simp), hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
  have hΔEach1 : Δ_max ≤ 1 := by linarith
  have hVar0 : 0 ≤ varB := le_trans (abs_nonneg _) hVar1
  let b1 := fun t => band1SigProbStep M_dir n t c₁ σ₁
  let b2 := fun t => band1SigProbStep M_dir n t c₂ σ₂
  let b3 := fun t => band1SigProbStep M_dir n t B₃.cell σ₃
  have hb1 : ∀ t, 0 ≤ b1 t ∧ b1 t ≤ 1 := fun _ => band1SigProbStep_bounds c₁ σ₁
  have hb2 : ∀ t, 0 ≤ b2 t ∧ b2 t ≤ 1 := fun _ => band1SigProbStep_bounds c₂ σ₂
  have hb3 : ∀ t, 0 ≤ b3 t ∧ b3 t ≤ 1 := fun _ => band1SigProbStep_bounds B₃.cell σ₃
  let U : (c : PaperRefinedCell R0) → (A : Finset (Fin n × Fin n)) → (σ : Band1StateSig R0) →
      ℕ → FullProcessState n (PaperBand1LineIdx n R0) → ℝ := fun c A σ t s =>
    weightedStateOpenCount (fun _ => 1) s A σ / qSl t c - (A.card : ℝ) * band1SigProbStep M_dir n t c σ
  have hNormEq : ∀ t s,
      egloTR hn R0 M_dir RB2 hm C0 uMax eta1 t s c₁ c₂ B₃ σ₁ σ₂ σ₃ / qDen t =
      egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 t * b2 t * b3 t) +
      (b1 t * b2 t) * (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ t s) +
      (b1 t * b3 t) * (∑ ij : Fin m × Fin m,
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ t s) +
      (b2 t * b3 t) * (∑ ij : Fin m × Fin m,
        egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ t s) := by
    intro t s
    have hDQ : ∀ (B : MicroSubCell R0 m) (σ : Band1StateSig R0),
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t s B σ / qSl t B.cell =
          U B.cell (microSubCellPts hn R0 M_dir hm B) σ t s := fun B σ => by
      unfold egloDeltaQ egloQOpen; dsimp only [U, qSl]
      have h1 : weightedStateOpenCount (fun _ => 1) s (microSubCellPts hn R0 M_dir hm B) σ =
          ((stateLabeledOpenSet s (microSubCellPts hn R0 M_dir hm B) σ).card : ℝ) := by
        unfold weightedStateOpenCount; rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]
      set qB := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t B.cell
      have hqB : qB ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hqB]
    unfold egloTR; dsimp only [qDen, qSl, b1, b2, b3]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
    set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c₁
    set q2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c₂
    set q3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t B₃.cell
    have hq1 : q1 ≠ 0 := (Real.exp_pos _).ne'
    have hq2 : q2 ≠ 0 := (Real.exp_pos _).ne'
    have hq3 : q3 ≠ 0 := (Real.exp_pos _).ne'
    have hS2 : (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t s ⟨c₂, ij.1, ij.2⟩ σ₂) / q2 =
        ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ t s := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ij _ => by rw [mul_div_assoc, hDQ]
    have hS1 : (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t s ⟨c₁, ij.1, ij.2⟩ σ₁) / q1 =
        ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ t s := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ij _ => by rw [mul_div_assoc, hDQ]
    have hDQ3 : U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ t s =
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t s B₃ σ₃ / q3 := (hDQ B₃ σ₃).symm
    rw [← hS2, ← hS1, hDQ3]; field_simp [hq1, hq2, hq3]
  have hT3NN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    unfold egloT3; dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg hB0 (Nat.cast_nonneg _)
  have hW3Cap : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ W_cap := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]
    rw [egloT3_mul_card_eq_egloBTrip]; exact hB0Le
  have hW2Cap : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ W_cap := by
    have hEq : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
        ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      rw [← sum_egloT2_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃]
      exact Finset.sum_congr rfl fun ij _ => by rw [abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)]
    rw [hEq]; exact hB0Le
  have hW1Cap : (∑ ij : Fin m × Fin m, |egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
      ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤ W_cap := by
    have hEq : (∑ ij : Fin m × Fin m, |egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
        ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      rw [← sum_egloT1_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃]
      exact Finset.sum_congr rfl fun ij _ => by rw [abs_of_nonneg (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)]
    rw [hEq]; exact hB0Le
  have hO3 : (∑ _u : Unit, |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| * ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) ≤ 2 * W_cap * qSl k B₃.cell := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, abs_of_nonneg hT3NN]; exact hOpenWt3
  have hO2 : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤ 2 * W_cap * qSl k c₂ := by
    have hEq : (∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) =
        ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) :=
      Finset.sum_congr rfl fun ij _ => by rw [abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)]
    rw [hEq]; exact hOpenWt2
  have hO1 : (∑ ij : Fin m × Fin m, |egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤ 2 * W_cap * qSl k c₁ := by
    have hEq : (∑ ij : Fin m × Fin m, |egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) =
        ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) :=
      Finset.sum_congr rfl fun ij _ => by rw [abs_of_nonneg (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)]
    rw [hEq]; exact hOpenWt1
  have hA3 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 (fun _ => 1) (fun _ => by norm_num) true B₃.cell
    (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) (fun _ => microSubCellPts hn R0 M_dir hm B₃) st hW3Cap hO3 σ₃
  have hA2 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 (fun _ => 1) (fun _ => by norm_num) true c₂
    (fun ij : Fin m × Fin m => egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) st hW2Cap hO2 σ₂
  have hA1 := weightedSum_egloNormFactor_abs_le hn C0 uMax eta1 (fun _ => 1) (fun _ => by norm_num) true c₁
    (fun ij : Fin m × Fin m => egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) st hW1Cap hO1 σ₁
  dsimp only at hA3 hA2 hA1
  simp only [↓reduceIte] at hA3 hA2 hA1
  set C_det : ℝ := (60 * Δ_max + 21 * varB) * W_cap
  have hPt : ∀ ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0),
      |(1 / qDen (k + 1)) *
        (egloTR hn R0 M_dir RB2 hm C0 uMax eta1 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₁ σ₂ σ₃ -
         egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃)| ≤
      |(∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
       (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)| +
      |(∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
       (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)| +
      |(∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) -
       (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st)| +
      C_det := by
    intro ω'; set st' := ω' ⟨k + 1, Nat.succ_lt_succ hk⟩
    have hCur : |egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ / qDen k| ≤ 10 * W_cap := by
      rw [hNormEq k st]
      set z0 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 k * b2 k * b3 k)
      set z3 := (b1 k * b2 k) * ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st
      set z2 := (b1 k * b3 k) * ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st
      set z1 := (b2 k * b3 k) * ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st
      have p0 : |z0| ≤ W_cap := by
        dsimp only [z0]; rw [abs_mul, abs_of_nonneg hB0, abs_of_nonneg (mul_nonneg (mul_nonneg (hb1 k).1 (hb2 k).1) (hb3 k).1)]
        have hP1 : b1 k * b2 k * b3 k ≤ 1 := df_mul_le_one (df_mul_le_one (hb1 k).2 (hb2 k).1 (hb2 k).2) (hb3 k).1 (hb3 k).2
        exact (mul_le_mul hB0Le hP1 (mul_nonneg (mul_nonneg (hb1 k).1 (hb2 k).1) (hb3 k).1) hWcap0).trans (le_of_eq (mul_one _))
      have p3 : |z3| ≤ 3 * W_cap := by
        dsimp only [z3]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb1 k).1 (hb2 k).1)]
        exact (mul_le_mul (df_mul_le_one (hb1 k).2 (hb2 k).1 (hb2 k).2) hA3 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      have p2 : |z2| ≤ 3 * W_cap := by
        dsimp only [z2]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb1 k).1 (hb3 k).1)]
        exact (mul_le_mul (df_mul_le_one (hb1 k).2 (hb3 k).1 (hb3 k).2) hA2 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      have p1 : |z1| ≤ 3 * W_cap := by
        dsimp only [z1]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb2 k).1 (hb3 k).1)]
        exact (mul_le_mul (df_mul_le_one (hb2 k).2 (hb3 k).1 (hb3 k).2) hA1 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      linarith [abs_add_le (z0 + z3 + z2) z1, abs_add_le (z0 + z3) z2, abs_add_le z0 z3]
    have hSplit := df_inv_qDen_step_diff_le (hQDenPos k) (hQDenPos (k + 1))
      (x0 := egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃)
      (x1 := egloTR hn R0 M_dir RB2 hm C0 uMax eta1 (k + 1) st' c₁ c₂ B₃ σ₁ σ₂ σ₃)
    have hRatDiff : |qDen k / qDen (k + 1) - 1| ≤ 6 * Δ_max := by
      rw [abs_of_nonneg (by linarith [hRat3.2.2.2.1])]
      linarith [hRat3.2.2.2.2, hΔLe c₁ (by simp), hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
    have hRem := mul_le_mul hRatDiff hCur (abs_nonneg _) (by linarith : 0 ≤ 6 * Δ_max)
    have hMulB : ∀ {f0 f1 g0 g1 : ℝ}, |f1| ≤ 1 → |f1 - f0| ≤ 2 * varB → |g0| ≤ 3 * W_cap →
        |f1 * g1 - f0 * g0| ≤ |g1 - g0| + 6 * varB * W_cap := by
      intro f0 f1 g0 g1 hf1 hfd hg0
      have hM := df_abs_mul_step_diff_le (f0 := f0) (f1 := f1) (g0 := g0) (g1 := g1)
      have t1 := (mul_le_mul_of_nonneg_right hf1 (abs_nonneg (g1 - g0))).trans (le_of_eq (one_mul _))
      have t2 := mul_le_mul hfd hg0 (abs_nonneg _) (by linarith : 0 ≤ 2 * varB)
      linarith
    have d0 : |egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 (k + 1) * b2 (k + 1) * b3 (k + 1)) -
        egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 k * b2 k * b3 k)| ≤ 3 * varB * W_cap := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hB0]
      have h3 := df_prod3_sig_step_diff_le (hb1 k).1 (hb1 k).2 (hb2 k).1 (hb2 k).2 (hb2 (k + 1)).1 (hb2 (k + 1)).2
        (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar1 hVar2 hVar3
      have := mul_le_mul hB0Le h3 (abs_nonneg _) hWcap0; linarith
    have d3 := hMulB (g1 := ∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st')
      (by rw [abs_of_nonneg (mul_nonneg (hb1 (k + 1)).1 (hb2 (k + 1)).1)]; exact df_mul_le_one (hb1 (k + 1)).2 (hb2 (k + 1)).1 (hb2 (k + 1)).2)
      (df_prod2_sig_step_diff_le (hb1 k).1 (hb1 k).2 (hb2 (k + 1)).1 (hb2 (k + 1)).2 hVar1 hVar2) hA3
    have d2 := hMulB (g1 := ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st')
      (by rw [abs_of_nonneg (mul_nonneg (hb1 (k + 1)).1 (hb3 (k + 1)).1)]; exact df_mul_le_one (hb1 (k + 1)).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2)
      (df_prod2_sig_step_diff_le (hb1 k).1 (hb1 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar1 hVar3) hA2
    have d1 := hMulB (g1 := ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st')
      (by rw [abs_of_nonneg (mul_nonneg (hb2 (k + 1)).1 (hb3 (k + 1)).1)]; exact df_mul_le_one (hb2 (k + 1)).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2)
      (df_prod2_sig_step_diff_le (hb2 k).1 (hb2 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar2 hVar3) hA1
    have hND : |egloTR hn R0 M_dir RB2 hm C0 uMax eta1 (k + 1) st' c₁ c₂ B₃ σ₁ σ₂ σ₃ / qDen (k + 1) -
        egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ / qDen k| ≤
        |(∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st') -
         (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)| +
        |(∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
         (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)| +
        |(∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st') -
         (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st)| +
        21 * varB * W_cap := by
      rw [hNormEq (k + 1) st', hNormEq k st]
      set X0 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 (k + 1) * b2 (k + 1) * b3 (k + 1)) -
        egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 k * b2 k * b3 k)
      set X3 := (b1 (k + 1) * b2 (k + 1)) * (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st') -
        (b1 k * b2 k) * (∑ _u : Unit, egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)
      set X2 := (b1 (k + 1) * b3 (k + 1)) * (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
        (b1 k * b3 k) * (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)
      set X1 := (b2 (k + 1) * b3 (k + 1)) * (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st') -
        (b2 k * b3 k) * (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st)
      change |X0| ≤ _ at d0; change |X3| ≤ _ at d3; change |X2| ≤ _ at d2; change |X1| ≤ _ at d1
      dsimp only [U, qSl] at d3 d2 d1 ⊢
      refine le_trans (b := |((X0 + X3) + X2) + X1|) (le_of_eq (congrArg abs (by dsimp only [X0, X3, X2, X1]; ring))) ?_
      linarith [abs_add_le ((X0 + X3) + X2) X1, abs_add_le (X0 + X3) X2, abs_add_le X0 X3, d0, d3, d2, d1]
    dsimp only [C_det]; linarith
  have hMono := μ.condExp_mono ℱ k hPt ω
  rw [μ.condExp_add ℱ k, μ.condExp_add ℱ k, μ.condExp_add ℱ k, μ.condExp_const ℱ k C_det ω hFib] at hMono
  have hC3 := weightedSum_egloNormFactor_condExp_abs_diff_le hn3 hR0 hR0RB2 hk hC0 huMax heta1 (fun _ => 1) (fun _ => by norm_num) true B₃.cell
    (fun _ : Unit => egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) (fun _ => microSubCellPts hn R0 M_dir hm B₃) ω
    hProb hNotAb hNonempty hSlackAll hR1NN hHslNN hPtNN hΔEach1 hR1
    (fun _ u hu => hSl u (Finset.mem_inter.mp hu).1 (Or.inr (Or.inr (Finset.mem_inter.mp hu).2)))
    hW3Cap hO3 (hΔLe B₃.cell (by simp)) σ₃ hVar3
  have hC2 := weightedSum_egloNormFactor_condExp_abs_diff_le hn3 hR0 hR0RB2 hk hC0 huMax heta1 (fun _ => 1) (fun _ => by norm_num) true c₂
    (fun ij : Fin m × Fin m => egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) ω hProb hNotAb hNonempty hSlackAll
    hR1NN hHslNN hPtNN hΔEach1 hR1
    (fun ij u hu => hSl u (Finset.mem_inter.mp hu).1 (Or.inr (Or.inl (microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ (Finset.mem_inter.mp hu).2))))
    hW2Cap hO2 (hΔLe c₂ (by simp)) σ₂ hVar2
  have hC1 := weightedSum_egloNormFactor_condExp_abs_diff_le hn3 hR0 hR0RB2 hk hC0 huMax heta1 (fun _ => 1) (fun _ => by norm_num) true c₁
    (fun ij : Fin m × Fin m => egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃)
    (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) ω hProb hNotAb hNonempty hSlackAll
    hR1NN hHslNN hPtNN hΔEach1 hR1
    (fun ij u hu => hSl u (Finset.mem_inter.mp hu).1 (Or.inl (microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩ (Finset.mem_inter.mp hu).2)))
    hW1Cap hO1 (hΔLe c₁ (by simp)) σ₁ hVar1
  dsimp only [C_det, U, qSl] at hMono hC3 hC2 hC1
  simp only [↓reduceIte] at hC3 hC2 hC1
  linarith

end NoThreeInLine.Closure
