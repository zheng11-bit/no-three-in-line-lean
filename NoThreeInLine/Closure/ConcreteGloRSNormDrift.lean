import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloRSTailBase

/-!
# Concrete `I_glo` Normalized Triple Drifts, `δ_B3` / Creation Cancellation & Affected-Site Bad-Step Tails (`ConcreteGloRSNormDrift`)

Core deterministic and one-step conditional drift engine for `ConcreteGloRSTail` (ZERO `sorry`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Normalized Weighted Open-Count & Discrete Tensor Product Drifts**:
   - `metzlerOp_sum_abs_sub_le`: `L¹` operator bound `∑_σ |metzlerOp r f σ - f σ| ≤ 2 (∑_d r d) ∑_σ |f σ|`;
   - `egloWeightedDelta_norm_oneStep_drift`: unified normalized one-step drift for both
     `egloDeltaQ / qSl` (`subBase = true`) and `egloQHat / qSl` (`subBase = false`);
   - `band1SigProbStep_prod3_sub_metzler`, `band1SigProbStep_prod2_sub_metzler`,
     `condExp_prod3_fluct_sub_metzler`, `condExp_prod2_fluct_sub_metzler`: exact discrete tensor
     product rules against `metzlerOp (prod3Rates ...)` and `metzlerOp (prod2Rates ...)`.
2. **Exact Normalized One-Step Drifts of `egloROpenWt`, `egloSOpenWt`, `egloTR`, `egloTRHat`,
   `egloTSClean`, `egloTSHat`**:
   - Keeps every `δ_B3` and creation term explicitly on the LHS for exact term-by-term cancellation.
3. **Exact `δ_B3` Cancellation & `S / Ŝ` Creation Cancellation**:
   - `egloR_deltaB3_cancel_le`, `egloRHat_deltaB3_cancel_le`, `egloS_deltaB3_cancel_le`,
     `egloSHat_deltaB3_cancel_le`: cancels all coordinate-1/2/3 `δ_B3` sums using pointwise
     `|δ_B3| ≤ δ_Y`, depth-1 `I_stk` `X_k/Y_k` tracking, `¬ ruleGloOscWeight`, and `egloT3` oscillation;
   - `egloS_creation_cancel_le`, `egloSHat_creation_cancel_le`: cancels `pickC1 * ∑_{σ₁} egloROpenWt`
     against `egloWhRho_step * β₂ β₃ + (vel / n²) * fluct` via `sum_egloTR_over_sig1_eq` /
     `sum_egloTRHat_over_sig1_eq` with ZERO `c_Q` leakage.
4. **Affected-Site (`deleted ∪ promoted`) Deterministic Bound & Coin-Count Chernoff `p_bad` Bound**:
   - `stepFromCoins_cell_affected_card_le` and `concretePaperSpecFull_cellAffected_bad_prob_le`
     (`p_bad ≤ 2 * n^{-25}` per cell via `fullThreeBandKernel_oneStep_bad_of_large_coin_count`).
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Metzler `L¹` Operator Bound, Normalized `ΔQ / Q̂` Drift & Tensor Product Rules -/

private lemma condExp_finset_sum_nd {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (k : ℕ)
    (s : Finset ι) (f : ι → Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ k (fun ω' => ∑ i ∈ s, f i ω') ω = ∑ i ∈ s, μ.condExp ℱ k (f i) ω := by
  induction s using Finset.induction_on with
  | empty => unfold FinProbSpace.condExp; simp
  | @insert a t ha ih =>
      have hFun : (fun ω' => ∑ i ∈ insert a t, f i ω') = fun ω' => f a ω' + ∑ i ∈ t, f i ω' :=
        funext fun ω' => Finset.sum_insert ha
      rw [hFun, μ.condExp_add ℱ k, ih, Finset.sum_insert ha]

/-- Pointwise and `L¹` operator-norm bound for `metzlerOp r f - f`. -/
lemma metzlerOp_sum_abs_sub_le {D : Type*} [Fintype D] [DecidableEq D]
    (r : D → ℝ) (hr0 : ∀ d, 0 ≤ r d) (f : (D → Bool) → ℝ) :
    (∑ σ : D → Bool, |metzlerOp r f σ - f σ|) ≤
      2 * (∑ d : D, r d) * ∑ σ : D → Bool, |f σ| := by
  have hPt : ∀ σ : D → Bool, |metzlerOp r f σ - f σ| ≤
      ∑ d : D, r d * ((if σ d = true then |f (Function.update σ d false)| else 0) + |f σ|) := by
    intro σ
    rw [metzlerOp_sub_id_eq]
    calc |∑ d : D, r d * ((if σ d = true then f (Function.update σ d false) else 0) - f σ)|
        ≤ ∑ d : D, |r d * ((if σ d = true then f (Function.update σ d false) else 0) - f σ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d : D, r d * ((if σ d = true then |f (Function.update σ d false)| else 0) + |f σ|) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [abs_mul, abs_of_nonneg (hr0 d)]
          refine mul_le_mul_of_nonneg_left ?_ (hr0 d)
          by_cases h : σ d = true
          · rw [if_pos h, if_pos h]; exact abs_sub _ _
          · rw [if_neg h, if_neg h, zero_sub, abs_neg, zero_add]
  have hUpdSum : ∀ d : D, (∑ σ : D → Bool, if σ d = true then |f (Function.update σ d false)| else 0) ≤
      ∑ σ : D → Bool, |f σ| := by
    intro d
    let S := (Finset.univ : Finset (D → Bool)).filter fun σ => σ d = true
    have hEq : (∑ σ : D → Bool, if σ d = true then |f (Function.update σ d false)| else 0) =
        ∑ σ ∈ S, |f (Function.update σ d false)| := by
      rw [← Finset.sum_filter]
    rw [hEq]
    have hInj : Set.InjOn (fun σ : D → Bool => Function.update σ d false) (S : Set (D → Bool)) := by
      intro σ₁ h₁ σ₂ h₂ hEqU
      have h1T : σ₁ d = true := (Finset.mem_filter.mp h₁).2
      have h2T : σ₂ d = true := (Finset.mem_filter.mp h₂).2
      funext d'
      by_cases hd : d' = d
      · subst hd; rw [h1T, h2T]
      · have hAt := congrFun hEqU d'
        simpa [Function.update_of_ne hd] using hAt
    rw [← Finset.sum_image (f := fun τ => |f τ|) (fun a ha b hb h => hInj ha hb h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
  calc ∑ σ : D → Bool, |metzlerOp r f σ - f σ|
      ≤ ∑ σ : D → Bool, ∑ d : D, r d * ((if σ d = true then |f (Function.update σ d false)| else 0) + |f σ|) :=
        Finset.sum_le_sum fun σ _ => hPt σ
    _ = ∑ d : D, r d * ((∑ σ : D → Bool, if σ d = true then |f (Function.update σ d false)| else 0) +
          ∑ σ : D → Bool, |f σ|) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ∑ d : D, r d * ((∑ σ : D → Bool, |f σ|) + ∑ σ : D → Bool, |f σ|) :=
        Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (add_le_add (hUpdSum d) le_rfl) (hr0 d)
    _ = 2 * (∑ d : D, r d) * ∑ σ : D → Bool, |f σ| := by rw [← Finset.sum_mul]; ring

private lemma band1BlockTargetRate_nonneg_nd (M_dir n k : ℕ) (d : ℤ × ℤ) (b : ℤ) :
    0 ≤ band1BlockTargetRate M_dir n k d b := by
  unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
  have hNum := (band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    M_dir (certStageOfStep n k) d b).le
  have hu0 := band1ParamOfLoad_nonneg (band1CumLoadStepGen (gridTreeGet certStageGrid)
    (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d b)
  have hDen : 0 ≤ betaTotOf (band1ParamOfLoad (band1CumLoadStepGen (gridTreeGet certStageGrid)
      (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d b)) * (n : ℝ) := by
    unfold betaTotOf; positivity
  exact div_nonneg hNum hDen

/-- Nonnegativity and unit-sum bounds for `band1SigProbStep`. -/
lemma band1SigProbStep_bounds {R0 M_dir n k : ℕ} (c : PaperRefinedCell R0) (σ : Band1StateSig R0) :
    0 ≤ band1SigProbStep M_dir n k c σ ∧ band1SigProbStep M_dir n k c σ ≤ 1 := by
  unfold band1SigProbStep band1SigProbStepGen
  have hFactor : ∀ d : PaperBand1DirIdx R0,
      0 ≤ (if σ d = true then band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            (certStageOfStep n) M_dir n k d.1 (c.band1Band d)
          else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            (certStageOfStep n) M_dir n k d.1 (c.band1Band d)) ∧
      (if σ d = true then band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            (certStageOfStep n) M_dir n k d.1 (c.band1Band d)
          else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            (certStageOfStep n) M_dir n k d.1 (c.band1Band d)) ≤ 1 := by
    intro d
    unfold band1Beta1StepGen band1Beta0StepGen
    set u : ℝ := band1ParamOfLoad (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      (certStageOfStep n) M_dir n k d.1 (c.band1Band d))
    have hu0 : 0 ≤ u := band1ParamOfLoad_nonneg _
    have hTot1 : (1 + u) * Real.exp (-u) ≤ 1 := betaTotOf_band1ParamOfLoad_le_one _
    have hExp0 : 0 ≤ Real.exp (-u) := (Real.exp_pos (-u)).le
    have hB1 : 0 ≤ u * Real.exp (-u) := mul_nonneg hu0 hExp0
    unfold beta0Of beta1Of
    split_ifs <;> exact ⟨by assumption, by linarith⟩
  refine ⟨Finset.prod_nonneg fun d _ => (hFactor d).1, ?_⟩
  simpa using Finset.prod_le_prod₀ (fun d _ => (hFactor d).1) (fun d _ => (hFactor d).2)

lemma sum_band1SigProbStep_le_one {R0 M_dir n k : ℕ} (c : PaperRefinedCell R0) :
    (∑ σ : Band1StateSig R0, band1SigProbStep M_dir n k c σ) ≤ 1 := by
  rw [sum_band1SigProbStep_eq_prod]
  have hF0 : ∀ d : PaperBand1DirIdx R0, 0 ≤ band1BetaTotStep M_dir n k d.1 (c.band1Band d) := fun d => by
    unfold band1BetaTotStep band1BetaTotStepGen betaTotOf
    have hu0 := band1ParamOfLoad_nonneg (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      (certStageOfStep n) M_dir n k d.1 (c.band1Band d))
    positivity
  have hF1 : ∀ d : PaperBand1DirIdx R0, band1BetaTotStep M_dir n k d.1 (c.band1Band d) ≤ 1 := fun d =>
    betaTotOf_band1ParamOfLoad_le_one _
  simpa using Finset.prod_le_prod₀ (fun d _ => hF0 d) (fun d _ => hF1 d)

lemma sum_abs_band1SigProbStep_le_one {R0 M_dir n k : ℕ} (c : PaperRefinedCell R0) :
    (∑ σ : Band1StateSig R0, |band1SigProbStep M_dir n k c σ|) ≤ 1 := by
  have hEq : (∑ σ : Band1StateSig R0, |band1SigProbStep M_dir n k c σ|) =
      ∑ σ : Band1StateSig R0, band1SigProbStep M_dir n k c σ :=
    Finset.sum_congr rfl fun σ _ => abs_of_nonneg (band1SigProbStep_bounds c σ).1
  rw [hEq]; exact sum_band1SigProbStep_le_one c

/-- `L¹` one-step variation bound for `band1SigProbStep`:
    `∑_σ |β(j+1, c, σ) - β(j, c, σ)| ≤ 2 * (D * R1_max) + 2^D * err_euler`. -/
lemma sum_abs_band1SigProbStep_step_sub_le {R0 M_dir n k : ℕ} (hn : 0 < n)
    (c : PaperRefinedCell R0) {c_cap L R1_max : ℝ} (hcPos : 0 < c_cap) (hLPos : 0 < L)
    (hCapNext : ∀ d : PaperBand1DirIdx R0,
      band1CumLoadStep M_dir n (k + 1) d.1 (c.band1Band d) ≤ 2 - c_cap)
    (hRateLeL : ∀ d : PaperBand1DirIdx R0,
      band1TildeLambda M_dir (certStageOfStep n k) d.1 (c.band1Band d) ≤ L)
    (hR1Le : ∀ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c.band1Band d) ≤ R1_max) :
    let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let e1 : ℝ := 4 * (L / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L / (c_cap * (n : ℝ)) + e1
    let errE : ℝ := D * e1 + (D * stepB) ^ 2
    (∑ σ : Band1StateSig R0, |band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ|) ≤
      2 * (D * R1_max) + (Fintype.card (Band1StateSig R0) : ℝ) * errE := by
  intro D e1 stepB errE
  let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n k d.1 (c.band1Band d)
  have hr0 : ∀ d, 0 ≤ rC d := fun d => band1BlockTargetRate_nonneg_nd _ _ _ _ _
  have hrSum : (∑ d : PaperBand1DirIdx R0, rC d) ≤ D * R1_max := by
    calc ∑ d : PaperBand1DirIdx R0, rC d ≤ ∑ _d : PaperBand1DirIdx R0, R1_max :=
          Finset.sum_le_sum fun d _ => hR1Le d
      _ = D * R1_max := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hMet := metzlerOp_sum_abs_sub_le rC hr0 (band1SigProbStep M_dir n k c)
  have hSumB : (∑ σ : Band1StateSig R0, |band1SigProbStep M_dir n k c σ|) ≤ 1 := by
    have hEq : (∑ σ : Band1StateSig R0, |band1SigProbStep M_dir n k c σ|) =
        ∑ σ : Band1StateSig R0, band1SigProbStep M_dir n k c σ :=
      Finset.sum_congr rfl fun σ _ => abs_of_nonneg (band1SigProbStep_bounds c σ).1
    rw [hEq]; exact sum_band1SigProbStep_le_one c
  have hMetLe : (∑ σ : Band1StateSig R0, |metzlerOp rC (band1SigProbStep M_dir n k c) σ -
      band1SigProbStep M_dir n k c σ|) ≤ 2 * (D * R1_max) := by
    calc _ ≤ 2 * (∑ d : PaperBand1DirIdx R0, rC d) * ∑ σ : Band1StateSig R0, |band1SigProbStep M_dir n k c σ| := hMet
      _ ≤ 2 * (D * R1_max) * 1 := by
          have hrNN : 0 ≤ ∑ d : PaperBand1DirIdx R0, rC d := Finset.sum_nonneg fun d _ => hr0 d
          exact mul_le_mul (mul_le_mul_of_nonneg_left hrSum (by norm_num)) hSumB
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
      _ = 2 * (D * R1_max) := mul_one _
  have hEulSum : (∑ σ : Band1StateSig R0, |band1SigProbStep M_dir n (k + 1) c σ -
      metzlerOp rC (band1SigProbStep M_dir n k c) σ|) ≤ (Fintype.card (Band1StateSig R0) : ℝ) * errE := by
    calc _ ≤ ∑ _σ : Band1StateSig R0, errE := Finset.sum_le_sum fun σ _ =>
          band1SigProbStep_euler_err hn c σ hcPos hLPos hCapNext hRateLeL
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc ∑ σ : Band1StateSig R0, |band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ|
      ≤ ∑ σ : Band1StateSig R0, (|band1SigProbStep M_dir n (k + 1) c σ -
            metzlerOp rC (band1SigProbStep M_dir n k c) σ| +
          |metzlerOp rC (band1SigProbStep M_dir n k c) σ - band1SigProbStep M_dir n k c σ|) :=
        Finset.sum_le_sum fun σ _ => abs_sub_le _ _ _
    _ = (∑ σ : Band1StateSig R0, |band1SigProbStep M_dir n (k + 1) c σ -
          metzlerOp rC (band1SigProbStep M_dir n k c) σ|) +
        (∑ σ : Band1StateSig R0, |metzlerOp rC (band1SigProbStep M_dir n k c) σ -
          band1SigProbStep M_dir n k c σ|) := Finset.sum_add_distrib
    _ ≤ _ := by linarith

/-- Exact `L¹` Euler drift of the 3-factor deterministic tensor `β₁(t, σ₁) * β₂(t, σ₂) * β₃(t, σ₃)`
    against `metzlerOp (prod3Rates ...)`. -/
lemma band1SigProbStep_prod3_sub_metzler {R0 M_dir n k : ℕ} (hn : 0 < n)
    (c₁ c₂ c₃ : PaperRefinedCell R0) {c_cap L R1_max : ℝ} (hcPos : 0 < c_cap) (hLPos : 0 < L)
    (hR1NN : 0 ≤ R1_max)
    (hCapNext : ∀ c ∈ ({c₁, c₂, c₃} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1CumLoadStep M_dir n (k + 1) d.1 (c.band1Band d) ≤ 2 - c_cap)
    (hRateLeL : ∀ c ∈ ({c₁, c₂, c₃} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1TildeLambda M_dir (certStageOfStep n k) d.1 (c.band1Band d) ≤ L)
    (hR1Le : ∀ c ∈ ({c₁, c₂, c₃} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c.band1Band d) ≤ R1_max) :
    let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let e1 : ℝ := 4 * (L / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L / (c_cap * (n : ℝ)) + e1
    let errE : ℝ := D * e1 + (D * stepB) ^ 2
    let varB : ℝ := 2 * (D * R1_max) + (Fintype.card (Band1StateSig R0) : ℝ) * errE
    let F : ℕ → (Fin 3 × PaperBand1DirIdx R0 → Bool) → ℝ := fun t σ =>
      band1SigProbStep M_dir n t c₁ (fun d => σ (0, d)) *
      band1SigProbStep M_dir n t c₂ (fun d => σ (1, d)) *
      band1SigProbStep M_dir n t c₃ (fun d => σ (2, d))
    (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      |(F (k + 1) σ - F k σ) - (metzlerOp (prod3Rates M_dir n k c₁ c₂ c₃) (F k) σ - F k σ)|) ≤
      3 * ((Fintype.card (Band1StateSig R0) : ℝ) * errE) + 3 * varB ^ 2 + varB ^ 3 := by
  intro D e1 stepB errE varB F
  let f1 := fun t => band1SigProbStep M_dir n t c₁
  let f2 := fun t => band1SigProbStep M_dir n t c₂
  let f3 := fun t => band1SigProbStep M_dir n t c₃
  let r1 := fun d : PaperBand1DirIdx R0 => band1BlockTargetRate M_dir n k d.1 (c₁.band1Band d)
  let r2 := fun d : PaperBand1DirIdx R0 => band1BlockTargetRate M_dir n k d.1 (c₂.band1Band d)
  let r3 := fun d : PaperBand1DirIdx R0 => band1BlockTargetRate M_dir n k d.1 (c₃.band1Band d)
  have hSum1 : ∀ t, (∑ σ : Band1StateSig R0, |f1 t σ|) ≤ 1 := fun t => sum_abs_band1SigProbStep_le_one c₁
  have hSum2 : ∀ t, (∑ σ : Band1StateSig R0, |f2 t σ|) ≤ 1 := fun t => sum_abs_band1SigProbStep_le_one c₂
  have hSum3 : ∀ t, (∑ σ : Band1StateSig R0, |f3 t σ|) ≤ 1 := fun t => sum_abs_band1SigProbStep_le_one c₃
  have hV1 : (∑ σ : Band1StateSig R0, |f1 (k + 1) σ - f1 k σ|) ≤ varB :=
    sum_abs_band1SigProbStep_step_sub_le hn c₁ hcPos hLPos (hCapNext c₁ (by simp)) (hRateLeL c₁ (by simp)) (hR1Le c₁ (by simp))
  have hV2 : (∑ σ : Band1StateSig R0, |f2 (k + 1) σ - f2 k σ|) ≤ varB :=
    sum_abs_band1SigProbStep_step_sub_le hn c₂ hcPos hLPos (hCapNext c₂ (by simp)) (hRateLeL c₂ (by simp)) (hR1Le c₂ (by simp))
  have hV3 : (∑ σ : Band1StateSig R0, |f3 (k + 1) σ - f3 k σ|) ≤ varB :=
    sum_abs_band1SigProbStep_step_sub_le hn c₃ hcPos hLPos (hCapNext c₃ (by simp)) (hRateLeL c₃ (by simp)) (hR1Le c₃ (by simp))
  have hE1 : (∑ σ : Band1StateSig R0, |f1 (k + 1) σ - metzlerOp r1 (f1 k) σ|) ≤ (Fintype.card (Band1StateSig R0) : ℝ) * errE := by
    calc _ ≤ ∑ _σ : Band1StateSig R0, errE := Finset.sum_le_sum fun σ _ =>
          band1SigProbStep_euler_err hn c₁ σ hcPos hLPos (hCapNext c₁ (by simp)) (hRateLeL c₁ (by simp))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hE2 : (∑ σ : Band1StateSig R0, |f2 (k + 1) σ - metzlerOp r2 (f2 k) σ|) ≤ (Fintype.card (Band1StateSig R0) : ℝ) * errE := by
    calc _ ≤ ∑ _σ : Band1StateSig R0, errE := Finset.sum_le_sum fun σ _ =>
          band1SigProbStep_euler_err hn c₂ σ hcPos hLPos (hCapNext c₂ (by simp)) (hRateLeL c₂ (by simp))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hE3 : (∑ σ : Band1StateSig R0, |f3 (k + 1) σ - metzlerOp r3 (f3 k) σ|) ≤ (Fintype.card (Band1StateSig R0) : ℝ) * errE := by
    calc _ ≤ ∑ _σ : Band1StateSig R0, errE := Finset.sum_le_sum fun σ _ =>
          band1SigProbStep_euler_err hn c₃ σ hcPos hLPos (hCapNext c₃ (by simp)) (hRateLeL c₃ (by simp))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hVarNN : 0 ≤ varB := by dsimp only [varB, errE, stepB, e1]; positivity
  have hSumTriple : ∀ (g1 g2 g3 : Band1StateSig R0 → ℝ),
      (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
        |g1 (fun d => σ (0, d)) * g2 (fun d => σ (1, d)) * g3 (fun d => σ (2, d))|) =
      (∑ σ₁, |g1 σ₁|) * (∑ σ₂, |g2 σ₂|) * (∑ σ₃, |g3 σ₃|) := by
    intro g1 g2 g3
    rw [← Equiv.sum_comp (prod3SigEquiv R0)]
    simp only [Fintype.sum_prod_type]
    have hAt : ∀ σ₁ σ₂ σ₃,
        |g1 (fun d => prod3SigEquiv R0 (σ₁, σ₂, σ₃) (0, d)) *
         g2 (fun d => prod3SigEquiv R0 (σ₁, σ₂, σ₃) (1, d)) *
         g3 (fun d => prod3SigEquiv R0 (σ₁, σ₂, σ₃) (2, d))| =
        |g1 σ₁| * |g2 σ₂| * |g3 σ₃| := fun σ₁ σ₂ σ₃ => by
      change |g1 σ₁ * g2 σ₂ * g3 σ₃| = |g1 σ₁| * |g2 σ₂| * |g3 σ₃|
      rw [abs_mul, abs_mul]
    simp_rw [hAt]
    have hOut : ∀ a b : ℝ, (∑ σ₃ : Band1StateSig R0, a * b * |g3 σ₃|) = a * b * ∑ σ₃, |g3 σ₃| :=
      fun a b => (Finset.mul_sum _ _ _).symm
    simp_rw [hOut, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have hSum7 : (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      |(F (k + 1) σ - F k σ) - (metzlerOp (prod3Rates M_dir n k c₁ c₂ c₃) (F k) σ - F k σ)|) ≤
      (∑ σ₁, |f1 (k + 1) σ₁ - metzlerOp r1 (f1 k) σ₁|) * (∑ σ₂, |f2 k σ₂|) * (∑ σ₃, |f3 k σ₃|) +
      (∑ σ₁, |f1 k σ₁|) * (∑ σ₂, |f2 (k + 1) σ₂ - metzlerOp r2 (f2 k) σ₂|) * (∑ σ₃, |f3 k σ₃|) +
      (∑ σ₁, |f1 k σ₁|) * (∑ σ₂, |f2 k σ₂|) * (∑ σ₃, |f3 (k + 1) σ₃ - metzlerOp r3 (f3 k) σ₃|) +
      (∑ σ₁, |f1 (k + 1) σ₁ - f1 k σ₁|) * (∑ σ₂, |f2 (k + 1) σ₂ - f2 k σ₂|) * (∑ σ₃, |f3 k σ₃|) +
      (∑ σ₁, |f1 (k + 1) σ₁ - f1 k σ₁|) * (∑ σ₂, |f2 k σ₂|) * (∑ σ₃, |f3 (k + 1) σ₃ - f3 k σ₃|) +
      (∑ σ₁, |f1 k σ₁|) * (∑ σ₂, |f2 (k + 1) σ₂ - f2 k σ₂|) * (∑ σ₃, |f3 (k + 1) σ₃ - f3 k σ₃|) +
      (∑ σ₁, |f1 (k + 1) σ₁ - f1 k σ₁|) * (∑ σ₂, |f2 (k + 1) σ₂ - f2 k σ₂|) * (∑ σ₃, |f3 (k + 1) σ₃ - f3 k σ₃|) := by
    have hPt : ∀ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
        |(F (k + 1) σ - F k σ) - (metzlerOp (prod3Rates M_dir n k c₁ c₂ c₃) (F k) σ - F k σ)| ≤
          |(f1 (k + 1) (fun d => σ (0, d)) - metzlerOp r1 (f1 k) (fun d => σ (0, d))) *
            f2 k (fun d => σ (1, d)) * f3 k (fun d => σ (2, d))| +
          |f1 k (fun d => σ (0, d)) *
            (f2 (k + 1) (fun d => σ (1, d)) - metzlerOp r2 (f2 k) (fun d => σ (1, d))) *
            f3 k (fun d => σ (2, d))| +
          |f1 k (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) *
            (f3 (k + 1) (fun d => σ (2, d)) - metzlerOp r3 (f3 k) (fun d => σ (2, d)))| +
          |(f1 (k + 1) (fun d => σ (0, d)) - f1 k (fun d => σ (0, d))) *
            (f2 (k + 1) (fun d => σ (1, d)) - f2 k (fun d => σ (1, d))) * f3 k (fun d => σ (2, d))| +
          |(f1 (k + 1) (fun d => σ (0, d)) - f1 k (fun d => σ (0, d))) * f2 k (fun d => σ (1, d)) *
            (f3 (k + 1) (fun d => σ (2, d)) - f3 k (fun d => σ (2, d)))| +
          |f1 k (fun d => σ (0, d)) * (f2 (k + 1) (fun d => σ (1, d)) - f2 k (fun d => σ (1, d))) *
            (f3 (k + 1) (fun d => σ (2, d)) - f3 k (fun d => σ (2, d)))| +
          |(f1 (k + 1) (fun d => σ (0, d)) - f1 k (fun d => σ (0, d))) *
            (f2 (k + 1) (fun d => σ (1, d)) - f2 k (fun d => σ (1, d))) *
            (f3 (k + 1) (fun d => σ (2, d)) - f3 k (fun d => σ (2, d)))| := by
      intro σ
      have hTens := metzlerOp_prod3_tensor r1 r2 r3 (f1 k) (f2 k) (f3 k) σ
      dsimp only at hTens
      have hMetEq : metzlerOp (prod3Rates M_dir n k c₁ c₂ c₃) (F k) σ - F k σ =
          (metzlerOp r1 (f1 k) (fun d => σ (0, d)) - f1 k (fun d => σ (0, d))) *
            f2 k (fun d => σ (1, d)) * f3 k (fun d => σ (2, d)) +
          f1 k (fun d => σ (0, d)) *
            (metzlerOp r2 (f2 k) (fun d => σ (1, d)) - f2 k (fun d => σ (1, d))) *
            f3 k (fun d => σ (2, d)) +
          f1 k (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) *
            (metzlerOp r3 (f3 k) (fun d => σ (2, d)) - f3 k (fun d => σ (2, d))) := hTens
      have hId : (F (k + 1) σ - F k σ) - (metzlerOp (prod3Rates M_dir n k c₁ c₂ c₃) (F k) σ - F k σ) =
          (f1 (k + 1) (fun d => σ (0, d)) - metzlerOp r1 (f1 k) (fun d => σ (0, d))) *
            f2 k (fun d => σ (1, d)) * f3 k (fun d => σ (2, d)) +
          f1 k (fun d => σ (0, d)) *
            (f2 (k + 1) (fun d => σ (1, d)) - metzlerOp r2 (f2 k) (fun d => σ (1, d))) *
            f3 k (fun d => σ (2, d)) +
          f1 k (fun d => σ (0, d)) * f2 k (fun d => σ (1, d)) *
            (f3 (k + 1) (fun d => σ (2, d)) - metzlerOp r3 (f3 k) (fun d => σ (2, d))) +
          (f1 (k + 1) (fun d => σ (0, d)) - f1 k (fun d => σ (0, d))) *
            (f2 (k + 1) (fun d => σ (1, d)) - f2 k (fun d => σ (1, d))) * f3 k (fun d => σ (2, d)) +
          (f1 (k + 1) (fun d => σ (0, d)) - f1 k (fun d => σ (0, d))) * f2 k (fun d => σ (1, d)) *
            (f3 (k + 1) (fun d => σ (2, d)) - f3 k (fun d => σ (2, d))) +
          f1 k (fun d => σ (0, d)) * (f2 (k + 1) (fun d => σ (1, d)) - f2 k (fun d => σ (1, d))) *
            (f3 (k + 1) (fun d => σ (2, d)) - f3 k (fun d => σ (2, d))) +
          (f1 (k + 1) (fun d => σ (0, d)) - f1 k (fun d => σ (0, d))) *
            (f2 (k + 1) (fun d => σ (1, d)) - f2 k (fun d => σ (1, d))) *
            (f3 (k + 1) (fun d => σ (2, d)) - f3 k (fun d => σ (2, d))) := by
        rw [hMetEq]; dsimp only [F, f1, f2, f3]; ring
      rw [hId]
      have hTri : ∀ a b c d e f g : ℝ, |a + b + c + d + e + f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := fun a b c d e f g => by
        linarith [abs_add_le (a + b + c + d + e + f) g, abs_add_le (a + b + c + d + e) f,
          abs_add_le (a + b + c + d) e, abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
      exact hTri _ _ _ _ _ _ _
    refine le_trans (Finset.sum_le_sum fun σ _ => hPt σ) ?_
    simp_rw [Finset.sum_add_distrib]
    rw [hSumTriple (fun τ => f1 (k + 1) τ - metzlerOp r1 (f1 k) τ) (f2 k) (f3 k),
        hSumTriple (f1 k) (fun τ => f2 (k + 1) τ - metzlerOp r2 (f2 k) τ) (f3 k),
        hSumTriple (f1 k) (f2 k) (fun τ => f3 (k + 1) τ - metzlerOp r3 (f3 k) τ),
        hSumTriple (fun τ => f1 (k + 1) τ - f1 k τ) (fun τ => f2 (k + 1) τ - f2 k τ) (f3 k),
        hSumTriple (fun τ => f1 (k + 1) τ - f1 k τ) (f2 k) (fun τ => f3 (k + 1) τ - f3 k τ),
        hSumTriple (f1 k) (fun τ => f2 (k + 1) τ - f2 k τ) (fun τ => f3 (k + 1) τ - f3 k τ),
        hSumTriple (fun τ => f1 (k + 1) τ - f1 k τ) (fun τ => f2 (k + 1) τ - f2 k τ) (fun τ => f3 (k + 1) τ - f3 k τ)]
  have hNN : ∀ g : Band1StateSig R0 → ℝ, 0 ≤ ∑ σ, |g σ| := fun g => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hProd3 : ∀ {a b c a' b' c' : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ≤ a' → b ≤ b' → c ≤ c' →
      a * b * c ≤ a' * b' * c' := fun ha hb hc h1 h2 h3 =>
    mul_le_mul (mul_le_mul h1 h2 hb (le_trans ha h1)) h3 hc (mul_nonneg (le_trans ha h1) (le_trans hb h2))
  have t1 := hProd3 (hNN _) (hNN _) (hNN _) hE1 (hSum2 k) (hSum3 k)
  have t2 := hProd3 (hNN _) (hNN _) (hNN _) (hSum1 k) hE2 (hSum3 k)
  have t3 := hProd3 (hNN _) (hNN _) (hNN _) (hSum1 k) (hSum2 k) hE3
  have t4 := hProd3 (hNN _) (hNN _) (hNN _) hV1 hV2 (hSum3 k)
  have t5 := hProd3 (hNN _) (hNN _) (hNN _) hV1 (hSum2 k) hV3
  have t6 := hProd3 (hNN _) (hNN _) (hNN _) (hSum1 k) hV2 hV3
  have t7 := hProd3 (hNN _) (hNN _) (hNN _) hV1 hV2 hV3
  linarith

/-- Exact `L¹` Euler drift of the 2-factor deterministic tensor `β₂(t, σ₂) * β₃(t, σ₃)`
    against `metzlerOp (prod2Rates ...)`. -/
lemma band1SigProbStep_prod2_sub_metzler {R0 M_dir n k : ℕ} (hn : 0 < n)
    (c₂ c₃ : PaperRefinedCell R0) {c_cap L R1_max : ℝ} (hcPos : 0 < c_cap) (hLPos : 0 < L)
    (hR1NN : 0 ≤ R1_max)
    (hCapNext : ∀ c ∈ ({c₂, c₃} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1CumLoadStep M_dir n (k + 1) d.1 (c.band1Band d) ≤ 2 - c_cap)
    (hRateLeL : ∀ c ∈ ({c₂, c₃} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1TildeLambda M_dir (certStageOfStep n k) d.1 (c.band1Band d) ≤ L)
    (hR1Le : ∀ c ∈ ({c₂, c₃} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c.band1Band d) ≤ R1_max) :
    let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let e1 : ℝ := 4 * (L / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L / (c_cap * (n : ℝ)) + e1
    let errE : ℝ := D * e1 + (D * stepB) ^ 2
    let varB : ℝ := 2 * (D * R1_max) + (Fintype.card (Band1StateSig R0) : ℝ) * errE
    let F : ℕ → (Fin 2 × PaperBand1DirIdx R0 → Bool) → ℝ := fun t σ =>
      band1SigProbStep M_dir n t c₂ (fun d => σ (0, d)) *
      band1SigProbStep M_dir n t c₃ (fun d => σ (1, d))
    (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      |(F (k + 1) σ - F k σ) - (metzlerOp (prod2Rates M_dir n k c₂ c₃) (F k) σ - F k σ)|) ≤
      2 * ((Fintype.card (Band1StateSig R0) : ℝ) * errE) + varB ^ 2 := by
  intro D e1 stepB errE varB F
  let f2 := fun t => band1SigProbStep M_dir n t c₂
  let f3 := fun t => band1SigProbStep M_dir n t c₃
  let r2 := fun d : PaperBand1DirIdx R0 => band1BlockTargetRate M_dir n k d.1 (c₂.band1Band d)
  let r3 := fun d : PaperBand1DirIdx R0 => band1BlockTargetRate M_dir n k d.1 (c₃.band1Band d)
  have hSum2 : ∀ t, (∑ σ : Band1StateSig R0, |f2 t σ|) ≤ 1 := fun t => sum_abs_band1SigProbStep_le_one c₂
  have hSum3 : ∀ t, (∑ σ : Band1StateSig R0, |f3 t σ|) ≤ 1 := fun t => sum_abs_band1SigProbStep_le_one c₃
  have hV2 : (∑ σ : Band1StateSig R0, |f2 (k + 1) σ - f2 k σ|) ≤ varB :=
    sum_abs_band1SigProbStep_step_sub_le hn c₂ hcPos hLPos (hCapNext c₂ (by simp)) (hRateLeL c₂ (by simp)) (hR1Le c₂ (by simp))
  have hV3 : (∑ σ : Band1StateSig R0, |f3 (k + 1) σ - f3 k σ|) ≤ varB :=
    sum_abs_band1SigProbStep_step_sub_le hn c₃ hcPos hLPos (hCapNext c₃ (by simp)) (hRateLeL c₃ (by simp)) (hR1Le c₃ (by simp))
  have hE2 : (∑ σ : Band1StateSig R0, |f2 (k + 1) σ - metzlerOp r2 (f2 k) σ|) ≤ (Fintype.card (Band1StateSig R0) : ℝ) * errE := by
    calc _ ≤ ∑ _σ : Band1StateSig R0, errE := Finset.sum_le_sum fun σ _ =>
          band1SigProbStep_euler_err hn c₂ σ hcPos hLPos (hCapNext c₂ (by simp)) (hRateLeL c₂ (by simp))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hE3 : (∑ σ : Band1StateSig R0, |f3 (k + 1) σ - metzlerOp r3 (f3 k) σ|) ≤ (Fintype.card (Band1StateSig R0) : ℝ) * errE := by
    calc _ ≤ ∑ _σ : Band1StateSig R0, errE := Finset.sum_le_sum fun σ _ =>
          band1SigProbStep_euler_err hn c₃ σ hcPos hLPos (hCapNext c₃ (by simp)) (hRateLeL c₃ (by simp))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSumPair : ∀ (g2 g3 : Band1StateSig R0 → ℝ),
      (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
        |g2 (fun d => σ (0, d)) * g3 (fun d => σ (1, d))|) =
      (∑ σ₂, |g2 σ₂|) * (∑ σ₃, |g3 σ₃|) := by
    intro g2 g3
    rw [← Equiv.sum_comp (prod2SigEquiv R0)]
    simp only [Fintype.sum_prod_type]
    have hAt : ∀ σ₂ σ₃,
        |g2 (fun d => prod2SigEquiv R0 (σ₂, σ₃) (0, d)) *
         g3 (fun d => prod2SigEquiv R0 (σ₂, σ₃) (1, d))| = |g2 σ₂| * |g3 σ₃| := fun σ₂ σ₃ => by
      change |g2 σ₂ * g3 σ₃| = |g2 σ₂| * |g3 σ₃|
      rw [abs_mul]
    simp_rw [hAt, ← Finset.mul_sum, ← Finset.sum_mul]
  have hPt : ∀ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      |(F (k + 1) σ - F k σ) - (metzlerOp (prod2Rates M_dir n k c₂ c₃) (F k) σ - F k σ)| ≤
        |(f2 (k + 1) (fun d => σ (0, d)) - metzlerOp r2 (f2 k) (fun d => σ (0, d))) * f3 k (fun d => σ (1, d))| +
        |f2 k (fun d => σ (0, d)) * (f3 (k + 1) (fun d => σ (1, d)) - metzlerOp r3 (f3 k) (fun d => σ (1, d)))| +
        |(f2 (k + 1) (fun d => σ (0, d)) - f2 k (fun d => σ (0, d))) *
          (f3 (k + 1) (fun d => σ (1, d)) - f3 k (fun d => σ (1, d)))| := by
    intro σ
    have hTens := metzlerOp_prod2_tensor r2 r3 (f2 k) (f3 k) σ
    dsimp only at hTens
    have hMetEq : metzlerOp (prod2Rates M_dir n k c₂ c₃) (F k) σ - F k σ =
        (metzlerOp r2 (f2 k) (fun d => σ (0, d)) - f2 k (fun d => σ (0, d))) * f3 k (fun d => σ (1, d)) +
        f2 k (fun d => σ (0, d)) * (metzlerOp r3 (f3 k) (fun d => σ (1, d)) - f3 k (fun d => σ (1, d))) := hTens
    have hId : (F (k + 1) σ - F k σ) - (metzlerOp (prod2Rates M_dir n k c₂ c₃) (F k) σ - F k σ) =
        (f2 (k + 1) (fun d => σ (0, d)) - metzlerOp r2 (f2 k) (fun d => σ (0, d))) * f3 k (fun d => σ (1, d)) +
        f2 k (fun d => σ (0, d)) * (f3 (k + 1) (fun d => σ (1, d)) - metzlerOp r3 (f3 k) (fun d => σ (1, d))) +
        (f2 (k + 1) (fun d => σ (0, d)) - f2 k (fun d => σ (0, d))) *
          (f3 (k + 1) (fun d => σ (1, d)) - f3 k (fun d => σ (1, d))) := by
      rw [hMetEq]; dsimp only [F, f2, f3]; ring
    rw [hId]
    linarith [abs_add_le ((f2 (k + 1) (fun d => σ (0, d)) - metzlerOp r2 (f2 k) (fun d => σ (0, d))) * f3 k (fun d => σ (1, d)) +
        f2 k (fun d => σ (0, d)) * (f3 (k + 1) (fun d => σ (1, d)) - metzlerOp r3 (f3 k) (fun d => σ (1, d))))
      ((f2 (k + 1) (fun d => σ (0, d)) - f2 k (fun d => σ (0, d))) *
        (f3 (k + 1) (fun d => σ (1, d)) - f3 k (fun d => σ (1, d)))),
      abs_add_le ((f2 (k + 1) (fun d => σ (0, d)) - metzlerOp r2 (f2 k) (fun d => σ (0, d))) * f3 k (fun d => σ (1, d)))
        (f2 k (fun d => σ (0, d)) * (f3 (k + 1) (fun d => σ (1, d)) - metzlerOp r3 (f3 k) (fun d => σ (1, d))))]
  have hSum3Terms : (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      |(F (k + 1) σ - F k σ) - (metzlerOp (prod2Rates M_dir n k c₂ c₃) (F k) σ - F k σ)|) ≤
      (∑ σ₂, |f2 (k + 1) σ₂ - metzlerOp r2 (f2 k) σ₂|) * (∑ σ₃, |f3 k σ₃|) +
      (∑ σ₂, |f2 k σ₂|) * (∑ σ₃, |f3 (k + 1) σ₃ - metzlerOp r3 (f3 k) σ₃|) +
      (∑ σ₂, |f2 (k + 1) σ₂ - f2 k σ₂|) * (∑ σ₃, |f3 (k + 1) σ₃ - f3 k σ₃|) := by
    refine le_trans (Finset.sum_le_sum fun σ _ => hPt σ) ?_
    simp_rw [Finset.sum_add_distrib]
    rw [hSumPair (fun τ => f2 (k + 1) τ - metzlerOp r2 (f2 k) τ) (f3 k),
        hSumPair (f2 k) (fun τ => f3 (k + 1) τ - metzlerOp r3 (f3 k) τ),
        hSumPair (fun τ => f2 (k + 1) τ - f2 k τ) (fun τ => f3 (k + 1) τ - f3 k τ)]
  have hNN : ∀ g : Band1StateSig R0 → ℝ, 0 ≤ ∑ σ, |g σ| := fun g => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hP2 : ∀ {a b a' b' : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a' → b ≤ b' → a * b ≤ a' * b' :=
    fun ha hb h1 h2 => mul_le_mul h1 h2 hb (le_trans ha h1)
  have t1 := hP2 (hNN _) (hNN _) hE2 (hSum3 k)
  have t2 := hP2 (hNN _) (hNN _) (hSum2 k) hE3
  have t3 := hP2 (hNN _) (hNN _) hV2 hV3
  linarith [hSum3Terms, t1, t2, t3]

/-- **UNIFIED NORMALIZED ONE-STEP DRIFT OF `ΔQ / qSl` (`subBase = true`) AND `Q̂ / qSl` (`subBase = false`)**:
    Keeps `-(1 / qSl(j+1, c)) * ∑_{v ∈ stateLabeledOpenSet st A σ} wt(v) * δ_B3(v)` EXACTLY on the LHS! -/
theorem egloWeightedDelta_norm_oneStep_drift
    {n N k R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (hR0RB2 : R0 ≤ RB2) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1) (subBase : Bool)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (hASub : A ⊆ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hALive : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ A,
      v ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).livePts k)
    (hB2Le : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ A,
      band2DelProb (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) k
        (ω ⟨k, Nat.lt_succ_of_le hk.le⟩) v ≤
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).hLowMax k)
    (hThinLe1 : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ A,
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).hLowMax k -
        band2DelProb (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) k
          (ω ⟨k, Nat.lt_succ_of_le hk.le⟩) v +
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).pSub k v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {Q_min R1_max H_sl_max P_thin_max c_cap L : ℝ}
    (hQPos : 0 < Q_min) (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max)
    (hcPos : 0 < c_cap) (hLPos : 0 < L)
    (hQGe : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      Q_min ≤ (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c').card : ℝ))
    (hR1Le : ∀ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c.band1Band d) ≤ R1_max)
    (hSlLe : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ A,
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st v + band3DelProb spec k st v ≤ H_sl_max ∧
      pThinOfState spec k st v ≤ P_thin_max)
    (hCapNext : ∀ d : PaperBand1DirIdx R0,
      band1CumLoadStep M_dir n (k + 1) d.1 (c.band1Band d) ≤ 2 - c_cap)
    (hRateLeL : ∀ d : PaperBand1DirIdx R0,
      band1TildeLambda M_dir (certStageOfStep n k) d.1 (c.band1Band d) ≤ L)
    (hΔLe1 :
      let hn : 0 < n := by omega
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ 1)
    (σ : Band1StateSig R0) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n k d.1 (c.band1Band d)
    let qSl : ℕ → ℝ := fun t => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let U : ℕ → FullProcessState n (PaperBand1LineIdx n R0) → Band1StateSig R0 → ℝ := fun t s τ =>
      weightedStateOpenCount wt s A τ / qSl t -
      (if subBase then (A.card : ℝ) * band1SigProbStep M_dir n t c τ else 0)
    let deltaB3 : (Fin n × Fin n) → ℝ := fun v =>
      band3DelProb spec k st v -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))
    let Δexact : ℝ := (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
        concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ)
    let D_card : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let D1 : ℕ := Fintype.card (PaperBand1DirIdx R0) + 1
    let pairCap1 : ℝ := 2 / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
    let e1 : ℝ := 4 * (L / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L / (c_cap * (n : ℝ)) + e1
    let errE : ℝ := D_card * e1 + (D_card * stepB) ^ 2
    |μ.condExp ℱ k (fun ω' => U (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - U k st σ) ω -
      ((metzlerOp rC (U k st) σ - U k st σ) -
       (1 / qSl (k + 1)) * ∑ v ∈ stateLabeledOpenSet st A σ, wt v * deltaB3 v)| ≤
      (1 / qSl (k + 1)) * ((st.openSet ∩ A).card : ℝ) *
        (H_sl_max * P_thin_max + 2 * ((D1 : ℝ) ^ 3) * pairCap1 +
         (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δexact ^ 2 +
         2 * Δexact * (D_card * R1_max)) +
      (if subBase then (A.card : ℝ) * errE else 0) := by
  intro hn spec μ ℱ st rC qSl U deltaB3 Δexact D_card D1 pairCap1 e1 stepB errE
  have hQSlPos : ∀ t, 0 < qSl t := fun _ => Real.exp_pos _
  have hFib : μ.fiberProb ℱ k ω ≠ 0 := by
    have hP : 0 < μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      exact lt_of_lt_of_le hProb
        (Finset.single_le_sum (f := fun ω' => if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' else 0)
          (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω) |> fun h => by simpa using h)
    exact hP.ne'
  have hWDrift := fullThreeBandKernel_oneStep_weightedOpen_drift_exact hR0RB2 hk hn wt hwt c A hASub ω hProb
    hNotAb hNonempty hALive hB2Le hThinLe1 hSlackAll hQPos hR1NN hHslNN hPthinNN hQGe hR1Le hSlLe σ
  have hQErr := concreteQSlHatGen_inv_step_sub_err hn3 R0 M_dir RB2 hC0 huMax heta1 k c hΔLe1
  dsimp only at hWDrift hQErr
  let W : FullProcessState n (PaperBand1LineIdx n R0) → Band1StateSig R0 → ℝ := fun s τ =>
    weightedStateOpenCount wt s A τ
  have hWAbs : ∀ τ, |W st τ| ≤ ((st.openSet ∩ A).card : ℝ) := fun τ => by
    dsimp only [W]; unfold weightedStateOpenCount
    calc |∑ u ∈ stateLabeledOpenSet st A τ, wt u|
        ≤ ∑ u ∈ stateLabeledOpenSet st A τ, |wt u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ stateLabeledOpenSet st A τ, (1 : ℝ) := Finset.sum_le_sum fun u _ => hwt u
      _ = ((stateLabeledOpenSet st A τ).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((st.openSet ∩ A).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hMetWLe : |metzlerOp rC (W st) σ - W st σ| ≤ 2 * (D_card * R1_max) * ((st.openSet ∩ A).card : ℝ) := by
    rw [metzlerOp_sub_id_eq]
    have hr0 : ∀ d, 0 ≤ rC d := fun d => band1BlockTargetRate_nonneg_nd _ _ _ _ _
    calc |∑ d : PaperBand1DirIdx R0, rC d * ((if σ d = true then W st (Function.update σ d false) else 0) - W st σ)|
        ≤ ∑ d : PaperBand1DirIdx R0, rC d * (2 * ((st.openSet ∩ A).card : ℝ)) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
          rw [abs_mul, abs_of_nonneg (hr0 d)]
          refine mul_le_mul_of_nonneg_left ?_ (hr0 d)
          by_cases h : σ d = true
          · rw [if_pos h]; linarith [abs_sub (W st (Function.update σ d false)) (W st σ), hWAbs (Function.update σ d false), hWAbs σ]
          · rw [if_neg h, zero_sub, abs_neg]; linarith [hWAbs σ, Nat.cast_nonneg (α := ℝ) (st.openSet ∩ A).card]
      _ = (∑ d : PaperBand1DirIdx R0, rC d) * (2 * ((st.openSet ∩ A).card : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (D_card * R1_max) * (2 * ((st.openSet ∩ A).card : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc ∑ d : PaperBand1DirIdx R0, rC d ≤ ∑ _d : PaperBand1DirIdx R0, R1_max := Finset.sum_le_sum fun d _ => hR1Le d
            _ = D_card * R1_max := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 2 * (D_card * R1_max) * ((st.openSet ∩ A).card : ℝ) := by ring
  have hQStepAbs : |1 / qSl (k + 1) - 1 / qSl k| ≤ (1 / qSl (k + 1)) * Δexact := by
    have hRatio : qSl (k + 1) / qSl k = Real.exp (-Δexact) := by
      dsimp only [qSl, Δexact]; unfold concreteQSlHatGen; rw [← Real.exp_sub]; congr 1; ring
    have hInv : 1 / qSl (k + 1) - 1 / qSl k = (1 / qSl (k + 1)) * (1 - Real.exp (-Δexact)) := by
      rw [← hRatio]; field_simp [(hQSlPos k).ne', (hQSlPos (k + 1)).ne']
    have hΔ0 : 0 ≤ Δexact := by
      have hQuad := (concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) k c).1
      have hL0 : 0 ≤ concreteHLowMax C0 uMax eta1 n k +
          concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c * (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold concreteHLowMax
        have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        have hBar0 := concreteAlphaDiscDerivBarGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c
        positivity
      dsimp only [Δexact]; linarith
    rw [hInv, abs_mul, abs_of_pos (one_div_pos.mpr (hQSlPos (k + 1)))]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (hQSlPos (k + 1)).le)
    rw [abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (by linarith : -Δexact ≤ 0)])]
    linarith [Real.add_one_le_exp (-Δexact)]
  -- Split `condExp` of `U(k+1) - U(k)` cleanly into `(W/qSl)` part and optional `-|A| * β` part!
  have hCondW : μ.condExp ℱ k (fun ω' => W (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ / qSl (k + 1) - W st σ / qSl k) ω =
      (1 / qSl (k + 1)) * μ.condExp ℱ k (fun ω' => W (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - W st σ) ω +
      (1 / qSl (k + 1) - 1 / qSl k) * W st σ := by
    have hFn : (fun ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0) =>
          W (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ / qSl (k + 1) - W st σ / qSl k) =
        fun ω' => (1 / qSl (k + 1)) * (W (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - W st σ) +
          (1 / qSl (k + 1) - 1 / qSl k) * W st σ := by
      funext ω'; ring
    rw [hFn, μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k, μ.condExp_const ℱ k _ ω hFib]
  have hCondU : μ.condExp ℱ k (fun ω' => U (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - U k st σ) ω =
      ((1 / qSl (k + 1)) * μ.condExp ℱ k (fun ω' => W (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - W st σ) ω +
       (1 / qSl (k + 1) - 1 / qSl k) * W st σ) -
      (if subBase then (A.card : ℝ) * (band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ) else 0) := by
    have hFn : (fun ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0) =>
          U (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - U k st σ) =
        fun ω' => (W (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ / qSl (k + 1) - W st σ / qSl k) +
          (-(if subBase then (A.card : ℝ) * (band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ) else 0)) := by
      funext ω'; dsimp only [U, W]; split_ifs <;> ring
    rw [hFn, μ.condExp_add ℱ k, hCondW, μ.condExp_const ℱ k _ ω hFib]; ring
  have hMetU : metzlerOp rC (U k st) σ - U k st σ =
      (1 / qSl k) * (metzlerOp rC (W st) σ - W st σ) -
      (if subBase then (A.card : ℝ) * (metzlerOp rC (band1SigProbStep M_dir n k c) σ - band1SigProbStep M_dir n k c σ) else 0) := by
    have hUFn : U k st = fun τ => (1 / qSl k) * W st τ -
        (if subBase then (A.card : ℝ) * band1SigProbStep M_dir n k c τ else 0) := by
      funext τ; dsimp only [U, W]; ring
    rw [hUFn, metzlerOp_sub, metzlerOp_smul]
    cases subBase
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
      have hZ : metzlerOp rC (fun _ => (0 : ℝ)) σ = 0 := by unfold metzlerOp; simp
      rw [hZ]; ring
    · simp only [↓reduceIte, metzlerOp_smul]; ring
  let Δleft : ℝ := spec.hLowMax k +
    concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c * (Real.log (n : ℝ) / (n : ℝ))
  have hAlg : μ.condExp ℱ k (fun ω' => U (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - U k st σ) ω -
        ((metzlerOp rC (U k st) σ - U k st σ) -
         (1 / qSl (k + 1)) * ∑ v ∈ stateLabeledOpenSet st A σ, wt v * deltaB3 v) =
      (1 / qSl (k + 1)) * (μ.condExp ℱ k (fun ω' => W (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - W st σ) ω -
        ((metzlerOp rC (W st) σ - W st σ) - Δleft * W st σ -
         ∑ v ∈ stateLabeledOpenSet st A σ, wt v * deltaB3 v)) +
      ((1 / qSl (k + 1) - 1 / qSl k) - (1 / qSl (k + 1)) * Δleft) * W st σ +
      (1 / qSl (k + 1) - 1 / qSl k) * (metzlerOp rC (W st) σ - W st σ) -
      (if subBase then (A.card : ℝ) * (band1SigProbStep M_dir n (k + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n k c) σ) else 0) := by
    rw [hCondU, hMetU]; split_ifs <;> ring
  rw [hAlg]
  have h1 : |(1 / qSl (k + 1)) * (μ.condExp ℱ k (fun ω' => W (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - W st σ) ω -
        ((metzlerOp rC (W st) σ - W st σ) - Δleft * W st σ -
         ∑ v ∈ stateLabeledOpenSet st A σ, wt v * deltaB3 v))| ≤
      (1 / qSl (k + 1)) * (((st.openSet ∩ A).card : ℝ) * (H_sl_max * P_thin_max + 2 * ((D1 : ℝ) ^ 3) * pairCap1)) := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr (hQSlPos (k + 1)))]
    exact mul_le_mul_of_nonneg_left hWDrift (one_div_nonneg.mpr (hQSlPos (k + 1)).le)
  have h2 : |((1 / qSl (k + 1) - 1 / qSl k) - (1 / qSl (k + 1)) * Δleft) * W st σ| ≤
      (1 / qSl (k + 1)) * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δexact ^ 2) *
        ((st.openSet ∩ A).card : ℝ) := by
    rw [abs_mul]
    exact mul_le_mul hQErr (hWAbs σ) (abs_nonneg _) (le_trans (abs_nonneg _) hQErr)
  have h3 : |(1 / qSl (k + 1) - 1 / qSl k) * (metzlerOp rC (W st) σ - W st σ)| ≤
      (1 / qSl (k + 1)) * Δexact * (2 * (D_card * R1_max) * ((st.openSet ∩ A).card : ℝ)) := by
    rw [abs_mul]
    have hΔ0 : 0 ≤ (1 / qSl (k + 1)) * Δexact := le_trans (abs_nonneg _) hQStepAbs
    exact mul_le_mul hQStepAbs hMetWLe (abs_nonneg _) hΔ0
  have h4 : |(if subBase then (A.card : ℝ) *
        (band1SigProbStep M_dir n (k + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n k c) σ) else 0)| ≤
      if subBase then (A.card : ℝ) * errE else 0 := by
    cases subBase
    · simp
    · simp only [↓reduceIte, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) A.card)]
      have hEul := band1SigProbStep_euler_err hn c σ hcPos hLPos hCapNext hRateLeL
      exact mul_le_mul_of_nonneg_left hEul (Nat.cast_nonneg (α := ℝ) A.card)
  have hTri : ∀ a b c d : ℝ, |a + b + c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
    linarith [abs_sub (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  refine le_trans (hTri _ _ _ _) ?_
  linarith [h1, h2, h3, h4]

private def prod3BoolEquiv (D : Type*) :
    ((D → Bool) × (D → Bool) × (D → Bool)) ≃ (Fin 3 × D → Bool) where
  toFun := fun ⟨σ₁, σ₂, σ₃⟩ ⟨i, d⟩ => if i = 0 then σ₁ d else if i = 1 then σ₂ d else σ₃ d
  invFun := fun σ => (fun d => σ (0, d), fun d => σ (1, d), fun d => σ (2, d))
  left_inv := fun ⟨σ₁, σ₂, σ₃⟩ => by ext d <;> simp
  right_inv := fun σ => by
    funext ⟨⟨i, hi⟩, d⟩
    interval_cases i <;> rfl

private def prod2BoolEquiv (D : Type*) :
    ((D → Bool) × (D → Bool)) ≃ (Fin 2 × D → Bool) where
  toFun := fun ⟨σ₂, σ₃⟩ ⟨i, d⟩ => if i = 0 then σ₂ d else σ₃ d
  invFun := fun σ => (fun d => σ (0, d), fun d => σ (1, d))
  left_inv := fun ⟨σ₂, σ₃⟩ => by ext d <;> simp
  right_inv := fun σ => by
    funext ⟨⟨i, hi⟩, d⟩
    interval_cases i <;> rfl

/-- **ABSTRACT 3-FACTOR DISCRETE TENSOR PRODUCT DRIFT (`condExp_prod3_fluct_sub_metzler`)**:
    Given deterministic functions `f1_cur, f1_next, f2_cur, f2_next` and an adapted random vector
    `U_cur, U_next` on coordinate 2, reduces its conditional drift to `metzlerOp rVec` plus the
    exact `δ_term` and `O(1/n²)` cross-terms! (Polymorphic over `D` for instant elaboration.) -/
lemma condExp_prod3_fluct_sub_metzler {Ω D : Type*} [Fintype Ω] [Fintype D] [DecidableEq D]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (k : ℕ) (ω : Ω) (hFib : μ.fiberProb ℱ k ω ≠ 0)
    (r1 r2 r3 : D → ℝ)
    (f1_cur f1_next f2_cur f2_next : (D → Bool) → ℝ)
    {errE_tot varB : ℝ}
    (hSum1 : (∑ σ : D → Bool, |f1_cur σ|) ≤ 1)
    (hSum2 : (∑ σ : D → Bool, |f2_cur σ|) ≤ 1)
    (hV1 : (∑ σ : D → Bool, |f1_next σ - f1_cur σ|) ≤ varB)
    (hV2 : (∑ σ : D → Bool, |f2_next σ - f2_cur σ|) ≤ varB)
    (hE1 : (∑ σ : D → Bool, |f1_next σ - metzlerOp r1 f1_cur σ|) ≤ errE_tot)
    (hE2 : (∑ σ : D → Bool, |f2_next σ - metzlerOp r2 f2_cur σ|) ≤ errE_tot)
    (U_cur U_next : Ω → (D → Bool) → ℝ)
    (hUCurMeas : ∀ τ ω', ℱ.hist k ω' = ℱ.hist k ω → U_cur ω' τ = U_cur ω τ)
    (δ_term : (D → Bool) → ℝ)
    {E_drift M_U M_ΔU : ℝ}
    (hUDrift : (∑ τ : D → Bool,
      |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω -
        ((metzlerOp r3 (U_cur ω) τ - U_cur ω τ) - δ_term τ)|) ≤ E_drift)
    (hUCard : (∑ τ : D → Bool, |U_cur ω τ|) ≤ M_U)
    (hUΔCard : (∑ τ : D → Bool, |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω|) ≤ M_ΔU) :
    let rVec : Fin 3 × D → ℝ := fun ⟨i, d⟩ =>
      match i with | ⟨0, _⟩ => r1 d | ⟨1, _⟩ => r2 d | ⟨2, _⟩ => r3 d
    let G_cur : (Fin 3 × D → Bool) → ℝ := fun σ =>
      f1_cur (fun d => σ (0, d)) * f2_cur (fun d => σ (1, d)) * U_cur ω (fun d => σ (2, d))
    let G_next : Ω → (Fin 3 × D → Bool) → ℝ := fun ω' σ =>
      f1_next (fun d => σ (0, d)) * f2_next (fun d => σ (1, d)) * U_next ω' (fun d => σ (2, d))
    (∑ σ : Fin 3 × D → Bool,
      |μ.condExp ℱ k (fun ω' => G_next ω' σ - G_cur σ) ω -
        ((metzlerOp rVec G_cur σ - G_cur σ) -
         f1_cur (fun d => σ (0, d)) * f2_cur (fun d => σ (1, d)) * δ_term (fun d => σ (2, d)))|) ≤
      E_drift + (2 * errE_tot + varB ^ 2) * M_U + (2 * varB + varB ^ 2) * M_ΔU := by
  intro rVec G_cur G_next
  let dU : (D → Bool) → ℝ := fun τ => μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω
  have hCondG : ∀ σ : Fin 3 × D → Bool,
      μ.condExp ℱ k (fun ω' => G_next ω' σ - G_cur σ) ω =
      f1_next (fun d => σ (0, d)) * f2_next (fun d => σ (1, d)) * dU (fun d => σ (2, d)) +
      (f1_next (fun d => σ (0, d)) * f2_next (fun d => σ (1, d)) -
       f1_cur (fun d => σ (0, d)) * f2_cur (fun d => σ (1, d))) * U_cur ω (fun d => σ (2, d)) := by
    intro σ
    set σ₁ : D → Bool := fun d => σ (0, d)
    set σ₂ : D → Bool := fun d => σ (1, d)
    set σ₃ : D → Bool := fun d => σ (2, d)
    have hCong : μ.condExp ℱ k (fun ω' => G_next ω' σ - G_cur σ) ω =
        μ.condExp ℱ k (fun ω' =>
          (f1_next σ₁ * f2_next σ₂) * (U_next ω' σ₃ - U_cur ω' σ₃) +
          (f1_next σ₁ * f2_next σ₂ - f1_cur σ₁ * f2_cur σ₂) * U_cur ω σ₃) ω := by
      unfold FinProbSpace.condExp
      rw [ite_eq_right_iff.mpr fun h => absurd h hFib, ite_eq_right_iff.mpr fun h => absurd h hFib]
      congr 1; refine Finset.sum_congr rfl fun ω' _ => ?_
      by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
      · rw [if_pos hH, if_pos hH]; congr 1
        dsimp only [G_next, G_cur]
        rw [hUCurMeas σ₃ ω' hH]; ring
      · simp [hH]
    rw [hCong, μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k, μ.condExp_const ℱ k _ ω hFib]
  have hSumTriple : ∀ (g1 g2 g3 : (D → Bool) → ℝ),
      (∑ σ : Fin 3 × D → Bool,
        |g1 (fun d => σ (0, d)) * g2 (fun d => σ (1, d)) * g3 (fun d => σ (2, d))|) =
      (∑ σ₁, |g1 σ₁|) * (∑ σ₂, |g2 σ₂|) * (∑ σ₃, |g3 σ₃|) := by
    intro g1 g2 g3
    rw [← Equiv.sum_comp (prod3BoolEquiv D)]
    simp only [Fintype.sum_prod_type]
    have hAt : ∀ σ₁ σ₂ σ₃,
        |g1 (fun d => prod3BoolEquiv D (σ₁, σ₂, σ₃) (0, d)) *
         g2 (fun d => prod3BoolEquiv D (σ₁, σ₂, σ₃) (1, d)) *
         g3 (fun d => prod3BoolEquiv D (σ₁, σ₂, σ₃) (2, d))| = |g1 σ₁| * |g2 σ₂| * |g3 σ₃| := fun σ₁ σ₂ σ₃ => by
      change |g1 σ₁ * g2 σ₂ * g3 σ₃| = |g1 σ₁| * |g2 σ₂| * |g3 σ₃|
      rw [abs_mul, abs_mul]
    simp_rw [hAt]
    have hOut : ∀ a b : ℝ, (∑ σ₃ : D → Bool, a * b * |g3 σ₃|) = a * b * ∑ σ₃, |g3 σ₃| :=
      fun a b => (Finset.mul_sum _ _ _).symm
    simp_rw [hOut, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have hPt : ∀ σ : Fin 3 × D → Bool,
      |μ.condExp ℱ k (fun ω' => G_next ω' σ - G_cur σ) ω -
        ((metzlerOp rVec G_cur σ - G_cur σ) -
         f1_cur (fun d => σ (0, d)) * f2_cur (fun d => σ (1, d)) * δ_term (fun d => σ (2, d)))| ≤
        |f1_cur (fun d => σ (0, d)) * f2_cur (fun d => σ (1, d)) *
          (dU (fun d => σ (2, d)) - ((metzlerOp r3 (U_cur ω) (fun d => σ (2, d)) - U_cur ω (fun d => σ (2, d))) - δ_term (fun d => σ (2, d))))| +
        |(f1_next (fun d => σ (0, d)) - metzlerOp r1 f1_cur (fun d => σ (0, d))) * f2_cur (fun d => σ (1, d)) * U_cur ω (fun d => σ (2, d))| +
        |f1_cur (fun d => σ (0, d)) * (f2_next (fun d => σ (1, d)) - metzlerOp r2 f2_cur (fun d => σ (1, d))) * U_cur ω (fun d => σ (2, d))| +
        |(f1_next (fun d => σ (0, d)) - f1_cur (fun d => σ (0, d))) * (f2_next (fun d => σ (1, d)) - f2_cur (fun d => σ (1, d))) * U_cur ω (fun d => σ (2, d))| +
        |(f1_next (fun d => σ (0, d)) - f1_cur (fun d => σ (0, d))) * f2_cur (fun d => σ (1, d)) * dU (fun d => σ (2, d))| +
        |f1_cur (fun d => σ (0, d)) * (f2_next (fun d => σ (1, d)) - f2_cur (fun d => σ (1, d))) * dU (fun d => σ (2, d))| +
        |(f1_next (fun d => σ (0, d)) - f1_cur (fun d => σ (0, d))) * (f2_next (fun d => σ (1, d)) - f2_cur (fun d => σ (1, d))) * dU (fun d => σ (2, d))| := by
    intro σ
    rw [hCondG σ]
    have hTens := metzlerOp_prod3_tensor r1 r2 r3 f1_cur f2_cur (U_cur ω) σ
    dsimp only at hTens
    have hMetEq : metzlerOp rVec G_cur σ - G_cur σ =
        (metzlerOp r1 f1_cur (fun d => σ (0, d)) - f1_cur (fun d => σ (0, d))) * f2_cur (fun d => σ (1, d)) * U_cur ω (fun d => σ (2, d)) +
        f1_cur (fun d => σ (0, d)) * (metzlerOp r2 f2_cur (fun d => σ (1, d)) - f2_cur (fun d => σ (1, d))) * U_cur ω (fun d => σ (2, d)) +
        f1_cur (fun d => σ (0, d)) * f2_cur (fun d => σ (1, d)) * (metzlerOp r3 (U_cur ω) (fun d => σ (2, d)) - U_cur ω (fun d => σ (2, d))) := hTens
    rw [hMetEq]
    have hId : (f1_next (fun d => σ (0, d)) * f2_next (fun d => σ (1, d)) * dU (fun d => σ (2, d)) +
        (f1_next (fun d => σ (0, d)) * f2_next (fun d => σ (1, d)) - f1_cur (fun d => σ (0, d)) * f2_cur (fun d => σ (1, d))) *
          U_cur ω (fun d => σ (2, d))) -
        (((metzlerOp r1 f1_cur (fun d => σ (0, d)) - f1_cur (fun d => σ (0, d))) * f2_cur (fun d => σ (1, d)) * U_cur ω (fun d => σ (2, d)) +
          f1_cur (fun d => σ (0, d)) * (metzlerOp r2 f2_cur (fun d => σ (1, d)) - f2_cur (fun d => σ (1, d))) * U_cur ω (fun d => σ (2, d)) +
          f1_cur (fun d => σ (0, d)) * f2_cur (fun d => σ (1, d)) * (metzlerOp r3 (U_cur ω) (fun d => σ (2, d)) - U_cur ω (fun d => σ (2, d)))) -
         f1_cur (fun d => σ (0, d)) * f2_cur (fun d => σ (1, d)) * δ_term (fun d => σ (2, d))) =
        f1_cur (fun d => σ (0, d)) * f2_cur (fun d => σ (1, d)) *
          (dU (fun d => σ (2, d)) - ((metzlerOp r3 (U_cur ω) (fun d => σ (2, d)) - U_cur ω (fun d => σ (2, d))) - δ_term (fun d => σ (2, d)))) +
        (f1_next (fun d => σ (0, d)) - metzlerOp r1 f1_cur (fun d => σ (0, d))) * f2_cur (fun d => σ (1, d)) * U_cur ω (fun d => σ (2, d)) +
        f1_cur (fun d => σ (0, d)) * (f2_next (fun d => σ (1, d)) - metzlerOp r2 f2_cur (fun d => σ (1, d))) * U_cur ω (fun d => σ (2, d)) +
        (f1_next (fun d => σ (0, d)) - f1_cur (fun d => σ (0, d))) * (f2_next (fun d => σ (1, d)) - f2_cur (fun d => σ (1, d))) * U_cur ω (fun d => σ (2, d)) +
        (f1_next (fun d => σ (0, d)) - f1_cur (fun d => σ (0, d))) * f2_cur (fun d => σ (1, d)) * dU (fun d => σ (2, d)) +
        f1_cur (fun d => σ (0, d)) * (f2_next (fun d => σ (1, d)) - f2_cur (fun d => σ (1, d))) * dU (fun d => σ (2, d)) +
        (f1_next (fun d => σ (0, d)) - f1_cur (fun d => σ (0, d))) * (f2_next (fun d => σ (1, d)) - f2_cur (fun d => σ (1, d))) * dU (fun d => σ (2, d)) := by ring
    rw [hId]
    have hTri : ∀ a b c d e f g : ℝ, |a + b + c + d + e + f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := fun a b c d e f g => by
      linarith [abs_add_le (a + b + c + d + e + f) g, abs_add_le (a + b + c + d + e) f,
        abs_add_le (a + b + c + d) e, abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
    exact hTri _ _ _ _ _ _ _
  have hSum7 : (∑ σ : Fin 3 × D → Bool,
      |μ.condExp ℱ k (fun ω' => G_next ω' σ - G_cur σ) ω -
        ((metzlerOp rVec G_cur σ - G_cur σ) -
         f1_cur (fun d => σ (0, d)) * f2_cur (fun d => σ (1, d)) * δ_term (fun d => σ (2, d)))|) ≤
      (∑ σ₁, |f1_cur σ₁|) * (∑ σ₂, |f2_cur σ₂|) * (∑ τ, |dU τ - ((metzlerOp r3 (U_cur ω) τ - U_cur ω τ) - δ_term τ)|) +
      (∑ σ₁, |f1_next σ₁ - metzlerOp r1 f1_cur σ₁|) * (∑ σ₂, |f2_cur σ₂|) * (∑ τ, |U_cur ω τ|) +
      (∑ σ₁, |f1_cur σ₁|) * (∑ σ₂, |f2_next σ₂ - metzlerOp r2 f2_cur σ₂|) * (∑ τ, |U_cur ω τ|) +
      (∑ σ₁, |f1_next σ₁ - f1_cur σ₁|) * (∑ σ₂, |f2_next σ₂ - f2_cur σ₂|) * (∑ τ, |U_cur ω τ|) +
      (∑ σ₁, |f1_next σ₁ - f1_cur σ₁|) * (∑ σ₂, |f2_cur σ₂|) * (∑ τ, |dU τ|) +
      (∑ σ₁, |f1_cur σ₁|) * (∑ σ₂, |f2_next σ₂ - f2_cur σ₂|) * (∑ τ, |dU τ|) +
      (∑ σ₁, |f1_next σ₁ - f1_cur σ₁|) * (∑ σ₂, |f2_next σ₂ - f2_cur σ₂|) * (∑ τ, |dU τ|) := by
    refine le_trans (Finset.sum_le_sum fun σ _ => hPt σ) ?_
    simp_rw [Finset.sum_add_distrib]
    rw [hSumTriple f1_cur f2_cur (fun τ => dU τ - ((metzlerOp r3 (U_cur ω) τ - U_cur ω τ) - δ_term τ)),
        hSumTriple (fun τ => f1_next τ - metzlerOp r1 f1_cur τ) f2_cur (U_cur ω),
        hSumTriple f1_cur (fun τ => f2_next τ - metzlerOp r2 f2_cur τ) (U_cur ω),
        hSumTriple (fun τ => f1_next τ - f1_cur τ) (fun τ => f2_next τ - f2_cur τ) (U_cur ω),
        hSumTriple (fun τ => f1_next τ - f1_cur τ) f2_cur dU,
        hSumTriple f1_cur (fun τ => f2_next τ - f2_cur τ) dU,
        hSumTriple (fun τ => f1_next τ - f1_cur τ) (fun τ => f2_next τ - f2_cur τ) dU]
  have hNN : ∀ g : (D → Bool) → ℝ, 0 ≤ ∑ σ, |g σ| := fun g => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hProd3 : ∀ {a b c a' b' c' : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ≤ a' → b ≤ b' → c ≤ c' →
      a * b * c ≤ a' * b' * c' := fun ha hb hc h1 h2 h3 =>
    mul_le_mul (mul_le_mul h1 h2 hb (le_trans ha h1)) h3 hc (mul_nonneg (le_trans ha h1) (le_trans hb h2))
  have t1 := hProd3 (hNN _) (hNN _) (hNN _) hSum1 hSum2 hUDrift
  have t2 := hProd3 (hNN _) (hNN _) (hNN _) hE1 hSum2 hUCard
  have t3 := hProd3 (hNN _) (hNN _) (hNN _) hSum1 hE2 hUCard
  have t4 := hProd3 (hNN _) (hNN _) (hNN _) hV1 hV2 hUCard
  have t5 := hProd3 (hNN _) (hNN _) (hNN _) hV1 hSum2 hUΔCard
  have t6 := hProd3 (hNN _) (hNN _) (hNN _) hSum1 hV2 hUΔCard
  have t7 := hProd3 (hNN _) (hNN _) (hNN _) hV1 hV2 hUΔCard
  linarith

/-- Permuted abstract 3-factor tensor product drift (`U` on coordinate 1). -/
lemma condExp_prod3_fluct_mid_sub_metzler {Ω D : Type*} [Fintype Ω] [Fintype D] [DecidableEq D]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (k : ℕ) (ω : Ω) (hFib : μ.fiberProb ℱ k ω ≠ 0)
    (r1 r2 r3 : D → ℝ)
    (f1_cur f1_next f3_cur f3_next : (D → Bool) → ℝ)
    {errE_tot varB : ℝ}
    (hSum1 : (∑ σ : D → Bool, |f1_cur σ|) ≤ 1)
    (hSum3 : (∑ σ : D → Bool, |f3_cur σ|) ≤ 1)
    (hV1 : (∑ σ : D → Bool, |f1_next σ - f1_cur σ|) ≤ varB)
    (hV3 : (∑ σ : D → Bool, |f3_next σ - f3_cur σ|) ≤ varB)
    (hE1 : (∑ σ : D → Bool, |f1_next σ - metzlerOp r1 f1_cur σ|) ≤ errE_tot)
    (hE3 : (∑ σ : D → Bool, |f3_next σ - metzlerOp r3 f3_cur σ|) ≤ errE_tot)
    (U_cur U_next : Ω → (D → Bool) → ℝ)
    (hUCurMeas : ∀ τ ω', ℱ.hist k ω' = ℱ.hist k ω → U_cur ω' τ = U_cur ω τ)
    (δ_term : (D → Bool) → ℝ)
    {E_drift M_U M_ΔU : ℝ}
    (hUDrift : (∑ τ : D → Bool,
      |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω -
        ((metzlerOp r2 (U_cur ω) τ - U_cur ω τ) - δ_term τ)|) ≤ E_drift)
    (hUCard : (∑ τ : D → Bool, |U_cur ω τ|) ≤ M_U)
    (hUΔCard : (∑ τ : D → Bool, |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω|) ≤ M_ΔU) :
    let rVec : Fin 3 × D → ℝ := fun ⟨i, d⟩ =>
      match i with | ⟨0, _⟩ => r1 d | ⟨1, _⟩ => r2 d | ⟨2, _⟩ => r3 d
    let G_cur : (Fin 3 × D → Bool) → ℝ := fun σ =>
      U_cur ω (fun d => σ (1, d)) * f1_cur (fun d => σ (0, d)) * f3_cur (fun d => σ (2, d))
    let G_next : Ω → (Fin 3 × D → Bool) → ℝ := fun ω' σ =>
      U_next ω' (fun d => σ (1, d)) * f1_next (fun d => σ (0, d)) * f3_next (fun d => σ (2, d))
    (∑ σ : Fin 3 × D → Bool,
      |μ.condExp ℱ k (fun ω' => G_next ω' σ - G_cur σ) ω -
        ((metzlerOp rVec G_cur σ - G_cur σ) -
         δ_term (fun d => σ (1, d)) * f1_cur (fun d => σ (0, d)) * f3_cur (fun d => σ (2, d)))|) ≤
      E_drift + (2 * errE_tot + varB ^ 2) * M_U + (2 * varB + varB ^ 2) * M_ΔU := by
  intro rVec G_cur G_next
  let sw : Fin 3 × D ≃ Fin 3 × D :=
    { toFun := fun ⟨i, d⟩ => (if i = 0 then 0 else if i = 1 then 2 else 1, d)
      invFun := fun ⟨i, d⟩ => (if i = 0 then 0 else if i = 1 then 2 else 1, d)
      left_inv := fun ⟨⟨i, hi⟩, d⟩ => by interval_cases i <;> rfl
      right_inv := fun ⟨⟨i, hi⟩, d⟩ => by interval_cases i <;> rfl }
  let eqv : (Fin 3 × D → Bool) ≃ (Fin 3 × D → Bool) :=
    { toFun := fun σ x => σ (sw x)
      invFun := fun σ x => σ (sw x)
      left_inv := fun σ => funext fun x => congrArg σ (sw.left_inv x)
      right_inv := fun σ => funext fun x => congrArg σ (sw.right_inv x) }
  have hBase := condExp_prod3_fluct_sub_metzler μ ℱ k ω hFib r1 r3 r2 f1_cur f1_next f3_cur f3_next
    hSum1 hSum3 hV1 hV3 hE1 hE3 U_cur U_next hUCurMeas δ_term hUDrift hUCard hUΔCard
  dsimp only at hBase
  rw [← Equiv.sum_comp eqv]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_)) hBase
  congr 1
  have hEqCur : ∀ τ, G_cur (eqv τ) =
      f1_cur (fun d => τ (0, d)) * f3_cur (fun d => τ (1, d)) * U_cur ω (fun d => τ (2, d)) := fun τ => by
    change U_cur ω (fun d => τ (2, d)) * f1_cur (fun d => τ (0, d)) * f3_cur (fun d => τ (1, d)) = _
    ring
  have hEqNext : ∀ ω', G_next ω' (eqv σ) =
      f1_next (fun d => σ (0, d)) * f3_next (fun d => σ (1, d)) * U_next ω' (fun d => σ (2, d)) := fun ω' => by
    change U_next ω' (fun d => σ (2, d)) * f1_next (fun d => σ (0, d)) * f3_next (fun d => σ (1, d)) = _
    ring
  have hCondEq : μ.condExp ℱ k (fun ω' => G_next ω' (eqv σ) - G_cur (eqv σ)) ω =
      μ.condExp ℱ k (fun ω' =>
        f1_next (fun d => σ (0, d)) * f3_next (fun d => σ (1, d)) * U_next ω' (fun d => σ (2, d)) -
        f1_cur (fun d => σ (0, d)) * f3_cur (fun d => σ (1, d)) * U_cur ω (fun d => σ (2, d))) ω := by
    congr 1; funext ω'; rw [hEqNext ω', hEqCur σ]
  have hMetEq : metzlerOp rVec G_cur (eqv σ) - G_cur (eqv σ) =
      metzlerOp (fun ⟨i, d⟩ => match i with | ⟨0, _⟩ => r1 d | ⟨1, _⟩ => r3 d | ⟨2, _⟩ => r2 d)
        (fun τ => f1_cur (fun d => τ (0, d)) * f3_cur (fun d => τ (1, d)) * U_cur ω (fun d => τ (2, d))) σ -
      f1_cur (fun d => σ (0, d)) * f3_cur (fun d => σ (1, d)) * U_cur ω (fun d => σ (2, d)) := by
    rw [metzlerOp_sub_id_eq, metzlerOp_sub_id_eq, ← Equiv.sum_comp sw]
    refine Finset.sum_congr rfl fun ⟨⟨i, hi⟩, d⟩ _ => ?_
    have hR : rVec (sw (⟨i, hi⟩, d)) = (match (⟨i, hi⟩ : Fin 3) with | ⟨0, _⟩ => r1 d | ⟨1, _⟩ => r3 d | ⟨2, _⟩ => r2 d) := by
      interval_cases i <;> rfl
    have hS : eqv σ (sw (⟨i, hi⟩, d)) = σ (⟨i, hi⟩, d) := by interval_cases i <;> rfl
    have hUpd : Function.update (eqv σ) (sw (⟨i, hi⟩, d)) false = eqv (Function.update σ (⟨i, hi⟩, d) false) := by
      funext x
      by_cases hx : x = sw (⟨i, hi⟩, d)
      · subst hx; rw [Function.update_self]; change false = Function.update σ (⟨i, hi⟩, d) false (sw (sw (⟨i, hi⟩, d)))
        rw [show sw (sw (⟨i, hi⟩, d)) = (⟨i, hi⟩, d) from by interval_cases i <;> rfl, Function.update_self]
      · have hx' : sw x ≠ (⟨i, hi⟩, d) := fun h => hx (by rw [← h]; exact (sw.right_inv x).symm)
        rw [Function.update_of_ne hx]; change σ (sw x) = Function.update σ (⟨i, hi⟩, d) false (sw x)
        rw [Function.update_of_ne hx']
    rw [hR, hS, hUpd, hEqCur, hEqCur]
  have hDelEq : δ_term (fun d => eqv σ (1, d)) * f1_cur (fun d => eqv σ (0, d)) * f3_cur (fun d => eqv σ (2, d)) =
      f1_cur (fun d => σ (0, d)) * f3_cur (fun d => σ (1, d)) * δ_term (fun d => σ (2, d)) := by
    change δ_term (fun d => σ (2, d)) * f1_cur (fun d => σ (0, d)) * f3_cur (fun d => σ (1, d)) = _
    ring
  rw [hCondEq, hMetEq, hDelEq]

/-- Permuted abstract 3-factor tensor product drift (`U` on coordinate 0). -/
lemma condExp_prod3_fluct_fst_sub_metzler {Ω D : Type*} [Fintype Ω] [Fintype D] [DecidableEq D]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (k : ℕ) (ω : Ω) (hFib : μ.fiberProb ℱ k ω ≠ 0)
    (r1 r2 r3 : D → ℝ)
    (f2_cur f2_next f3_cur f3_next : (D → Bool) → ℝ)
    {errE_tot varB : ℝ}
    (hSum2 : (∑ σ : D → Bool, |f2_cur σ|) ≤ 1)
    (hSum3 : (∑ σ : D → Bool, |f3_cur σ|) ≤ 1)
    (hV2 : (∑ σ : D → Bool, |f2_next σ - f2_cur σ|) ≤ varB)
    (hV3 : (∑ σ : D → Bool, |f3_next σ - f3_cur σ|) ≤ varB)
    (hE2 : (∑ σ : D → Bool, |f2_next σ - metzlerOp r2 f2_cur σ|) ≤ errE_tot)
    (hE3 : (∑ σ : D → Bool, |f3_next σ - metzlerOp r3 f3_cur σ|) ≤ errE_tot)
    (U_cur U_next : Ω → (D → Bool) → ℝ)
    (hUCurMeas : ∀ τ ω', ℱ.hist k ω' = ℱ.hist k ω → U_cur ω' τ = U_cur ω τ)
    (δ_term : (D → Bool) → ℝ)
    {E_drift M_U M_ΔU : ℝ}
    (hUDrift : (∑ τ : D → Bool,
      |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω -
        ((metzlerOp r1 (U_cur ω) τ - U_cur ω τ) - δ_term τ)|) ≤ E_drift)
    (hUCard : (∑ τ : D → Bool, |U_cur ω τ|) ≤ M_U)
    (hUΔCard : (∑ τ : D → Bool, |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω|) ≤ M_ΔU) :
    let rVec : Fin 3 × D → ℝ := fun ⟨i, d⟩ =>
      match i with | ⟨0, _⟩ => r1 d | ⟨1, _⟩ => r2 d | ⟨2, _⟩ => r3 d
    let G_cur : (Fin 3 × D → Bool) → ℝ := fun σ =>
      U_cur ω (fun d => σ (0, d)) * f2_cur (fun d => σ (1, d)) * f3_cur (fun d => σ (2, d))
    let G_next : Ω → (Fin 3 × D → Bool) → ℝ := fun ω' σ =>
      U_next ω' (fun d => σ (0, d)) * f2_next (fun d => σ (1, d)) * f3_next (fun d => σ (2, d))
    (∑ σ : Fin 3 × D → Bool,
      |μ.condExp ℱ k (fun ω' => G_next ω' σ - G_cur σ) ω -
        ((metzlerOp rVec G_cur σ - G_cur σ) -
         δ_term (fun d => σ (0, d)) * f2_cur (fun d => σ (1, d)) * f3_cur (fun d => σ (2, d)))|) ≤
      E_drift + (2 * errE_tot + varB ^ 2) * M_U + (2 * varB + varB ^ 2) * M_ΔU := by
  intro rVec G_cur G_next
  let sw : Fin 3 × D ≃ Fin 3 × D :=
    { toFun := fun ⟨i, d⟩ => (if i = 0 then 2 else if i = 1 then 1 else 0, d)
      invFun := fun ⟨i, d⟩ => (if i = 0 then 2 else if i = 1 then 1 else 0, d)
      left_inv := fun ⟨⟨i, hi⟩, d⟩ => by interval_cases i <;> rfl
      right_inv := fun ⟨⟨i, hi⟩, d⟩ => by interval_cases i <;> rfl }
  let eqv : (Fin 3 × D → Bool) ≃ (Fin 3 × D → Bool) :=
    { toFun := fun σ x => σ (sw x)
      invFun := fun σ x => σ (sw x)
      left_inv := fun σ => funext fun x => congrArg σ (sw.left_inv x)
      right_inv := fun σ => funext fun x => congrArg σ (sw.right_inv x) }
  have hBase := condExp_prod3_fluct_sub_metzler μ ℱ k ω hFib r3 r2 r1 f3_cur f3_next f2_cur f2_next
    hSum3 hSum2 hV3 hV2 hE3 hE2 U_cur U_next hUCurMeas δ_term hUDrift hUCard hUΔCard
  dsimp only at hBase
  rw [← Equiv.sum_comp eqv]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_)) hBase
  congr 1
  have hEqCur : ∀ τ, G_cur (eqv τ) =
      f3_cur (fun d => τ (0, d)) * f2_cur (fun d => τ (1, d)) * U_cur ω (fun d => τ (2, d)) := fun τ => by
    change U_cur ω (fun d => τ (2, d)) * f2_cur (fun d => τ (1, d)) * f3_cur (fun d => τ (0, d)) = _
    ring
  have hEqNext : ∀ ω', G_next ω' (eqv σ) =
      f3_next (fun d => σ (0, d)) * f2_next (fun d => σ (1, d)) * U_next ω' (fun d => σ (2, d)) := fun ω' => by
    change U_next ω' (fun d => σ (2, d)) * f2_next (fun d => σ (1, d)) * f3_next (fun d => σ (0, d)) = _
    ring
  have hCondEq : μ.condExp ℱ k (fun ω' => G_next ω' (eqv σ) - G_cur (eqv σ)) ω =
      μ.condExp ℱ k (fun ω' =>
        f3_next (fun d => σ (0, d)) * f2_next (fun d => σ (1, d)) * U_next ω' (fun d => σ (2, d)) -
        f3_cur (fun d => σ (0, d)) * f2_cur (fun d => σ (1, d)) * U_cur ω (fun d => σ (2, d))) ω := by
    congr 1; funext ω'; rw [hEqNext ω', hEqCur σ]
  have hMetEq : metzlerOp rVec G_cur (eqv σ) - G_cur (eqv σ) =
      metzlerOp (fun ⟨i, d⟩ => match i with | ⟨0, _⟩ => r3 d | ⟨1, _⟩ => r2 d | ⟨2, _⟩ => r1 d)
        (fun τ => f3_cur (fun d => τ (0, d)) * f2_cur (fun d => τ (1, d)) * U_cur ω (fun d => τ (2, d))) σ -
      f3_cur (fun d => σ (0, d)) * f2_cur (fun d => σ (1, d)) * U_cur ω (fun d => σ (2, d)) := by
    rw [metzlerOp_sub_id_eq, metzlerOp_sub_id_eq, ← Equiv.sum_comp sw]
    refine Finset.sum_congr rfl fun ⟨⟨i, hi⟩, d⟩ _ => ?_
    have hR : rVec (sw (⟨i, hi⟩, d)) = (match (⟨i, hi⟩ : Fin 3) with | ⟨0, _⟩ => r3 d | ⟨1, _⟩ => r2 d | ⟨2, _⟩ => r1 d) := by
      interval_cases i <;> rfl
    have hS : eqv σ (sw (⟨i, hi⟩, d)) = σ (⟨i, hi⟩, d) := by interval_cases i <;> rfl
    have hUpd : Function.update (eqv σ) (sw (⟨i, hi⟩, d)) false = eqv (Function.update σ (⟨i, hi⟩, d) false) := by
      funext x
      by_cases hx : x = sw (⟨i, hi⟩, d)
      · subst hx; rw [Function.update_self]; change false = Function.update σ (⟨i, hi⟩, d) false (sw (sw (⟨i, hi⟩, d)))
        rw [show sw (sw (⟨i, hi⟩, d)) = (⟨i, hi⟩, d) from by interval_cases i <;> rfl, Function.update_self]
      · have hx' : sw x ≠ (⟨i, hi⟩, d) := fun h => hx (by rw [← h]; exact (sw.right_inv x).symm)
        rw [Function.update_of_ne hx]; change σ (sw x) = Function.update σ (⟨i, hi⟩, d) false (sw x)
        rw [Function.update_of_ne hx']
    rw [hR, hS, hUpd, hEqCur, hEqCur]
  have hDelEq : δ_term (fun d => eqv σ (0, d)) * f2_cur (fun d => eqv σ (1, d)) * f3_cur (fun d => eqv σ (2, d)) =
      f3_cur (fun d => σ (0, d)) * f2_cur (fun d => σ (1, d)) * δ_term (fun d => σ (2, d)) := by
    change δ_term (fun d => σ (2, d)) * f2_cur (fun d => σ (1, d)) * f3_cur (fun d => σ (0, d)) = _
    ring
  rw [hCondEq, hMetEq, hDelEq]

/-- **ABSTRACT 2-FACTOR DISCRETE TENSOR PRODUCT DRIFT (`condExp_prod2_fluct_sub_metzler`)**:
    Handles `ρ(t) * f2(t, σ₂) * U(t, s, σ₃)` (`S_k, Ŝ_k` fluctuation terms), separating the
    exact creation term `(ρ_next - ρ_cur) * f2_cur * U_cur`! (Polymorphic over `D`.) -/
lemma condExp_prod2_fluct_sub_metzler {Ω D : Type*} [Fintype Ω] [Fintype D] [DecidableEq D]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (k : ℕ) (ω : Ω) (hFib : μ.fiberProb ℱ k ω ≠ 0)
    (r2 r3 : D → ℝ)
    (f2_cur f2_next : (D → Bool) → ℝ)
    {errE_tot varB : ℝ}
    (hSum2 : (∑ σ : D → Bool, |f2_cur σ|) ≤ 1)
    (hV2 : (∑ σ : D → Bool, |f2_next σ - f2_cur σ|) ≤ varB)
    (hE2 : (∑ σ : D → Bool, |f2_next σ - metzlerOp r2 f2_cur σ|) ≤ errE_tot)
    (ρ_cur ρ_next : ℝ) (hρCur0 : 0 ≤ ρ_cur) (hρLe : ρ_cur ≤ ρ_next)
    (U_cur U_next : Ω → (D → Bool) → ℝ)
    (hUCurMeas : ∀ τ ω', ℱ.hist k ω' = ℱ.hist k ω → U_cur ω' τ = U_cur ω τ)
    (δ_term : (D → Bool) → ℝ)
    {E_drift M_U M_ΔU : ℝ}
    (hUDrift : (∑ τ : D → Bool,
      |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω -
        ((metzlerOp r3 (U_cur ω) τ - U_cur ω τ) - δ_term τ)|) ≤ E_drift)
    (hUCard : (∑ τ : D → Bool, |U_cur ω τ|) ≤ M_U)
    (hUΔCard : (∑ τ : D → Bool, |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω|) ≤ M_ΔU) :
    let rVec : Fin 2 × D → ℝ := fun ⟨i, d⟩ =>
      match i with | ⟨0, _⟩ => r2 d | ⟨1, _⟩ => r3 d
    let G_cur : (Fin 2 × D → Bool) → ℝ := fun σ =>
      ρ_cur * (f2_cur (fun d => σ (0, d)) * U_cur ω (fun d => σ (1, d)))
    let G_next : Ω → (Fin 2 × D → Bool) → ℝ := fun ω' σ =>
      ρ_next * (f2_next (fun d => σ (0, d)) * U_next ω' (fun d => σ (1, d)))
    (∑ σ : Fin 2 × D → Bool,
      |μ.condExp ℱ k (fun ω' => G_next ω' σ - G_cur σ) ω -
        ((metzlerOp rVec G_cur σ - G_cur σ) +
         (ρ_next - ρ_cur) * (f2_cur (fun d => σ (0, d)) * U_cur ω (fun d => σ (1, d))) -
         ρ_cur * (f2_cur (fun d => σ (0, d)) * δ_term (fun d => σ (1, d))))|) ≤
      ρ_cur * (E_drift + errE_tot * M_U + varB * M_ΔU) +
      (ρ_next - ρ_cur) * (varB * M_U + (1 + varB) * M_ΔU) := by
  intro rVec G_cur G_next
  let dU : (D → Bool) → ℝ := fun τ => μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω
  have hCondG : ∀ σ : Fin 2 × D → Bool,
      μ.condExp ℱ k (fun ω' => G_next ω' σ - G_cur σ) ω =
      ρ_next * (f2_next (fun d => σ (0, d)) * dU (fun d => σ (1, d)) +
        (f2_next (fun d => σ (0, d)) - f2_cur (fun d => σ (0, d))) * U_cur ω (fun d => σ (1, d))) +
      (ρ_next - ρ_cur) * (f2_cur (fun d => σ (0, d)) * U_cur ω (fun d => σ (1, d))) := by
    intro σ
    set σ₂ : D → Bool := fun d => σ (0, d)
    set σ₃ : D → Bool := fun d => σ (1, d)
    have hCong : μ.condExp ℱ k (fun ω' => G_next ω' σ - G_cur σ) ω =
        μ.condExp ℱ k (fun ω' =>
          (ρ_next * f2_next σ₂) * (U_next ω' σ₃ - U_cur ω' σ₃) +
          (ρ_next * (f2_next σ₂ - f2_cur σ₂) * U_cur ω σ₃ +
           (ρ_next - ρ_cur) * (f2_cur σ₂ * U_cur ω σ₃))) ω := by
      unfold FinProbSpace.condExp
      rw [ite_eq_right_iff.mpr fun h => absurd h hFib, ite_eq_right_iff.mpr fun h => absurd h hFib]
      congr 1; refine Finset.sum_congr rfl fun ω' _ => ?_
      by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
      · rw [if_pos hH, if_pos hH]; congr 1
        dsimp only [G_next, G_cur]
        rw [hUCurMeas σ₃ ω' hH]; ring
      · simp [hH]
    rw [hCong, μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k, μ.condExp_const ℱ k _ ω hFib]; ring
  have hSumPair : ∀ (g2 g3 : (D → Bool) → ℝ),
      (∑ σ : Fin 2 × D → Bool,
        |g2 (fun d => σ (0, d)) * g3 (fun d => σ (1, d))|) =
      (∑ σ₂, |g2 σ₂|) * (∑ σ₃, |g3 σ₃|) := by
    intro g2 g3
    rw [← Equiv.sum_comp (prod2BoolEquiv D)]
    simp only [Fintype.sum_prod_type]
    have hAt : ∀ σ₂ σ₃,
        |g2 (fun d => prod2BoolEquiv D (σ₂, σ₃) (0, d)) *
         g3 (fun d => prod2BoolEquiv D (σ₂, σ₃) (1, d))| = |g2 σ₂| * |g3 σ₃| := fun σ₂ σ₃ => by
      change |g2 σ₂ * g3 σ₃| = |g2 σ₂| * |g3 σ₃|
      rw [abs_mul]
    simp_rw [hAt, ← Finset.mul_sum, ← Finset.sum_mul]
  have hDiffNN : 0 ≤ ρ_next - ρ_cur := sub_nonneg.mpr hρLe
  have hPt : ∀ σ : Fin 2 × D → Bool,
      |μ.condExp ℱ k (fun ω' => G_next ω' σ - G_cur σ) ω -
        ((metzlerOp rVec G_cur σ - G_cur σ) +
         (ρ_next - ρ_cur) * (f2_cur (fun d => σ (0, d)) * U_cur ω (fun d => σ (1, d))) -
         ρ_cur * (f2_cur (fun d => σ (0, d)) * δ_term (fun d => σ (1, d))))| ≤
        ρ_cur * |f2_cur (fun d => σ (0, d)) *
          (dU (fun d => σ (1, d)) - ((metzlerOp r3 (U_cur ω) (fun d => σ (1, d)) - U_cur ω (fun d => σ (1, d))) - δ_term (fun d => σ (1, d))))| +
        ρ_cur * |(f2_next (fun d => σ (0, d)) - metzlerOp r2 f2_cur (fun d => σ (0, d))) * U_cur ω (fun d => σ (1, d))| +
        ρ_cur * |(f2_next (fun d => σ (0, d)) - f2_cur (fun d => σ (0, d))) * dU (fun d => σ (1, d))| +
        (ρ_next - ρ_cur) * |(f2_next (fun d => σ (0, d)) - f2_cur (fun d => σ (0, d))) * U_cur ω (fun d => σ (1, d))| +
        (ρ_next - ρ_cur) * |f2_cur (fun d => σ (0, d)) * dU (fun d => σ (1, d))| +
        (ρ_next - ρ_cur) * |(f2_next (fun d => σ (0, d)) - f2_cur (fun d => σ (0, d))) * dU (fun d => σ (1, d))| := by
    intro σ
    rw [hCondG σ]
    have hTens := metzlerOp_prod2_tensor r2 r3 f2_cur (U_cur ω) σ
    dsimp only at hTens
    have hMetG : metzlerOp rVec G_cur σ - G_cur σ =
        ρ_cur * ((metzlerOp r2 f2_cur (fun d => σ (0, d)) - f2_cur (fun d => σ (0, d))) * U_cur ω (fun d => σ (1, d)) +
          f2_cur (fun d => σ (0, d)) * (metzlerOp r3 (U_cur ω) (fun d => σ (1, d)) - U_cur ω (fun d => σ (1, d)))) := by
      have hGSmul : G_cur = fun τ => ρ_cur * (f2_cur (fun d => τ (0, d)) * U_cur ω (fun d => τ (1, d))) := rfl
      rw [hGSmul, metzlerOp_smul]; dsimp only
      have hT : metzlerOp rVec (fun τ => f2_cur (fun d => τ (0, d)) * U_cur ω (fun d => τ (1, d))) σ -
          f2_cur (fun d => σ (0, d)) * U_cur ω (fun d => σ (1, d)) = _ := hTens
      rw [← mul_sub, hT]
    rw [hMetG]
    have hId : (ρ_next * (f2_next (fun d => σ (0, d)) * dU (fun d => σ (1, d)) +
          (f2_next (fun d => σ (0, d)) - f2_cur (fun d => σ (0, d))) * U_cur ω (fun d => σ (1, d))) +
        (ρ_next - ρ_cur) * (f2_cur (fun d => σ (0, d)) * U_cur ω (fun d => σ (1, d)))) -
        (ρ_cur * ((metzlerOp r2 f2_cur (fun d => σ (0, d)) - f2_cur (fun d => σ (0, d))) * U_cur ω (fun d => σ (1, d)) +
          f2_cur (fun d => σ (0, d)) * (metzlerOp r3 (U_cur ω) (fun d => σ (1, d)) - U_cur ω (fun d => σ (1, d)))) +
         (ρ_next - ρ_cur) * (f2_cur (fun d => σ (0, d)) * U_cur ω (fun d => σ (1, d))) -
         ρ_cur * (f2_cur (fun d => σ (0, d)) * δ_term (fun d => σ (1, d)))) =
        ρ_cur * (f2_cur (fun d => σ (0, d)) *
          (dU (fun d => σ (1, d)) - ((metzlerOp r3 (U_cur ω) (fun d => σ (1, d)) - U_cur ω (fun d => σ (1, d))) - δ_term (fun d => σ (1, d))))) +
        ρ_cur * ((f2_next (fun d => σ (0, d)) - metzlerOp r2 f2_cur (fun d => σ (0, d))) * U_cur ω (fun d => σ (1, d))) +
        ρ_cur * ((f2_next (fun d => σ (0, d)) - f2_cur (fun d => σ (0, d))) * dU (fun d => σ (1, d))) +
        (ρ_next - ρ_cur) * ((f2_next (fun d => σ (0, d)) - f2_cur (fun d => σ (0, d))) * U_cur ω (fun d => σ (1, d))) +
        (ρ_next - ρ_cur) * (f2_cur (fun d => σ (0, d)) * dU (fun d => σ (1, d))) +
        (ρ_next - ρ_cur) * ((f2_next (fun d => σ (0, d)) - f2_cur (fun d => σ (0, d))) * dU (fun d => σ (1, d))) := by ring
    rw [hId]
    have hTri : ∀ a b c d e f : ℝ, |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := fun a b c d e f => by
      linarith [abs_add_le (a + b + c + d + e) f, abs_add_le (a + b + c + d) e,
        abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
    refine le_trans (hTri _ _ _ _ _ _) ?_
    simp only [abs_mul, abs_of_nonneg hρCur0, abs_of_nonneg hDiffNN]
    exact le_rfl
  have hSum6 : (∑ σ : Fin 2 × D → Bool,
      |μ.condExp ℱ k (fun ω' => G_next ω' σ - G_cur σ) ω -
        ((metzlerOp rVec G_cur σ - G_cur σ) +
         (ρ_next - ρ_cur) * (f2_cur (fun d => σ (0, d)) * U_cur ω (fun d => σ (1, d))) -
         ρ_cur * (f2_cur (fun d => σ (0, d)) * δ_term (fun d => σ (1, d))))|) ≤
      ρ_cur * ((∑ σ₂, |f2_cur σ₂|) * (∑ τ, |dU τ - ((metzlerOp r3 (U_cur ω) τ - U_cur ω τ) - δ_term τ)|)) +
      ρ_cur * ((∑ σ₂, |f2_next σ₂ - metzlerOp r2 f2_cur σ₂|) * (∑ τ, |U_cur ω τ|)) +
      ρ_cur * ((∑ σ₂, |f2_next σ₂ - f2_cur σ₂|) * (∑ τ, |dU τ|)) +
      (ρ_next - ρ_cur) * ((∑ σ₂, |f2_next σ₂ - f2_cur σ₂|) * (∑ τ, |U_cur ω τ|)) +
      (ρ_next - ρ_cur) * ((∑ σ₂, |f2_cur σ₂|) * (∑ τ, |dU τ|)) +
      (ρ_next - ρ_cur) * ((∑ σ₂, |f2_next σ₂ - f2_cur σ₂|) * (∑ τ, |dU τ|)) := by
    refine le_trans (Finset.sum_le_sum fun σ _ => hPt σ) ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hSumPair f2_cur (fun τ => dU τ - ((metzlerOp r3 (U_cur ω) τ - U_cur ω τ) - δ_term τ)),
        hSumPair (fun τ => f2_next τ - metzlerOp r2 f2_cur τ) (U_cur ω),
        hSumPair (fun τ => f2_next τ - f2_cur τ) dU,
        hSumPair (fun τ => f2_next τ - f2_cur τ) (U_cur ω),
        hSumPair f2_cur dU]
  have hNN : ∀ g : (D → Bool) → ℝ, 0 ≤ ∑ σ, |g σ| := fun g => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hP2 : ∀ {a b a' b' : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a' → b ≤ b' → a * b ≤ a' * b' :=
    fun ha hb h1 h2 => mul_le_mul h1 h2 hb (le_trans ha h1)
  have t1 := mul_le_mul_of_nonneg_left (hP2 (hNN _) (hNN _) hSum2 hUDrift) hρCur0
  have t2 := mul_le_mul_of_nonneg_left (hP2 (hNN _) (hNN _) hE2 hUCard) hρCur0
  have t3 := mul_le_mul_of_nonneg_left (hP2 (hNN _) (hNN _) hV2 hUΔCard) hρCur0
  have t4 := mul_le_mul_of_nonneg_left (hP2 (hNN _) (hNN _) hV2 hUCard) hDiffNN
  have t5 := mul_le_mul_of_nonneg_left (hP2 (hNN _) (hNN _) hSum2 hUΔCard) hDiffNN
  have t6 := mul_le_mul_of_nonneg_left (hP2 (hNN _) (hNN _) hV2 hUΔCard) hDiffNN
  linarith

/-- Swapped abstract 2-factor tensor product drift (`U` on coordinate 0, `f3` on coordinate 1). -/
lemma condExp_prod2_fluct_fst_sub_metzler {Ω D : Type*} [Fintype Ω] [Fintype D] [DecidableEq D]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (k : ℕ) (ω : Ω) (hFib : μ.fiberProb ℱ k ω ≠ 0)
    (r2 r3 : D → ℝ)
    (f3_cur f3_next : (D → Bool) → ℝ)
    {errE_tot varB : ℝ}
    (hSum3 : (∑ σ : D → Bool, |f3_cur σ|) ≤ 1)
    (hV3 : (∑ σ : D → Bool, |f3_next σ - f3_cur σ|) ≤ varB)
    (hE3 : (∑ σ : D → Bool, |f3_next σ - metzlerOp r3 f3_cur σ|) ≤ errE_tot)
    (ρ_cur ρ_next : ℝ) (hρCur0 : 0 ≤ ρ_cur) (hρLe : ρ_cur ≤ ρ_next)
    (U_cur U_next : Ω → (D → Bool) → ℝ)
    (hUCurMeas : ∀ τ ω', ℱ.hist k ω' = ℱ.hist k ω → U_cur ω' τ = U_cur ω τ)
    (δ_term : (D → Bool) → ℝ)
    {E_drift M_U M_ΔU : ℝ}
    (hUDrift : (∑ τ : D → Bool,
      |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω -
        ((metzlerOp r2 (U_cur ω) τ - U_cur ω τ) - δ_term τ)|) ≤ E_drift)
    (hUCard : (∑ τ : D → Bool, |U_cur ω τ|) ≤ M_U)
    (hUΔCard : (∑ τ : D → Bool, |μ.condExp ℱ k (fun ω' => U_next ω' τ - U_cur ω' τ) ω|) ≤ M_ΔU) :
    let rVec : Fin 2 × D → ℝ := fun ⟨i, d⟩ =>
      match i with | ⟨0, _⟩ => r2 d | ⟨1, _⟩ => r3 d
    let G_cur : (Fin 2 × D → Bool) → ℝ := fun σ =>
      ρ_cur * (U_cur ω (fun d => σ (0, d)) * f3_cur (fun d => σ (1, d)))
    let G_next : Ω → (Fin 2 × D → Bool) → ℝ := fun ω' σ =>
      ρ_next * (U_next ω' (fun d => σ (0, d)) * f3_next (fun d => σ (1, d)))
    (∑ σ : Fin 2 × D → Bool,
      |μ.condExp ℱ k (fun ω' => G_next ω' σ - G_cur σ) ω -
        ((metzlerOp rVec G_cur σ - G_cur σ) +
         (ρ_next - ρ_cur) * (U_cur ω (fun d => σ (0, d)) * f3_cur (fun d => σ (1, d))) -
         ρ_cur * (δ_term (fun d => σ (0, d)) * f3_cur (fun d => σ (1, d))))|) ≤
      ρ_cur * (E_drift + errE_tot * M_U + varB * M_ΔU) +
      (ρ_next - ρ_cur) * (varB * M_U + (1 + varB) * M_ΔU) := by
  intro rVec G_cur G_next
  let sw : Fin 2 × D ≃ Fin 2 × D :=
    { toFun := fun ⟨i, d⟩ => (if i = 0 then 1 else 0, d)
      invFun := fun ⟨i, d⟩ => (if i = 0 then 1 else 0, d)
      left_inv := fun ⟨⟨i, hi⟩, d⟩ => by interval_cases i <;> rfl
      right_inv := fun ⟨⟨i, hi⟩, d⟩ => by interval_cases i <;> rfl }
  let eqv : (Fin 2 × D → Bool) ≃ (Fin 2 × D → Bool) :=
    { toFun := fun σ x => σ (sw x)
      invFun := fun σ x => σ (sw x)
      left_inv := fun σ => funext fun x => congrArg σ (sw.left_inv x)
      right_inv := fun σ => funext fun x => congrArg σ (sw.right_inv x) }
  have hBase := condExp_prod2_fluct_sub_metzler μ ℱ k ω hFib r3 r2 f3_cur f3_next
    hSum3 hV3 hE3 ρ_cur ρ_next hρCur0 hρLe U_cur U_next hUCurMeas δ_term hUDrift hUCard hUΔCard
  dsimp only at hBase
  rw [← Equiv.sum_comp eqv]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_)) hBase
  congr 1
  have hEqCur : ∀ τ, G_cur (eqv τ) =
      ρ_cur * (f3_cur (fun d => τ (0, d)) * U_cur ω (fun d => τ (1, d))) := fun τ => by
    change ρ_cur * (U_cur ω (fun d => τ (1, d)) * f3_cur (fun d => τ (0, d))) = _
    ring
  have hEqNext : ∀ ω', G_next ω' (eqv σ) =
      ρ_next * (f3_next (fun d => σ (0, d)) * U_next ω' (fun d => σ (1, d))) := fun ω' => by
    change ρ_next * (U_next ω' (fun d => σ (1, d)) * f3_next (fun d => σ (0, d))) = _
    ring
  have hCondEq : μ.condExp ℱ k (fun ω' => G_next ω' (eqv σ) - G_cur (eqv σ)) ω =
      μ.condExp ℱ k (fun ω' =>
        ρ_next * (f3_next (fun d => σ (0, d)) * U_next ω' (fun d => σ (1, d))) -
        ρ_cur * (f3_cur (fun d => σ (0, d)) * U_cur ω (fun d => σ (1, d)))) ω := by
    congr 1; funext ω'; rw [hEqNext ω', hEqCur σ]
  have hMetEq : metzlerOp rVec G_cur (eqv σ) - G_cur (eqv σ) =
      metzlerOp (fun ⟨i, d⟩ => match i with | ⟨0, _⟩ => r3 d | ⟨1, _⟩ => r2 d)
        (fun τ => ρ_cur * (f3_cur (fun d => τ (0, d)) * U_cur ω (fun d => τ (1, d)))) σ -
      ρ_cur * (f3_cur (fun d => σ (0, d)) * U_cur ω (fun d => σ (1, d))) := by
    rw [metzlerOp_sub_id_eq, metzlerOp_sub_id_eq, ← Equiv.sum_comp sw]
    refine Finset.sum_congr rfl fun ⟨⟨i, hi⟩, d⟩ _ => ?_
    have hR : rVec (sw (⟨i, hi⟩, d)) = (match (⟨i, hi⟩ : Fin 2) with | ⟨0, _⟩ => r3 d | ⟨1, _⟩ => r2 d) := by
      interval_cases i <;> rfl
    have hS : eqv σ (sw (⟨i, hi⟩, d)) = σ (⟨i, hi⟩, d) := by interval_cases i <;> rfl
    have hUpd : Function.update (eqv σ) (sw (⟨i, hi⟩, d)) false = eqv (Function.update σ (⟨i, hi⟩, d) false) := by
      funext x
      by_cases hx : x = sw (⟨i, hi⟩, d)
      · subst hx; rw [Function.update_self]; change false = Function.update σ (⟨i, hi⟩, d) false (sw (sw (⟨i, hi⟩, d)))
        rw [show sw (sw (⟨i, hi⟩, d)) = (⟨i, hi⟩, d) from by interval_cases i <;> rfl, Function.update_self]
      · have hx' : sw x ≠ (⟨i, hi⟩, d) := fun h => hx (by rw [← h]; exact (sw.right_inv x).symm)
        rw [Function.update_of_ne hx]; change σ (sw x) = Function.update σ (⟨i, hi⟩, d) false (sw x)
        rw [Function.update_of_ne hx']
    rw [hR, hS, hUpd, hEqCur, hEqCur]
  have hCrEq : (ρ_next - ρ_cur) * (U_cur ω (fun d => eqv σ (0, d)) * f3_cur (fun d => eqv σ (1, d))) =
      (ρ_next - ρ_cur) * (f3_cur (fun d => σ (0, d)) * U_cur ω (fun d => σ (1, d))) := by
    change (ρ_next - ρ_cur) * (U_cur ω (fun d => σ (1, d)) * f3_cur (fun d => σ (0, d))) = _
    ring
  have hDelEq : ρ_cur * (δ_term (fun d => eqv σ (0, d)) * f3_cur (fun d => eqv σ (1, d))) =
      ρ_cur * (f3_cur (fun d => σ (0, d)) * δ_term (fun d => σ (1, d))) := by
    change ρ_cur * (δ_term (fun d => σ (1, d)) * f3_cur (fun d => σ (0, d))) = _
    ring
  rw [hCondEq, hMetEq, hCrEq, hDelEq]

/-! ### 2. Normalized Raw `egloROpenWt` and `egloSOpenWt` Drift Wrappers -/

/-- Exact `qDen₃`-normalized one-step drift of `egloROpenWt` (`R_k` and `R̂_k`), summed in `L¹`
    over all `σ : Fin 3 × PaperBand1DirIdx R0 → Bool`. -/
theorem egloROpenWt_norm_drift_core
    {n N k R0 M_dir RB2 : ℕ} {m : ℕ} (hn3 : 3 ≤ n) (hR0RB2 : R0 ≤ RB2) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1) (hm : 0 < m)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hLiveAll : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      (v ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁ ∨
       v ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂ ∨
       v ∈ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃) →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      v ∈ spec.livePts k ∧
      band2DelProb spec k st v ≤ spec.hLowMax k ∧
      (spec.hLowMax k - band2DelProb spec k st v) + spec.pSub k v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {Q_min p_col_max M_4cyc M_cone R1_max H_sl_max P_thin_max : ℝ}
    (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max) (hM4NN : 0 ≤ M_4cyc) (hMconeNN : 0 ≤ M_cone)
    (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max)
    (hQGe : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      Q_min ≤ (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c').card : ℝ))
    (hColHit : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet →
      v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet → u ≠ v →
      RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c')
        (st.openSet ∩ primLinePts u v) ≤ p_col_max)
    (hM4 : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet →
      v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet → u ≠ v →
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      ((allFourCycleMidpoints R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc)
    (hCone : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet →
      v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet → u ≠ v →
      RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      ∀ d : PaperBand1DirIdx R0,
        let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
        let l := band1LineOfPtDir d u
        (((st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept) ∩
          geometricBlocked st.placed v).card : ℝ) ≤ 1 + M_cone)
    (hR1Le : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1_max)
    (hR1BlockLe : ∀ c ∈ ({c₁, c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c.band1Band d) ≤ R1_max)
    (hSlLe : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st u + band3DelProb spec k st u ≤ H_sl_max ∧
      pThinOfState spec k st u ≤ P_thin_max)
    (hΔLe1 :
      let hn : 0 < n := by omega
      let d := fun c => (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
          concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ)
      d c₁ + d c₂ + d B₃.cell ≤ 1) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₁ * qSl t c₂ * qSl t B₃.cell
    let rVec := prod3Rates M_dir n k c₁ c₂ B₃.cell
    let Rwt : FullProcessState n (PaperBand1LineIdx n R0) → (Fin 3 × PaperBand1DirIdx R0 → Bool) → ℝ :=
      fun s σ => egloROpenWt hn R0 M_dir RB2 hm wt s c₁ c₂ B₃ σ
    let deltaB3 : (Fin n × Fin n) → ℝ := fun u =>
      band3DelProb spec k st u -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k u * (Real.log (n : ℝ) / (n : ℝ))
    let δSumR : (Fin 3 × PaperBand1DirIdx R0 → Bool) → ℝ := fun σ =>
      let σ₁ : Band1StateSig R0 := fun d => σ (0, d)
      let σ₂ : Band1StateSig R0 := fun d => σ (1, d)
      let σ₃ : Band1StateSig R0 := fun d => σ (2, d)
      (∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
          wt v * deltaB3 v *
            (band3CollinearPairs RB2 v
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)) +
       (∑ w ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂,
          deltaB3 w * egloCoord2OpenWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₁ σ₃ w) +
       (∑ p ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁,
          deltaB3 p * egloCoord1OpenWt hn R0 M_dir RB2 hm wt st c₂ B₃ σ₂ σ₃ p)
    let openTripCard : ℝ :=
      ∑ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
        (band3CollinearPairs RB2 v
          (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁)
          (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
    let Δexact : PaperRefinedCell R0 → ℝ := fun c =>
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ)
    let Δsum : ℝ := Δexact c₁ + Δexact c₂ + Δexact B₃.cell
    let D_card : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let D3 : ℕ := 3 * Fintype.card (PaperBand1DirIdx R0) + 3
    let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
    let card3 : ℝ := (Fintype.card (Fin 3 × PaperBand1DirIdx R0 → Bool) : ℝ)
    (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' => Rwt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - Rwt st σ) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * Rwt st σ) -
       ((metzlerOp rVec (fun τ => Rwt st τ / qDen k) σ - Rwt st σ / qDen k) -
        (1 / qDen (k + 1)) * δSumR σ)|) ≤
      (openTripCard / qDen (k + 1)) *
        (card3 * (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap) +
         (3 / 2 : ℝ) * certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δsum ^ 2 +
         6 * Δsum * (D_card * R1_max)) := by
  intro hn spec μ ℱ st qSl qDen rVec Rwt deltaB3 δSumR openTripCard Δexact Δsum D_card D3 pairCap card3
  have hQDenPos : ∀ t, 0 < qDen t := fun _ => mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _)
  have hQErr := concreteQSlHatGen_prod3_inv_step_sub_err hn3 R0 M_dir RB2 hC0 huMax heta1 k c₁ c₂ B₃.cell hΔLe1
  dsimp only at hQErr
  have hSumRwt : (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool, |Rwt st σ|) ≤ openTripCard := by
    have hAbs : ∀ σ, |Rwt st σ| ≤ egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ σ := fun σ => by
      dsimp only [Rwt]; rw [egloROpenWt_eq_sum_triples, egloROpenWt_eq_sum_triples]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun t _ => ?_)
      rw [abs_mul]
      have hInd0 : 0 ≤ (if ∀ i : Fin 3, (![t.1, t.2.1, t.2.2] i) ∈ st.openSet ∧
          ∀ d, siteStateSig st (![t.1, t.2.1, t.2.2] i) d = σ (i, d) then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      rw [abs_of_nonneg hInd0]
      exact mul_le_mul_of_nonneg_right (hwt t.2.2) hInd0
    calc ∑ σ, |Rwt st σ| ≤ ∑ σ, egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ σ :=
          Finset.sum_le_sum fun σ _ => hAbs σ
      _ = openTripCard := by
          rw [← Equiv.sum_comp (prod3SigEquiv R0)]
          simp only [Fintype.sum_prod_type]
          have hStep : ∀ σ₁ σ₂ σ₃,
              egloROpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, σ₂, σ₃)) =
              ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
                (band3CollinearPairs RB2 v
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) := fun σ₁ σ₂ σ₃ => by
            rw [egloROpenWt_eq_egloROpen]; unfold egloROpen; rfl
          simp_rw [hStep]
          have hDisj : ∀ A : Finset (Fin n × Fin n),
              ((Finset.univ : Finset (Band1StateSig R0)) : Set (Band1StateSig R0)).PairwiseDisjoint
                (fun σ => stateLabeledOpenSet st A σ) := fun A a _ b _ hab => by
            rw [Function.onFun, Finset.disjoint_left]; intro x hxa hxb
            exact hab ((Finset.mem_filter.mp hxa).2.symm.trans (Finset.mem_filter.mp hxb).2)
          have hBi : ∀ A : Finset (Fin n × Fin n),
              (Finset.univ : Finset (Band1StateSig R0)).biUnion (fun σ => stateLabeledOpenSet st A σ) =
                st.openSet ∩ A := fun A => by
            ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, stateLabeledOpenSet, Finset.mem_filter]
            exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨siteStateSig st x, h, rfl⟩⟩
          have hIn3 : ∀ v, (∑ σ₁ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0,
              (band3CollinearPairs RB2 v (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
                (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)) =
              (band3CollinearPairs RB2 v (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁)
                (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ) := fun v => by
            have hU := band3CollinearPairs_biUnion RB2 v
              Finset.univ (fun σ₁ => stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁) (hDisj _)
              Finset.univ (fun σ₂ => stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) (hDisj _)
            rw [hBi, hBi] at hU; exact hU.symm
          have hSwap1 : (∑ σ₁ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
              ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
                (band3CollinearPairs RB2 v
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)) =
              ∑ σ₃ : Band1StateSig R0, ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
                ∑ σ₁ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0,
                  (band3CollinearPairs RB2 v
                    (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
                    (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) := by
            trans (∑ σ₁ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0,
              ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
                (band3CollinearPairs RB2 v
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ))
            · exact Finset.sum_congr rfl fun σ₁ _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ₃ _ => ?_
            trans (∑ σ₁ : Band1StateSig R0, ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
              ∑ σ₂ : Band1StateSig R0,
                (band3CollinearPairs RB2 v
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ))
            · exact Finset.sum_congr rfl fun σ₁ _ => Finset.sum_comm
            exact Finset.sum_comm
          rw [hSwap1]
          simp_rw [hIn3]
          rw [← Finset.sum_biUnion (hDisj _), hBi]
  have hQStepAbs : |1 / qDen (k + 1) - 1 / qDen k| ≤ (1 / qDen (k + 1)) * Δsum := by
    have hRatio : qDen (k + 1) / qDen k = Real.exp (-Δsum) := by
      dsimp only [qDen, qSl, Δsum, Δexact]; unfold concreteQSlHatGen
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    have hInv : 1 / qDen (k + 1) - 1 / qDen k = (1 / qDen (k + 1)) * (1 - Real.exp (-Δsum)) := by
      rw [← hRatio]; field_simp [(hQDenPos k).ne', (hQDenPos (k + 1)).ne']
    have hLeftNN : ∀ c, 0 ≤ concreteHLowMax C0 uMax eta1 n k +
        concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c * (Real.log (n : ℝ) / (n : ℝ)) := fun c => by
      unfold concreteHLowMax
      have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hBar0 := concreteAlphaDiscDerivBarGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c
      positivity
    have hΔNN : 0 ≤ Δsum := by
      have h1 := (concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) k c₁).1
      have h2 := (concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) k c₂).1
      have h3 := (concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) k B₃.cell).1
      dsimp only [Δsum, Δexact]; linarith [hLeftNN c₁, hLeftNN c₂, hLeftNN B₃.cell]
    rw [hInv, abs_mul, abs_of_pos (one_div_pos.mpr (hQDenPos (k + 1)))]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (hQDenPos (k + 1)).le)
    rw [abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (by linarith : -Δsum ≤ 0)])]
    linarith [Real.add_one_le_exp (-Δsum)]
  have hr0 : ∀ id : Fin 3 × PaperBand1DirIdx R0, 0 ≤ rVec id := fun ⟨⟨i, hi⟩, d⟩ => by
    interval_cases i <;> exact band1BlockTargetRate_nonneg_nd _ _ _ _ _
  have hrSum : (∑ id : Fin 3 × PaperBand1DirIdx R0, rVec id) ≤ 3 * (D_card * R1_max) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    have hC : ∀ c ∈ ({c₁, c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
        (∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c.band1Band d)) ≤ D_card * R1_max := fun c hc => by
      calc _ ≤ ∑ _d : PaperBand1DirIdx R0, R1_max := Finset.sum_le_sum fun d _ => hR1BlockLe c hc d
        _ = D_card * R1_max := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h0 := hC c₁ (by simp)
    have h1 := hC c₂ (by simp)
    have h2 := hC B₃.cell (by simp)
    change (∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c₁.band1Band d)) +
        (∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c₂.band1Band d)) +
        (∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (B₃.cell.band1Band d)) ≤ _
    linarith
  have hMetSum : (∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool, |metzlerOp rVec (Rwt st) σ - Rwt st σ|) ≤
      6 * (D_card * R1_max) * openTripCard := by
    have hM := metzlerOp_sum_abs_sub_le rVec hr0 (Rwt st)
    have hrNN : 0 ≤ ∑ id : Fin 3 × PaperBand1DirIdx R0, rVec id := Finset.sum_nonneg fun id _ => hr0 id
    calc _ ≤ 2 * (∑ id : Fin 3 × PaperBand1DirIdx R0, rVec id) * ∑ σ, |Rwt st σ| := hM
      _ ≤ 2 * (3 * (D_card * R1_max)) * openTripCard :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrSum (by norm_num)) hSumRwt
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = 6 * (D_card * R1_max) * openTripCard := by ring
  let Δcell : PaperRefinedCell R0 → ℝ := fun c =>
    concreteHLowMax C0 uMax eta1 n k +
    concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c * (Real.log (n : ℝ) / (n : ℝ))
  have hPt : ∀ σ : Fin 3 × PaperBand1DirIdx R0 → Bool,
      |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' => Rwt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - Rwt st σ) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * Rwt st σ) -
       ((metzlerOp rVec (fun τ => Rwt st τ / qDen k) σ - Rwt st σ / qDen k) -
        (1 / qDen (k + 1)) * δSumR σ)| ≤
        (1 / qDen (k + 1)) * (openTripCard * (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap)) +
        |(1 / qDen (k + 1) - 1 / qDen k) - (1 / qDen (k + 1)) * (Δcell c₁ + Δcell c₂ + Δcell B₃.cell)| * |Rwt st σ| +
        |1 / qDen (k + 1) - 1 / qDen k| * |metzlerOp rVec (Rwt st) σ - Rwt st σ| := by
    intro σ
    have hRDrift := fullThreeBandKernel_oneStep_egloROpenWt_drift hR0RB2 hk hn hm wt hwt c₁ c₂ B₃ ω hProb
      hNotAb hNonempty hLiveAll hSlackAll hQPos hColNN hM4NN hMconeNN hR1NN hHslNN hPthinNN
      hQGe hColHit hM4 hCone hR1Le hSlLe σ
    dsimp only at hRDrift
    have hMetScale : metzlerOp rVec (fun τ => Rwt st τ / qDen k) σ - Rwt st σ / qDen k =
        (1 / qDen k) * (metzlerOp rVec (Rwt st) σ - Rwt st σ) := by
      have hFn : (fun τ => Rwt st τ / qDen k) = fun τ => (1 / qDen k) * Rwt st τ := funext fun _ => by ring
      rw [hFn, metzlerOp_smul]; ring
    have hAlg : ((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' => Rwt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - Rwt st σ) ω +
          (1 / qDen (k + 1) - 1 / qDen k) * Rwt st σ) -
        ((metzlerOp rVec (fun τ => Rwt st τ / qDen k) σ - Rwt st σ / qDen k) -
         (1 / qDen (k + 1)) * δSumR σ) =
        (1 / qDen (k + 1)) * (μ.condExp ℱ k (fun ω' => Rwt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - Rwt st σ) ω -
          ((metzlerOp rVec (Rwt st) σ - Rwt st σ) -
           (Δcell c₁ + Δcell c₂ + Δcell B₃.cell) * Rwt st σ - δSumR σ)) +
        ((1 / qDen (k + 1) - 1 / qDen k) - (1 / qDen (k + 1)) * (Δcell c₁ + Δcell c₂ + Δcell B₃.cell)) * Rwt st σ +
        (1 / qDen (k + 1) - 1 / qDen k) * (metzlerOp rVec (Rwt st) σ - Rwt st σ) := by
      rw [hMetScale]; ring
    rw [hAlg]
    have hTri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c => by
      linarith [abs_add_le (a + b) c, abs_add_le a b]
    have h1 : |(1 / qDen (k + 1)) * (μ.condExp ℱ k (fun ω' => Rwt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - Rwt st σ) ω -
          ((metzlerOp rVec (Rwt st) σ - Rwt st σ) -
           (Δcell c₁ + Δcell c₂ + Δcell B₃.cell) * Rwt st σ - δSumR σ))| ≤
        (1 / qDen (k + 1)) * (openTripCard * (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap)) := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr (hQDenPos (k + 1)))]
      exact mul_le_mul_of_nonneg_left hRDrift (one_div_nonneg.mpr (hQDenPos (k + 1)).le)
    refine le_trans (hTri _ _ _) ?_
    exact add_le_add (add_le_add h1 (le_of_eq (abs_mul _ _))) (le_of_eq (abs_mul _ _))
  calc ∑ σ : Fin 3 × PaperBand1DirIdx R0 → Bool, _
      ≤ ∑ σ, _ := Finset.sum_le_sum fun σ _ => hPt σ
    _ = card3 * ((1 / qDen (k + 1)) * (openTripCard * (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap))) +
        |(1 / qDen (k + 1) - 1 / qDen k) - (1 / qDen (k + 1)) * (Δcell c₁ + Δcell c₂ + Δcell B₃.cell)| * (∑ σ, |Rwt st σ|) +
        |1 / qDen (k + 1) - 1 / qDen k| * (∑ σ, |metzlerOp rVec (Rwt st) σ - Rwt st σ|) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ card3 * ((1 / qDen (k + 1)) * (openTripCard * (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap))) +
        ((1 / qDen (k + 1)) * ((3 / 2 : ℝ) * certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δsum ^ 2)) * openTripCard +
        ((1 / qDen (k + 1)) * Δsum) * (6 * (D_card * R1_max) * openTripCard) := by
        have hOpenNN : 0 ≤ openTripCard := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have hQErrNN : 0 ≤ (1 / qDen (k + 1)) * ((3 / 2 : ℝ) * certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δsum ^ 2) :=
          le_trans (abs_nonneg _) hQErr
        have hΔStepNN : 0 ≤ (1 / qDen (k + 1)) * Δsum := le_trans (abs_nonneg _) hQStepAbs
        have h2 := mul_le_mul hQErr hSumRwt (Finset.sum_nonneg fun _ _ => abs_nonneg _) hQErrNN
        have h3 := mul_le_mul hQStepAbs hMetSum (Finset.sum_nonneg fun _ _ => abs_nonneg _) hΔStepNN
        linarith
    _ = (openTripCard / qDen (k + 1)) *
        (card3 * (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap) +
         (3 / 2 : ℝ) * certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δsum ^ 2 +
         6 * Δsum * (D_card * R1_max)) := by ring

/-- Exact `qDen₂`-normalized one-step drift of `egloSOpenWt` (`S_k` and `Ŝ_k`), summed in `L¹`
    over all `σ : Fin 2 × PaperBand1DirIdx R0 → Bool`. -/
theorem egloSOpenWt_norm_drift_core
    {n N k R0 M_dir RB2 : ℕ} {m : ℕ} (hn3 : 3 ≤ n) (hR0RB2 : R0 ≤ RB2) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1) (hm : 0 < m)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hLiveAll : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      (v ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂ ∨
       v ∈ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃) →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      v ∈ spec.livePts k ∧
      band2DelProb spec k st v ≤ spec.hLowMax k ∧
      (spec.hLowMax k - band2DelProb spec k st v) + spec.pSub k v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {Q_min p_col_max M_4cyc M_cone R1_max H_sl_max P_thin_max : ℝ}
    (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max) (hM4NN : 0 ≤ M_4cyc) (hMconeNN : 0 ≤ M_cone)
    (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max)
    (hQGe : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      Q_min ≤ (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c').card : ℝ))
    (hColHit : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet →
      v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet → u ≠ v →
      RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c')
        (st.openSet ∩ primLinePts u v) ≤ p_col_max)
    (hM4 : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet →
      v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet → u ≠ v →
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      ((allFourCycleMidpoints R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc)
    (hCone : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet →
      v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet → u ≠ v →
      RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      ∀ d : PaperBand1DirIdx R0,
        let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
        let l := band1LineOfPtDir d u
        (((st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept) ∩
          geometricBlocked st.placed v).card : ℝ) ≤ 1 + M_cone)
    (hR1Le : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1_max)
    (hR1BlockLe : ∀ c ∈ ({c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
      ∀ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c.band1Band d) ≤ R1_max)
    (hSlLe : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st u + band3DelProb spec k st u ≤ H_sl_max ∧
      pThinOfState spec k st u ≤ P_thin_max)
    (hΔLe1 :
      let hn : 0 < n := by omega
      let d := fun c => (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
          concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ)
      d c₂ + d B₃.cell ≤ 1) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₂ * qSl t B₃.cell
    let rVec := prod2Rates M_dir n k c₂ B₃.cell
    let Swt : FullProcessState n (PaperBand1LineIdx n R0) → (Fin 2 × PaperBand1DirIdx R0 → Bool) → ℝ :=
      fun s σ => egloSOpenWt hn R0 M_dir RB2 hm wt s c₁ c₂ B₃ σ
    let pickC1 : ℝ :=
      if c₁ ∈ spec.A_cur k then spec.pCell k c₁ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) else 0
    let createTerm : (Fin 2 × PaperBand1DirIdx R0 → Bool) → ℝ := fun σ =>
      pickC1 * ∑ σ₁ : Band1StateSig R0,
        egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ (prod3SigEquiv R0 (σ₁, fun d => σ (0, d), fun d => σ (1, d)))
    let deltaB3 : (Fin n × Fin n) → ℝ := fun u =>
      band3DelProb spec k st u -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k u * (Real.log (n : ℝ) / (n : ℝ))
    let δSumS : (Fin 2 × PaperBand1DirIdx R0 → Bool) → ℝ := fun σ =>
      let σ₂ : Band1StateSig R0 := fun d => σ (0, d)
      let σ₃ : Band1StateSig R0 := fun d => σ (1, d)
      (∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
          wt v * deltaB3 v *
            (band3CollinearPairs RB2 v
              (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)) +
       (∑ w ∈ stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂,
          deltaB3 w * egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w)
    let placedTripCard : ℝ :=
      ∑ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
        (band3CollinearPairs RB2 v
          (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
          (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
    let allPlacedTripCard : ℝ :=
      ∑ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
        (band3CollinearPairs RB2 v st.placed (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
    let openTripCard : ℝ :=
      ∑ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
        (band3CollinearPairs RB2 v
          (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁)
          (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
    let Δexact : PaperRefinedCell R0 → ℝ := fun c =>
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ)
    let Δsum : ℝ := Δexact c₂ + Δexact B₃.cell
    let D_card : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let D2 : ℕ := 2 * Fintype.card (PaperBand1DirIdx R0) + 2
    let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
    let card2 : ℝ := (Fintype.card (Fin 2 × PaperBand1DirIdx R0 → Bool) : ℝ)
    (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' => Swt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - Swt st σ) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * Swt st σ) -
       ((metzlerOp rVec (fun τ => Swt st τ / qDen k) σ - Swt st σ / qDen k) +
        (1 / qDen (k + 1)) * createTerm σ -
        (1 / qDen (k + 1)) * δSumS σ)|) ≤
      (placedTripCard / qDen (k + 1)) *
        (card2 * (2 * (H_sl_max * P_thin_max) + (2 * ((D2 : ℝ) ^ 3)) * pairCap) +
         certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δsum ^ 2 +
         4 * Δsum * (D_card * R1_max)) +
      (card2 / qDen (k + 1)) *
        ((pickC1 * openTripCard) * (2 * D_card * R1_max + 2 * P_thin_max) +
         p_col_max * allPlacedTripCard) := by
  intro hn spec μ ℱ st qSl qDen rVec Swt pickC1 createTerm deltaB3 δSumS placedTripCard allPlacedTripCard openTripCard
    Δexact Δsum D_card D2 pairCap card2
  have hQDenPos : ∀ t, 0 < qDen t := fun _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hQErr := concreteQSlHatGen_prod2_inv_step_sub_err hn3 R0 M_dir RB2 hC0 huMax heta1 k c₂ B₃.cell hΔLe1
  dsimp only at hQErr
  have hSumSwt : (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, |Swt st σ|) ≤ placedTripCard := by
    have hAbs : ∀ σ, |Swt st σ| ≤ egloSOpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ σ := fun σ => by
      dsimp only [Swt]; rw [egloSOpenWt_eq_sum_triples, egloSOpenWt_eq_sum_triples]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun t _ => ?_)
      rw [abs_mul]
      have hInd0 : 0 ≤ (if t.1 ∈ st.placed ∧ ∀ i : Fin 2, (![t.2.1, t.2.2] i) ∈ st.openSet ∧
          ∀ d, siteStateSig st (![t.2.1, t.2.2] i) d = σ (i, d) then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      rw [abs_of_nonneg hInd0]
      exact mul_le_mul_of_nonneg_right (hwt t.2.2) hInd0
    calc ∑ σ, |Swt st σ| ≤ ∑ σ, egloSOpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ σ :=
          Finset.sum_le_sum fun σ _ => hAbs σ
      _ = placedTripCard := by
          rw [← Equiv.sum_comp (prod2SigEquiv R0)]
          simp only [Fintype.sum_prod_type]
          have hStep : ∀ σ₂ σ₃,
              egloSOpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ (prod2SigEquiv R0 (σ₂, σ₃)) =
              ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
                (band3CollinearPairs RB2 v
                  (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) := fun σ₂ σ₃ => by
            rw [egloSOpenWt_eq_egloSOpen]; unfold egloSOpen; rfl
          simp_rw [hStep]
          have hDisj : ∀ A : Finset (Fin n × Fin n),
              ((Finset.univ : Finset (Band1StateSig R0)) : Set (Band1StateSig R0)).PairwiseDisjoint
                (fun σ => stateLabeledOpenSet st A σ) := fun A a _ b _ hab => by
            rw [Function.onFun, Finset.disjoint_left]; intro x hxa hxb
            exact hab ((Finset.mem_filter.mp hxa).2.symm.trans (Finset.mem_filter.mp hxb).2)
          have hBi : ∀ A : Finset (Fin n × Fin n),
              (Finset.univ : Finset (Band1StateSig R0)).biUnion (fun σ => stateLabeledOpenSet st A σ) =
                st.openSet ∩ A := fun A => by
            ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, stateLabeledOpenSet, Finset.mem_filter]
            exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨siteStateSig st x, h, rfl⟩⟩
          rw [Finset.sum_comm]
          have hIn2 : ∀ σ₃, (∑ σ₂ : Band1StateSig R0,
              ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
                (band3CollinearPairs RB2 v
                  (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)) =
              ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
                (band3CollinearPairs RB2 v
                  (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                  (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ) := fun σ₃ => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            have hSing : (({0} : Finset (Fin 1)).biUnion (fun _ => st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)) =
                st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁ := by simp
            have hU := band3CollinearPairs_biUnion RB2 v
              ({0} : Finset (Fin 1)) (fun _ => st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁) (by simp)
              Finset.univ (fun σ₂ => stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) (hDisj _)
            rw [hSing, hBi] at hU; simpa only [Finset.sum_singleton] using hU.symm
          simp_rw [hIn2]
          rw [← Finset.sum_biUnion (hDisj _), hBi]
  have hQStepAbs : |1 / qDen (k + 1) - 1 / qDen k| ≤ (1 / qDen (k + 1)) * Δsum := by
    have hRatio : qDen (k + 1) / qDen k = Real.exp (-Δsum) := by
      dsimp only [qDen, qSl, Δsum, Δexact]; unfold concreteQSlHatGen
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    have hInv : 1 / qDen (k + 1) - 1 / qDen k = (1 / qDen (k + 1)) * (1 - Real.exp (-Δsum)) := by
      rw [← hRatio]; field_simp [(hQDenPos k).ne', (hQDenPos (k + 1)).ne']
    have hLeftNN : ∀ c, 0 ≤ concreteHLowMax C0 uMax eta1 n k +
        concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c * (Real.log (n : ℝ) / (n : ℝ)) := fun c => by
      unfold concreteHLowMax
      have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hBar0 := concreteAlphaDiscDerivBarGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c
      positivity
    have hΔNN : 0 ≤ Δsum := by
      have h2 := (concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) k c₂).1
      have h3 := (concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) k B₃.cell).1
      dsimp only [Δsum, Δexact]; linarith [hLeftNN c₂, hLeftNN B₃.cell]
    rw [hInv, abs_mul, abs_of_pos (one_div_pos.mpr (hQDenPos (k + 1)))]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (hQDenPos (k + 1)).le)
    rw [abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (by linarith : -Δsum ≤ 0)])]
    linarith [Real.add_one_le_exp (-Δsum)]
  have hr0 : ∀ id : Fin 2 × PaperBand1DirIdx R0, 0 ≤ rVec id := fun ⟨⟨i, hi⟩, d⟩ => by
    interval_cases i <;> exact band1BlockTargetRate_nonneg_nd _ _ _ _ _
  have hrSum : (∑ id : Fin 2 × PaperBand1DirIdx R0, rVec id) ≤ 2 * (D_card * R1_max) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have hC : ∀ c ∈ ({c₂, B₃.cell} : Finset (PaperRefinedCell R0)),
        (∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c.band1Band d)) ≤ D_card * R1_max := fun c hc => by
      calc _ ≤ ∑ _d : PaperBand1DirIdx R0, R1_max := Finset.sum_le_sum fun d _ => hR1BlockLe c hc d
        _ = D_card * R1_max := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h0 := hC c₂ (by simp)
    have h1 := hC B₃.cell (by simp)
    change (∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c₂.band1Band d)) +
        (∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (B₃.cell.band1Band d)) ≤ _
    linarith
  have hMetSum : (∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, |metzlerOp rVec (Swt st) σ - Swt st σ|) ≤
      4 * (D_card * R1_max) * placedTripCard := by
    have hM := metzlerOp_sum_abs_sub_le rVec hr0 (Swt st)
    have hrNN : 0 ≤ ∑ id : Fin 2 × PaperBand1DirIdx R0, rVec id := Finset.sum_nonneg fun id _ => hr0 id
    calc _ ≤ 2 * (∑ id : Fin 2 × PaperBand1DirIdx R0, rVec id) * ∑ σ, |Swt st σ| := hM
      _ ≤ 2 * (2 * (D_card * R1_max)) * placedTripCard :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrSum (by norm_num)) hSumSwt
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = 4 * (D_card * R1_max) * placedTripCard := by ring
  let Δcell : PaperRefinedCell R0 → ℝ := fun c =>
    concreteHLowMax C0 uMax eta1 n k +
    concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c * (Real.log (n : ℝ) / (n : ℝ))
  have hPt : ∀ σ : Fin 2 × PaperBand1DirIdx R0 → Bool,
      |((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' => Swt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - Swt st σ) ω +
        (1 / qDen (k + 1) - 1 / qDen k) * Swt st σ) -
       ((metzlerOp rVec (fun τ => Swt st τ / qDen k) σ - Swt st σ / qDen k) +
        (1 / qDen (k + 1)) * createTerm σ -
        (1 / qDen (k + 1)) * δSumS σ)| ≤
        (1 / qDen (k + 1)) * (placedTripCard * (2 * (H_sl_max * P_thin_max) + (2 * ((D2 : ℝ) ^ 3)) * pairCap) +
          (pickC1 * openTripCard) * (2 * D_card * R1_max + 2 * P_thin_max) +
          p_col_max * allPlacedTripCard) +
        |(1 / qDen (k + 1) - 1 / qDen k) - (1 / qDen (k + 1)) * (Δcell c₂ + Δcell B₃.cell)| * |Swt st σ| +
        |1 / qDen (k + 1) - 1 / qDen k| * |metzlerOp rVec (Swt st) σ - Swt st σ| := by
    intro σ
    have hSDrift := fullThreeBandKernel_oneStep_egloSOpenWt_drift hR0RB2 hk hn hm wt hwt c₁ c₂ B₃ ω hProb
      hNotAb hNonempty hLiveAll hSlackAll hQPos hColNN hM4NN hMconeNN hR1NN hHslNN hPthinNN
      hQGe hColHit hM4 hCone hR1Le hSlLe σ
    dsimp only at hSDrift
    have hMetScale : metzlerOp rVec (fun τ => Swt st τ / qDen k) σ - Swt st σ / qDen k =
        (1 / qDen k) * (metzlerOp rVec (Swt st) σ - Swt st σ) := by
      have hFn : (fun τ => Swt st τ / qDen k) = fun τ => (1 / qDen k) * Swt st τ := funext fun _ => by ring
      rw [hFn, metzlerOp_smul]; ring
    have hAlg : ((1 / qDen (k + 1)) * μ.condExp ℱ k (fun ω' => Swt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - Swt st σ) ω +
          (1 / qDen (k + 1) - 1 / qDen k) * Swt st σ) -
        ((metzlerOp rVec (fun τ => Swt st τ / qDen k) σ - Swt st σ / qDen k) +
         (1 / qDen (k + 1)) * createTerm σ - (1 / qDen (k + 1)) * δSumS σ) =
        (1 / qDen (k + 1)) * (μ.condExp ℱ k (fun ω' => Swt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - Swt st σ) ω -
          ((metzlerOp rVec (Swt st) σ - Swt st σ) + createTerm σ -
           (Δcell c₂ + Δcell B₃.cell) * Swt st σ - δSumS σ)) +
        ((1 / qDen (k + 1) - 1 / qDen k) - (1 / qDen (k + 1)) * (Δcell c₂ + Δcell B₃.cell)) * Swt st σ +
        (1 / qDen (k + 1) - 1 / qDen k) * (metzlerOp rVec (Swt st) σ - Swt st σ) := by
      rw [hMetScale]; ring
    rw [hAlg]
    have hTri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c => by
      linarith [abs_add_le (a + b) c, abs_add_le a b]
    have h1 : |(1 / qDen (k + 1)) * (μ.condExp ℱ k (fun ω' => Swt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) σ - Swt st σ) ω -
          ((metzlerOp rVec (Swt st) σ - Swt st σ) + createTerm σ -
           (Δcell c₂ + Δcell B₃.cell) * Swt st σ - δSumS σ))| ≤
        (1 / qDen (k + 1)) * (placedTripCard * (2 * (H_sl_max * P_thin_max) + (2 * ((D2 : ℝ) ^ 3)) * pairCap) +
          (pickC1 * openTripCard) * (2 * D_card * R1_max + 2 * P_thin_max) +
          p_col_max * allPlacedTripCard) := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr (hQDenPos (k + 1)))]
      exact mul_le_mul_of_nonneg_left hSDrift (one_div_nonneg.mpr (hQDenPos (k + 1)).le)
    refine le_trans (hTri _ _ _) ?_
    exact add_le_add (add_le_add h1 (le_of_eq (abs_mul _ _))) (le_of_eq (abs_mul _ _))
  calc ∑ σ : Fin 2 × PaperBand1DirIdx R0 → Bool, _
      ≤ ∑ σ, _ := Finset.sum_le_sum fun σ _ => hPt σ
    _ = card2 * ((1 / qDen (k + 1)) * (placedTripCard * (2 * (H_sl_max * P_thin_max) + (2 * ((D2 : ℝ) ^ 3)) * pairCap) +
          (pickC1 * openTripCard) * (2 * D_card * R1_max + 2 * P_thin_max) +
          p_col_max * allPlacedTripCard)) +
        |(1 / qDen (k + 1) - 1 / qDen k) - (1 / qDen (k + 1)) * (Δcell c₂ + Δcell B₃.cell)| * (∑ σ, |Swt st σ|) +
        |1 / qDen (k + 1) - 1 / qDen k| * (∑ σ, |metzlerOp rVec (Swt st) σ - Swt st σ|) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ card2 * ((1 / qDen (k + 1)) * (placedTripCard * (2 * (H_sl_max * P_thin_max) + (2 * ((D2 : ℝ) ^ 3)) * pairCap) +
          (pickC1 * openTripCard) * (2 * D_card * R1_max + 2 * P_thin_max) +
          p_col_max * allPlacedTripCard)) +
        ((1 / qDen (k + 1)) * (certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δsum ^ 2)) * placedTripCard +
        ((1 / qDen (k + 1)) * Δsum) * (4 * (D_card * R1_max) * placedTripCard) := by
        have hPlNN : 0 ≤ placedTripCard := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have hQErrNN : 0 ≤ (1 / qDen (k + 1)) * (certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δsum ^ 2) :=
          le_trans (abs_nonneg _) hQErr
        have hΔStepNN : 0 ≤ (1 / qDen (k + 1)) * Δsum := le_trans (abs_nonneg _) hQStepAbs
        have h2 := mul_le_mul hQErr hSumSwt (Finset.sum_nonneg fun _ _ => abs_nonneg _) hQErrNN
        have h3 := mul_le_mul hQStepAbs hMetSum (Finset.sum_nonneg fun _ _ => abs_nonneg _) hΔStepNN
        linarith
    _ = (placedTripCard / qDen (k + 1)) *
        (card2 * (2 * (H_sl_max * P_thin_max) + (2 * ((D2 : ℝ) ^ 3)) * pairCap) +
         certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δsum ^ 2 +
         4 * Δsum * (D_card * R1_max)) +
      (card2 / qDen (k + 1)) *
        ((pickC1 * openTripCard) * (2 * D_card * R1_max + 2 * P_thin_max) +
         p_col_max * allPlacedTripCard) := by ring

/-! ### 3. Exact `band3CollinearPairs` Symmetry, `δ_B3` Cancellation & `S / Ŝ` Creation Cancellation -/

private lemma collinear_perm_13_nd {a b c : ℤ × ℤ} (h : Collinear a b c) : Collinear c b a := by
  unfold Collinear at h ⊢; linarith

private lemma collinear_perm_12_nd {a b c : ℤ × ℤ} (h : Collinear a b c) : Collinear b a c := by
  unfold Collinear at h ⊢; linarith

/-- Exact Band-3 collinear triple symmetry connecting `∑_{v ∈ B₃} band3CollinearPairs RB2 v S₁ {w}`
    to `band3CollinearPairs RB2 w S₁ B₃` (root at `w`). -/
lemma sum_band3CollinearPairs_singleton_right_eq {n RB2 : ℕ}
    (B₃ S₁ : Finset (Fin n × Fin n)) (w : Fin n × Fin n) :
    (∑ v ∈ B₃, (band3CollinearPairs RB2 v S₁ {w} : ℝ)) =
      (band3CollinearPairs RB2 w S₁ B₃ : ℝ) := by
  exact_mod_cast (show (∑ v ∈ B₃, band3CollinearPairs RB2 v S₁ {w}) = band3CollinearPairs RB2 w S₁ B₃ by
    unfold band3CollinearPairs
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => (x.2.1, x.1)) ?_ ?_ ?_
    · rintro ⟨v, ⟨p, w'⟩⟩ hx
      rcases Finset.mem_sigma.mp hx with ⟨hv, hpw⟩
      rcases Finset.mem_filter.mp hpw with ⟨hpwP, hvp, hvw', hpw', hCol, hRB⟩
      have hwEq : w' = w := Finset.mem_singleton.mp (Finset.mem_product.mp hpwP).2
      subst hwEq
      have hpS1 : p ∈ S₁ := (Finset.mem_product.mp hpwP).1
      have hH := rInfVec_primVec_triple_all hvp hvw' hpw' hCol hRB
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpS1, hv⟩, hpw'.symm, hvw'.symm, hvp.symm,
        collinear_perm_13_nd hCol, hH 1 0 (by decide)⟩
    · rintro ⟨v₁, ⟨p₁, w₁⟩⟩ hx₁ ⟨v₂, ⟨p₂, w₂⟩⟩ hx₂ hEq
      have hw1 : w₁ = w := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1).2
      have hw2 : w₂ = w := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1).2
      have hvEq : v₁ = v₂ := congrArg Prod.snd hEq
      have hpEq : p₁ = p₂ := congrArg Prod.fst hEq
      subst hvEq; subst hpEq; subst hw1; subst hw2; rfl
    · rintro ⟨p, v⟩ hpv
      rcases Finset.mem_filter.mp hpv with ⟨hpvP, hwp, hwv, hpvNe, hCol, hRB⟩
      rcases Finset.mem_product.mp hpvP with ⟨hpS1, hvB3⟩
      have hH := rInfVec_primVec_triple_all hwp hwv hpvNe hCol hRB
      refine ⟨⟨v, (p, w)⟩, Finset.mem_sigma.mpr ⟨hvB3, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hpS1, Finset.mem_singleton_self w⟩,
         hpvNe.symm, hwv.symm, hwp.symm, collinear_perm_13_nd hCol, hH 1 0 (by decide)⟩⟩, rfl⟩)

/-- Exact Band-3 collinear triple symmetry connecting `∑_{v ∈ B₃} band3CollinearPairs RB2 v {p} S₂`
    to `band3CollinearPairs RB2 p B₃ S₂` (root at `p`). -/
lemma sum_band3CollinearPairs_singleton_left_eq {n RB2 : ℕ}
    (B₃ S₂ : Finset (Fin n × Fin n)) (p : Fin n × Fin n) :
    (∑ v ∈ B₃, (band3CollinearPairs RB2 v {p} S₂ : ℝ)) =
      (band3CollinearPairs RB2 p B₃ S₂ : ℝ) := by
  have h1 : (∑ v ∈ B₃, (band3CollinearPairs RB2 v {p} S₂ : ℝ)) =
      ∑ v ∈ B₃, (band3CollinearPairs RB2 v S₂ {p} : ℝ) :=
    Finset.sum_congr rfl fun v _ => by rw [band3CollinearPairs_symm]
  rw [h1, sum_band3CollinearPairs_singleton_right_eq, band3CollinearPairs_symm]

/-- Helper: exact partition of a weighted sum over `B₃` by residue classes mod `D₀` (`Fin D₀ × Fin D₀`). -/
def residueSubFinset {n : ℕ} (D₀ : ℕ) (S : Finset (Fin n × Fin n)) (r : Fin D₀ × Fin D₀) :
    Finset (Fin n × Fin n) :=
  S.filter fun v => v.1.1 % D₀ = r.1.1 ∧ v.2.1 % D₀ = r.2.1

lemma egloCharWeight_eq_on_residue {n D₀ : ℕ} (hD₀ : 0 < D₀)
    (a : NonTrivCharIdx D₀) (isIm : Bool) (r : Fin D₀ × Fin D₀)
    {v : Fin n × Fin n} (hv : v.1.1 % D₀ = r.1.1 ∧ v.2.1 % D₀ = r.2.1) :
    egloCharWeight D₀ a isIm v =
      let θ : ℝ := 2 * Real.pi * (((a.1.1 : ℤ) * (r.1.1 : ℤ) + (a.1.2 : ℤ) * (r.2.1 : ℤ) : ℤ) : ℝ) / (D₀ : ℝ)
      if isIm then Real.sin θ else Real.cos θ := by
  dsimp only
  have hMod1 : (v.1.1 : ℤ) = (D₀ : ℤ) * ((v.1.1 / D₀ : ℕ) : ℤ) + (r.1.1 : ℤ) := by
    have hNat := Nat.div_add_mod v.1.1 D₀; rw [hv.1] at hNat; exact_mod_cast hNat.symm
  have hMod2 : (v.2.1 : ℤ) = (D₀ : ℤ) * ((v.2.1 / D₀ : ℕ) : ℤ) + (r.2.1 : ℤ) := by
    have hNat := Nat.div_add_mod v.2.1 D₀; rw [hv.2] at hNat; exact_mod_cast hNat.symm
  set q : ℤ := (a.1.1 : ℤ) * ((v.1.1 / D₀ : ℕ) : ℤ) + (a.1.2 : ℤ) * ((v.2.1 / D₀ : ℕ) : ℤ)
  have hD0Pos : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr hD₀
  have hAngle : 2 * Real.pi * (((a.1.1 : ℤ) * (v.1.1 : ℤ) + (a.1.2 : ℤ) * (v.2.1 : ℤ) : ℤ) : ℝ) / (D₀ : ℝ) =
      2 * Real.pi * (((a.1.1 : ℤ) * (r.1.1 : ℤ) + (a.1.2 : ℤ) * (r.2.1 : ℤ) : ℤ) : ℝ) / (D₀ : ℝ) +
      (q : ℝ) * (2 * Real.pi) := by
    have hInt : (a.1.1 : ℤ) * (v.1.1 : ℤ) + (a.1.2 : ℤ) * (v.2.1 : ℤ) =
        (a.1.1 : ℤ) * (r.1.1 : ℤ) + (a.1.2 : ℤ) * (r.2.1 : ℤ) + (D₀ : ℤ) * q := by
      rw [hMod1, hMod2]; dsimp only [q]; ring
    rw [hInt]; push_cast; field_simp [hD0Pos.ne']
  unfold egloCharWeight addChar2D Process.toZ
  cases isIm
  · simp only [Bool.false_eq_true, ↓reduceIte, Complex.exp_ofReal_mul_I_re]
    rw [hAngle, Real.cos_add_int_mul_two_pi]
  · simp only [↓reduceIte, Complex.exp_ofReal_mul_I_im]
    rw [hAngle, Real.sin_add_int_mul_two_pi]

lemma sum_residueSubFinset_eq {n D₀ : ℕ} (hD₀ : 0 < D₀)
    (S : Finset (Fin n × Fin n)) (f : (Fin n × Fin n) → ℝ) :
    (∑ v ∈ S, f v) = ∑ r : Fin D₀ × Fin D₀, ∑ v ∈ residueSubFinset D₀ S r, f v := by
  have hDisj : ((Finset.univ : Finset (Fin D₀ × Fin D₀)) : Set (Fin D₀ × Fin D₀)).PairwiseDisjoint
      (residueSubFinset D₀ S) := fun r₁ _ r₂ _ hNe => by
    rw [Function.onFun, Finset.disjoint_left]; intro v hv1 hv2
    rcases (Finset.mem_filter.mp hv1).2 with ⟨h1x, h1y⟩
    rcases (Finset.mem_filter.mp hv2).2 with ⟨h2x, h2y⟩
    exact hNe (Prod.ext (Fin.ext (h1x.symm.trans h2x)) (Fin.ext (h1y.symm.trans h2y)))
  have hBi : (Finset.univ : Finset (Fin D₀ × Fin D₀)).biUnion (residueSubFinset D₀ S) = S := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, residueSubFinset, Finset.mem_filter]
    exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ⟨(⟨v.1.1 % D₀, Nat.mod_lt _ hD₀⟩, ⟨v.2.1 % D₀, Nat.mod_lt _ hD₀⟩), hv, rfl, rfl⟩⟩
  rw [← Finset.sum_biUnion hDisj, hBi]

/-- Fast polymorphic double-sum helper: avoids running `ring` on `band1SigProbStep` / `certStageGrid`. -/
private lemma sum_double_const_add_mul_le {α : Type*} [Fintype α]
    {A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) {f g : α → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y)
    (hf1 : (∑ x : α, f x) ≤ 1) (hg1 : (∑ y : α, g y) ≤ 1) :
    (∑ x : α, ∑ y : α, A * (B + C * f x * g y)) ≤
      A * (((Fintype.card α : ℝ) ^ 2) * B + C) := by
  have hEq : (∑ x : α, ∑ y : α, A * (B + C * f x * g y)) =
      A * (((Fintype.card α : ℝ) ^ 2) * B + C * (∑ x : α, f x) * (∑ y : α, g y)) := by
    have hInner : ∀ x : α, (∑ y : α, A * (B + C * f x * g y)) =
        A * ((Fintype.card α : ℝ) * B + (C * f x) * (∑ y : α, g y)) := fun x => by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
    simp_rw [hInner, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hEq]
  refine mul_le_mul_of_nonneg_left ?_ hA
  have hSf : 0 ≤ ∑ x : α, f x := Finset.sum_nonneg fun x _ => hf0 x
  have hSg : 0 ≤ ∑ y : α, g y := Finset.sum_nonneg fun y _ => hg0 y
  have hProd : (∑ x : α, f x) * (∑ y : α, g y) ≤ 1 := by
    calc (∑ x : α, f x) * (∑ y : α, g y) ≤ 1 * 1 := mul_le_mul hf1 hg1 hSg zero_le_one
      _ = 1 := one_mul 1
  nlinarith

private lemma sum_single_const_add_mul_le {α : Type*} [Fintype α]
    {A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) {f : α → ℝ}
    (hf1 : (∑ x : α, f x) ≤ 1) :
    (∑ x : α, A * (B + C * f x)) ≤ A * ((Fintype.card α : ℝ) * B + C) := by
  have hEq : (∑ x : α, A * (B + C * f x)) = A * ((Fintype.card α : ℝ) * B + C * (∑ x : α, f x)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
  rw [hEq]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hA

/-- **EXACT `δ_B3` CANCELLATION FOR `R_k` (`χ = 1`)**:
    Cancels all three coordinate `δ_B3` sums between `egloROpenWt` and `egloTR`! -/
theorem egloR_deltaB3_cancel_le {n R0 M_dir RB2 m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (deltaB3 : (Fin n × Fin n) → ℝ)
    {δ_Y ε_X osc_T3 osc_W : ℝ} (hδY0 : 0 ≤ δ_Y) (hεX0 : 0 ≤ ε_X) (hOscT30 : 0 ≤ osc_T3) (hOscW0 : 0 ≤ osc_W)
    (hDeltaB3 : ∀ u ∈ st.openSet,
      (u ∈ paperRefinedCellPts hn R0 M_dir c₁ ∨ u ∈ paperRefinedCellPts hn R0 M_dir c₂ ∨
       u ∈ microSubCellPts hn R0 M_dir hm B₃) → |deltaB3 u| ≤ δ_Y)
    (hOpenB3 : ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ) ≤
      2 * egloScaleB n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpenC2 : ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) ≤
      ((n : ℝ) ^ 2) * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOpenC1 : ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) ≤
      ((n : ℝ) ^ 2) * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁)
    (hOpenWt2 : (∑ ij : Fin m × Fin m,
      egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOpenWt1 : (∑ ij : Fin m × Fin m,
      egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁)
    (_hBTripLe : egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ ≤ 64 * egloRScale n m)
    -- Depth-1 `I_stk` open-pair tracking for coordinates 3, 2, 1:
    (hStk3 : ∀ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃, ∀ σ₁ σ₂ : Band1StateSig R0,
      |(band3CollinearPairs RB2 v
          (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
          (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
        (band3CollinearPairs RB2 v
          (paperRefinedCellPts hn R0 M_dir c₁)
          (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
          (band1SigProbStep M_dir n k c₁ σ₁ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁) *
          (band1SigProbStep M_dir n k c₂ σ₂ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)| ≤
      ε_X * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hStk2 : ∀ w ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂, ∀ σ₁ σ₃ : Band1StateSig R0,
      |(band3CollinearPairs RB2 w
          (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
          (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) : ℝ) -
        (band3CollinearPairs RB2 w
          (paperRefinedCellPts hn R0 M_dir c₁)
          (microSubCellPts hn R0 M_dir hm B₃) : ℝ) *
          (band1SigProbStep M_dir n k c₁ σ₁ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁) *
          (band1SigProbStep M_dir n k B₃.cell σ₃ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)| ≤
      ε_X * ((band3CollinearPairs RB2 w
          (paperRefinedCellPts hn R0 M_dir c₁)
          (microSubCellPts hn R0 M_dir hm B₃) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hStk1 : ∀ p ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁, ∀ σ₂ σ₃ : Band1StateSig R0,
      |(band3CollinearPairs RB2 p
          (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃)
          (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
        (band3CollinearPairs RB2 p
          (microSubCellPts hn R0 M_dir hm B₃)
          (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
          (band1SigProbStep M_dir n k c₂ σ₂ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) *
          (band1SigProbStep M_dir n k B₃.cell σ₃ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)| ≤
      ε_X * ((band3CollinearPairs RB2 p
          (microSubCellPts hn R0 M_dir hm B₃)
          (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    -- Oscillation bounds (`egloT3` pointwise + `ruleGloOscWeight` for `T2` and `T1`):
    (hOsc3 : ∀ v ∈ microSubCellPts hn R0 M_dir hm B₃,
      |(band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
        egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| ≤ osc_T3 * (((n : ℝ) ^ 2) * Real.log (n : ℝ)))
    (hOsc2 : (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
      |(band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOsc1 : (∑ ij : Fin m × Fin m, ∑ p ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
      |(band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
        egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁) :
    let qSl : PaperRefinedCell R0 → ℝ := fun c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
    let qDen := qSl c₁ * qSl c₂ * qSl B₃.cell
    let card2D : ℝ := (Fintype.card (Band1StateSig R0) : ℝ) ^ 2
    (∑ σ₁ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      |((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
            deltaB3 v *
              ((band3CollinearPairs RB2 v
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
               egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
                 (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
                 (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))) +
        (∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
            deltaB3 w *
              (egloCoord2OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ σ₁ σ₃ w -
               egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                 (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
                 (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))) +
        (∑ ij : Fin m × Fin m, ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁,
            deltaB3 p *
              (egloCoord1OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₂ B₃ σ₂ σ₃ p -
               egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                 (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) *
                 (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))))|) ≤
      δ_Y * (2 * card2D * ε_X * (1 + 129 + osc_W) + 2 * (osc_T3 + osc_W)) * egloRScale n m * qDen := by
  intro qSl qDen card2D
  have hQPos : ∀ c, 0 < qSl c := fun _ => Real.exp_pos _
  have hDisjSig : ∀ A : Finset (Fin n × Fin n),
      ((Finset.univ : Finset (Band1StateSig R0)) : Set (Band1StateSig R0)).PairwiseDisjoint
        (fun σ => stateLabeledOpenSet st A σ) := fun A a _ b _ hab => by
    rw [Function.onFun, Finset.disjoint_left]; intro x hxa hxb
    exact hab ((Finset.mem_filter.mp hxa).2.symm.trans (Finset.mem_filter.mp hxb).2)
  have hBiSig : ∀ A : Finset (Fin n × Fin n),
      (Finset.univ : Finset (Band1StateSig R0)).biUnion (fun σ => stateLabeledOpenSet st A σ) =
        st.openSet ∩ A := fun A => by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, stateLabeledOpenSet, Finset.mem_filter]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨siteStateSig st x, h, rfl⟩⟩
  have hSumBeta : ∀ c : PaperRefinedCell R0, (∑ σ : Band1StateSig R0, band1SigProbStep M_dir n k c σ) ≤ 1 := fun c => sum_band1SigProbStep_le_one c
  have hBeta0 : ∀ (c : PaperRefinedCell R0) (σ : Band1StateSig R0), 0 ≤ band1SigProbStep M_dir n k c σ := fun c σ => (band1SigProbStep_bounds c σ).1
  -- Coord 3 bound:
  have hC3 : (∑ σ₁ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      |∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
        deltaB3 v *
          ((band3CollinearPairs RB2 v
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
           egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
             (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
             (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))|) ≤
      δ_Y * (2 * card2D * ε_X + 2 * osc_T3) * egloRScale n m * qDen := by
    have hPerSig : ∀ σ₁ σ₂ : Band1StateSig R0,
        (∑ σ₃ : Band1StateSig R0,
          |∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
            deltaB3 v *
              ((band3CollinearPairs RB2 v
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
               egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
                 (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
                 (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))|) ≤
        δ_Y * (ε_X + osc_T3 * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) *
          (2 * egloRScale n m * qDen) := by
      intro σ₁ σ₂
      have hStep : ∀ σ₃,
          |∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
            deltaB3 v * (_ - _)| ≤
          ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
            δ_Y * (ε_X + osc_T3 * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) *
              (((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂) := fun σ₃ => by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v hv => ?_)
        have hvO : v ∈ st.openSet := (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1
        have hvB : v ∈ microSubCellPts hn R0 M_dir hm B₃ := (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2
        rw [abs_mul]
        have hDB := hDeltaB3 v hvO (Or.inr (Or.inr hvB))
        have hS := hStk3 v (Finset.mem_inter.mpr ⟨hvO, hvB⟩) σ₁ σ₂
        have hO := hOsc3 v hvB
        have hDiff : |(band3CollinearPairs RB2 v
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
            egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
              (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
              (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂)| ≤
            (ε_X + osc_T3 * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) *
              (((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂) := by
          have hSplit := abs_sub_le
            (band3CollinearPairs RB2 v
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)
            ((band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
              (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))
            (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
              (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))
          have hFac : (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
                (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) -
              egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
                (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) =
              ((band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
                egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) *
                ((band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂)) := by ring
          have h2 : |((band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
                egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) *
                ((band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))| ≤
              osc_T3 * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) *
                ((band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂)) := by
            have hNN : 0 ≤ (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) :=
              mul_nonneg (mul_nonneg (hBeta0 c₁ σ₁) (hQPos c₁).le) (mul_nonneg (hBeta0 c₂ σ₂) (hQPos c₂).le)
            rw [abs_mul, abs_of_nonneg hNN]
            exact mul_le_mul_of_nonneg_right hO hNN
          rw [hFac] at hSplit
          linarith
        calc _ ≤ δ_Y * ((ε_X + osc_T3 * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) *
              (((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂)) :=
            mul_le_mul hDB hDiff (abs_nonneg _) hδY0
          _ = _ := by ring
      calc ∑ σ₃, |∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃, _|
          ≤ ∑ σ₃, ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃, _ :=
            Finset.sum_le_sum fun σ₃ _ => hStep σ₃
        _ = ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ) *
            (δ_Y * (ε_X + osc_T3 * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) *
              (((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂)) := by
            rw [← Finset.sum_biUnion (hDisjSig _), hBiSig, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * egloScaleB n m * qSl B₃.cell) *
            (δ_Y * (ε_X + osc_T3 * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) *
              (((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂)) := by
            have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
            refine mul_le_mul_of_nonneg_right hOpenB3 ?_
            have := hBeta0 c₁ σ₁; have := hBeta0 c₂ σ₂; have := (hQPos c₁).le; have := (hQPos c₂).le
            positivity
        _ = δ_Y * (ε_X + osc_T3 * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) *
            (2 * egloRScale n m * qDen) := by dsimp only [qDen]; unfold egloRScale; ring
    have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hScNN : 0 ≤ 2 * egloRScale n m * qDen := by
      dsimp only [qDen]; unfold egloRScale; have := egloScaleB_pos n m; have := hQPos c₁; have := hQPos c₂; have := hQPos B₃.cell; positivity
    calc ∑ σ₁, ∑ σ₂, ∑ σ₃, _
        ≤ ∑ σ₁, ∑ σ₂, (δ_Y * (2 * egloRScale n m * qDen)) *
            (ε_X + osc_T3 * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) :=
          Finset.sum_le_sum fun σ₁ _ => Finset.sum_le_sum fun σ₂ _ =>
            le_trans (hPerSig σ₁ σ₂) (le_of_eq (by
              set b1 := band1SigProbStep M_dir n k c₁ σ₁
              set b2 := band1SigProbStep M_dir n k c₂ σ₂
              ring))
      _ ≤ (δ_Y * (2 * egloRScale n m * qDen)) * (card2D * ε_X + osc_T3) := by
          simpa only [card2D] using sum_double_const_add_mul_le
            (mul_nonneg hδY0 hScNN) hOscT30 (hBeta0 c₁) (hBeta0 c₂) (hSumBeta c₁) (hSumBeta c₂)
      _ = δ_Y * (2 * card2D * ε_X + 2 * osc_T3) * egloRScale n m * qDen := by ring
  -- Helper: total static pair weight over `st.openSet ∩ c₂` and `st.openSet ∩ c₁` via `hOsc2/1 + hOpenMicro2/1 + hBTripLe`:
  have hStat2 : (∑ w ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂,
      (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ)) ≤
      (128 + osc_W) * egloRScale n m * qSl c₂ := by
    have hDisjM : ((Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).PairwiseDisjoint
        (fun ij => st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) := fun a _ b _ hab => by
      refine Finset.disjoint_of_subset_right Finset.inter_subset_right (Finset.disjoint_of_subset_left Finset.inter_subset_right ?_)
      apply microSubCellPts_disjoint hn R0 M_dir hm; intro hEq
      exact hab (Prod.ext (congrArg MicroSubCell.ix hEq) (congrArg MicroSubCell.iy hEq))
    have hBiM : (Finset.univ : Finset (Fin m × Fin m)).biUnion
        (fun ij => st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) =
        st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂ := by
      rw [← Finset.inter_biUnion, biUnion_microSubCellPts_eq_cell]
    rw [← hBiM, Finset.sum_biUnion hDisjM]
    have hSplit : (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
        (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ)) ≤
        (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
          |(band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
           egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) +
        ∑ ij : Fin m × Fin m,
          egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ij _ => ?_
      have hConst : egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) =
          ∑ _w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
            egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hConst, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => by linarith [le_abs_self ((band3CollinearPairs RB2 w
        (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)]
    have hMain : (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
        128 * egloRScale n m * qSl c₂ := hOpenWt2
    linarith
  have hStat1 : (∑ p ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁,
      (band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) ≤
      (128 + osc_W) * egloRScale n m * qSl c₁ := by
    have hDisjM : ((Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).PairwiseDisjoint
        (fun ij => st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) := fun a _ b _ hab => by
      refine Finset.disjoint_of_subset_right Finset.inter_subset_right (Finset.disjoint_of_subset_left Finset.inter_subset_right ?_)
      apply microSubCellPts_disjoint hn R0 M_dir hm; intro hEq
      exact hab (Prod.ext (congrArg MicroSubCell.ix hEq) (congrArg MicroSubCell.iy hEq))
    have hBiM : (Finset.univ : Finset (Fin m × Fin m)).biUnion
        (fun ij => st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) =
        st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁ := by
      rw [← Finset.inter_biUnion, biUnion_microSubCellPts_eq_cell]
    rw [← hBiM, Finset.sum_biUnion hDisjM]
    have hSplit : (∑ ij : Fin m × Fin m, ∑ p ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
        (band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) ≤
        (∑ ij : Fin m × Fin m, ∑ p ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
          |(band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
           egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) +
        ∑ ij : Fin m × Fin m,
          egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
            ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ij _ => ?_
      have hConst : egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) =
          ∑ _p ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
            egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hConst, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => by linarith [le_abs_self ((band3CollinearPairs RB2 p
        (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
        egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃)]
    have hMain : (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤
        128 * egloRScale n m * qSl c₁ := hOpenWt1
    linarith
  -- Coord 2 bound:
  have hC2 : (∑ σ₁ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      |∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
        deltaB3 w *
          (egloCoord2OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ σ₁ σ₃ w -
           egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
             (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
             (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))|) ≤
      δ_Y * (card2D * ε_X * (129 + osc_W) + osc_W) * egloRScale n m * qDen := by
    have hCoord2Eq : ∀ σ₁ σ₃ w, egloCoord2OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ σ₁ σ₃ w =
        (band3CollinearPairs RB2 w (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
          (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) : ℝ) := fun σ₁ σ₃ w => by
      unfold egloCoord2OpenWt; simp only [one_mul]
      exact sum_band3CollinearPairs_singleton_right_eq _ _ w
    have hPer13 : ∀ σ₁ σ₃ : Band1StateSig R0,
        (∑ σ₂ : Band1StateSig R0,
          |∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
            deltaB3 w * (egloCoord2OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ σ₁ σ₃ w -
              egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
                (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))|) ≤
        δ_Y * (ε_X * (129 + osc_W) + osc_W * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k B₃.cell σ₃) *
          egloRScale n m * qDen := by
      intro σ₁ σ₃
      have hStep : ∀ σ₂,
          |∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
            deltaB3 w * (egloCoord2OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ σ₁ σ₃ w -
              egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
                (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))| ≤
          ∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
            (δ_Y * ε_X * ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) +
                egloScaleB n m * Real.log (n : ℝ)) * qSl c₁ * qSl B₃.cell +
             δ_Y * (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell) *
                |(band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
                  egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) := fun σ₂ => by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ =>
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun w hw => ?_))
        have hwO : w ∈ st.openSet := (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).1
        have hwM : w ∈ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ := (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).2
        have hwC : w ∈ paperRefinedCellPts hn R0 M_dir c₂ := microSubCellPts_subset_cell hn R0 M_dir hm _ hwM
        rw [abs_mul, hCoord2Eq]
        have hDB := hDeltaB3 w hwO (Or.inr (Or.inl hwC))
        have hS := hStk2 w (Finset.mem_inter.mpr ⟨hwO, hwC⟩) σ₁ σ₃
        have hSplit := abs_sub_le
          (band3CollinearPairs RB2 w (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
            (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) : ℝ)
          ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) *
            (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))
          (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))
        have hNN : 0 ≤ (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell) :=
          mul_nonneg (mul_nonneg (hBeta0 c₁ σ₁) (hQPos c₁).le) (mul_nonneg (hBeta0 B₃.cell σ₃) (hQPos B₃.cell).le)
        have hFac : |(band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) *
              (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell) -
            egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell)| =
            |(band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
              egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| *
              ((band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell)) := by
          rw [show (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) *
                (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell) -
              egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell) =
              ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
                egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) *
                ((band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell)) by ring,
            abs_mul, abs_of_nonneg hNN]
        have hDiff : |(band3CollinearPairs RB2 w (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
              (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) : ℝ) -
            egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell)| ≤
            ε_X * ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) +
              egloScaleB n m * Real.log (n : ℝ)) * qSl c₁ * qSl B₃.cell +
            (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell) *
              |(band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
                egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| := by linarith [hSplit, hS, hFac]
        have hM := mul_le_mul hDB hDiff (abs_nonneg _) hδY0
        refine le_trans hM ?_
        rw [mul_add]; exact le_of_eq (by congr 1 <;> simp only [mul_assoc])
      have hDisjM : ((Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).PairwiseDisjoint
          (fun ij => st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) := fun a _ b _ hab => by
        refine Finset.disjoint_of_subset_right Finset.inter_subset_right (Finset.disjoint_of_subset_left Finset.inter_subset_right ?_)
        apply microSubCellPts_disjoint hn R0 M_dir hm; intro hEq
        exact hab (Prod.ext (congrArg MicroSubCell.ix hEq) (congrArg MicroSubCell.iy hEq))
      have hBiM : (Finset.univ : Finset (Fin m × Fin m)).biUnion
          (fun ij => st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) =
          st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂ := by
        rw [← Finset.inter_biUnion, biUnion_microSubCellPts_eq_cell]
      calc ∑ σ₂, _ ≤ ∑ σ₂, ∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂, _ :=
            Finset.sum_le_sum fun σ₂ _ => hStep σ₂
        _ = ∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩, _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ij _ => ?_
            rw [← Finset.sum_biUnion (hDisjSig _), hBiSig]
        _ = (δ_Y * ε_X * qSl c₁ * qSl B₃.cell) *
              ((∑ w ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂,
                (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ)) +
               ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) * (egloScaleB n m * Real.log (n : ℝ))) +
            (δ_Y * (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell)) *
              (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
                |(band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
                  egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) := by
            simp_rw [Finset.sum_add_distrib]
            congr 1
            · have hS1 : (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
                  δ_Y * ε_X * ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) +
                    egloScaleB n m * Real.log (n : ℝ)) * qSl c₁ * qSl B₃.cell) =
                  (δ_Y * ε_X * qSl c₁ * qSl B₃.cell) *
                    (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
                      ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) +
                        egloScaleB n m * Real.log (n : ℝ))) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ij _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
              rw [hS1]; congr 1
              simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
              congr 1
              · rw [← hBiM, Finset.sum_biUnion hDisjM]
              · have hCardSum : (∑ ij : Fin m × Fin m, ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) =
                    ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := by
                  rw [← hBiM, Finset.card_biUnion hDisjM]; push_cast; rfl
                rw [← Finset.sum_mul, hCardSum]
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ij _ => (Finset.mul_sum _ _ _).symm
        _ ≤ (δ_Y * ε_X * qSl c₁ * qSl B₃.cell) *
              ((128 + osc_W) * egloRScale n m * qSl c₂ + ((n : ℝ) ^ 2 * qSl c₂) * (egloScaleB n m * Real.log (n : ℝ))) +
            (δ_Y * (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell)) *
              (osc_W * egloRScale n m * qSl c₂) := by
            have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
            have hScBNN : 0 ≤ egloScaleB n m * Real.log (n : ℝ) := mul_nonneg (egloScaleB_pos n m).le hLogNN
            have hC1NN : 0 ≤ δ_Y * ε_X * qSl c₁ * qSl B₃.cell := by have := (hQPos c₁).le; have := (hQPos B₃.cell).le; positivity
            have hC2NN : 0 ≤ δ_Y * (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell) := by
              have := hBeta0 c₁ σ₁; have := hBeta0 B₃.cell σ₃; have := (hQPos c₁).le; have := (hQPos B₃.cell).le; positivity
            exact add_le_add
              (mul_le_mul_of_nonneg_left (add_le_add hStat2 (mul_le_mul_of_nonneg_right hOpenC2 hScBNN)) hC1NN)
              (mul_le_mul_of_nonneg_left hOsc2 hC2NN)
        _ = δ_Y * (ε_X * (129 + osc_W) + osc_W * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k B₃.cell σ₃) *
              egloRScale n m * qDen := by dsimp only [qDen]; unfold egloRScale; ring
    have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hScNN : 0 ≤ egloRScale n m * qDen := by
      dsimp only [qDen]; unfold egloRScale; have := egloScaleB_pos n m; have := hQPos c₁; have := hQPos c₂; have := hQPos B₃.cell; positivity
    have hSwap : (∑ σ₁ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
        |∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
          deltaB3 w * (egloCoord2OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ σ₁ σ₃ w -
            egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
              (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))|) =
        ∑ σ₁ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0, _ :=
      Finset.sum_congr rfl fun σ₁ _ => Finset.sum_comm
    rw [hSwap]
    calc _ ≤ ∑ σ₁, ∑ σ₃, (δ_Y * (egloRScale n m * qDen)) *
            (ε_X * (129 + osc_W) + osc_W * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k B₃.cell σ₃) :=
          Finset.sum_le_sum fun σ₁ _ => Finset.sum_le_sum fun σ₃ _ =>
            le_trans (hPer13 σ₁ σ₃) (le_of_eq (by
              set b1 := band1SigProbStep M_dir n k c₁ σ₁
              set b3 := band1SigProbStep M_dir n k B₃.cell σ₃
              ring))
      _ ≤ (δ_Y * (egloRScale n m * qDen)) * (card2D * (ε_X * (129 + osc_W)) + osc_W) := by
          simpa only [card2D] using sum_double_const_add_mul_le
            (mul_nonneg hδY0 hScNN) hOscW0 (hBeta0 c₁) (hBeta0 B₃.cell) (hSumBeta c₁) (hSumBeta B₃.cell)
      _ = δ_Y * (card2D * ε_X * (129 + osc_W) + osc_W) * egloRScale n m * qDen := by ring
  -- Coord 1 bound (symmetric to Coord 2):
  have hC1 : (∑ σ₁ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      |∑ ij : Fin m × Fin m, ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁,
        deltaB3 p *
          (egloCoord1OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₂ B₃ σ₂ σ₃ p -
           egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
             (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) *
             (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))|) ≤
      δ_Y * (card2D * ε_X * (129 + osc_W) + osc_W) * egloRScale n m * qDen := by
    have hCoord1Eq : ∀ σ₂ σ₃ p, egloCoord1OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₂ B₃ σ₂ σ₃ p =
        (band3CollinearPairs RB2 p (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃)
          (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) := fun σ₂ σ₃ p => by
      unfold egloCoord1OpenWt; simp only [one_mul]
      exact sum_band3CollinearPairs_singleton_left_eq _ _ p
    have hPer23 : ∀ σ₂ σ₃ : Band1StateSig R0,
        (∑ σ₁ : Band1StateSig R0,
          |∑ ij : Fin m × Fin m, ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁,
            deltaB3 p * (egloCoord1OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₂ B₃ σ₂ σ₃ p -
              egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) *
                (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))|) ≤
        δ_Y * (ε_X * (129 + osc_W) + osc_W * band1SigProbStep M_dir n k c₂ σ₂ * band1SigProbStep M_dir n k B₃.cell σ₃) *
          egloRScale n m * qDen := by
      intro σ₂ σ₃
      have hStep : ∀ σ₁,
          |∑ ij : Fin m × Fin m, ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁,
            deltaB3 p * (egloCoord1OpenWt hn R0 M_dir RB2 hm (fun _ => 1) st c₂ B₃ σ₂ σ₃ p -
              egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) *
                (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))| ≤
          ∑ ij : Fin m × Fin m, ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁,
            (δ_Y * ε_X * ((band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) +
                egloScaleB n m * Real.log (n : ℝ)) * qSl c₂ * qSl B₃.cell +
             δ_Y * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell) *
                |(band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
                  egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) := fun σ₁ => by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ =>
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p hp => ?_))
        have hpO : p ∈ st.openSet := (Finset.mem_inter.mp (Finset.mem_filter.mp hp).1).1
        have hpM : p ∈ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩ := (Finset.mem_inter.mp (Finset.mem_filter.mp hp).1).2
        have hpC : p ∈ paperRefinedCellPts hn R0 M_dir c₁ := microSubCellPts_subset_cell hn R0 M_dir hm _ hpM
        rw [abs_mul, hCoord1Eq]
        have hDB := hDeltaB3 p hpO (Or.inl hpC)
        have hS := hStk1 p (Finset.mem_inter.mpr ⟨hpO, hpC⟩) σ₂ σ₃
        have hSplit := abs_sub_le
          (band3CollinearPairs RB2 p (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃)
            (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)
          ((band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
            (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))
          (egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
            (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))
        have hNN : 0 ≤ (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell) :=
          mul_nonneg (mul_nonneg (hBeta0 c₂ σ₂) (hQPos c₂).le) (mul_nonneg (hBeta0 B₃.cell σ₃) (hQPos B₃.cell).le)
        have hFac : |(band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
              (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell) -
            egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
              (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell)| =
            |(band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
              egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| *
              ((band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell)) := by
          rw [show (band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
                (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell) -
              egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell) =
              ((band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
                egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) *
                ((band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell)) by ring,
            abs_mul, abs_of_nonneg hNN]
        have hDiff : |(band3CollinearPairs RB2 p (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃)
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
            egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
              (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell)| ≤
            ε_X * ((band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) +
              egloScaleB n m * Real.log (n : ℝ)) * qSl c₂ * qSl B₃.cell +
            (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell) *
              |(band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
                egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| := by linarith [hSplit, hS, hFac]
        have hM := mul_le_mul hDB hDiff (abs_nonneg _) hδY0
        refine le_trans hM ?_
        rw [mul_add]; exact le_of_eq (by congr 1 <;> simp only [mul_assoc])
      have hDisjM : ((Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).PairwiseDisjoint
          (fun ij => st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) := fun a _ b _ hab => by
        refine Finset.disjoint_of_subset_right Finset.inter_subset_right (Finset.disjoint_of_subset_left Finset.inter_subset_right ?_)
        apply microSubCellPts_disjoint hn R0 M_dir hm; intro hEq
        exact hab (Prod.ext (congrArg MicroSubCell.ix hEq) (congrArg MicroSubCell.iy hEq))
      have hBiM : (Finset.univ : Finset (Fin m × Fin m)).biUnion
          (fun ij => st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) =
          st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁ := by
        rw [← Finset.inter_biUnion, biUnion_microSubCellPts_eq_cell]
      calc ∑ σ₁, _ ≤ ∑ σ₁, ∑ ij : Fin m × Fin m, ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁, _ :=
            Finset.sum_le_sum fun σ₁ _ => hStep σ₁
        _ = ∑ ij : Fin m × Fin m, ∑ p ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩, _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ij _ => ?_
            rw [← Finset.sum_biUnion (hDisjSig _), hBiSig]
        _ = (δ_Y * ε_X * qSl c₂ * qSl B₃.cell) *
              ((∑ p ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁,
                (band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) +
               ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) * (egloScaleB n m * Real.log (n : ℝ))) +
            (δ_Y * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell)) *
              (∑ ij : Fin m × Fin m, ∑ p ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
                |(band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
                  egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) := by
            simp_rw [Finset.sum_add_distrib]
            congr 1
            · have hS1 : (∑ ij : Fin m × Fin m, ∑ p ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
                  δ_Y * ε_X * ((band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) +
                    egloScaleB n m * Real.log (n : ℝ)) * qSl c₂ * qSl B₃.cell) =
                  (δ_Y * ε_X * qSl c₂ * qSl B₃.cell) *
                    (∑ ij : Fin m × Fin m, ∑ p ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
                      ((band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) +
                        egloScaleB n m * Real.log (n : ℝ))) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ij _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
              rw [hS1]; congr 1
              simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
              congr 1
              · rw [← hBiM, Finset.sum_biUnion hDisjM]
              · have hCardSum : (∑ ij : Fin m × Fin m, ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) =
                    ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) := by
                  rw [← hBiM, Finset.card_biUnion hDisjM]; push_cast; rfl
                rw [← Finset.sum_mul, hCardSum]
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ij _ => (Finset.mul_sum _ _ _).symm
        _ ≤ (δ_Y * ε_X * qSl c₂ * qSl B₃.cell) *
              ((128 + osc_W) * egloRScale n m * qSl c₁ + ((n : ℝ) ^ 2 * qSl c₁) * (egloScaleB n m * Real.log (n : ℝ))) +
            (δ_Y * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell)) *
              (osc_W * egloRScale n m * qSl c₁) := by
            have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
            have hScBNN : 0 ≤ egloScaleB n m * Real.log (n : ℝ) := mul_nonneg (egloScaleB_pos n m).le hLogNN
            have hC1NN : 0 ≤ δ_Y * ε_X * qSl c₂ * qSl B₃.cell := by have := (hQPos c₂).le; have := (hQPos B₃.cell).le; positivity
            have hC2NN : 0 ≤ δ_Y * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell) := by
              have := hBeta0 c₂ σ₂; have := hBeta0 B₃.cell σ₃; have := (hQPos c₂).le; have := (hQPos B₃.cell).le; positivity
            exact add_le_add
              (mul_le_mul_of_nonneg_left (add_le_add hStat1 (mul_le_mul_of_nonneg_right hOpenC1 hScBNN)) hC1NN)
              (mul_le_mul_of_nonneg_left hOsc1 hC2NN)
        _ = δ_Y * (ε_X * (129 + osc_W) + osc_W * band1SigProbStep M_dir n k c₂ σ₂ * band1SigProbStep M_dir n k B₃.cell σ₃) *
              egloRScale n m * qDen := by dsimp only [qDen]; unfold egloRScale; ring
    have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hScNN : 0 ≤ egloRScale n m * qDen := by
      dsimp only [qDen]; unfold egloRScale; have := egloScaleB_pos n m; have := hQPos c₁; have := hQPos c₂; have := hQPos B₃.cell; positivity
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun σ₂ _ => Finset.sum_comm]
    calc _ ≤ ∑ σ₂, ∑ σ₃, (δ_Y * (egloRScale n m * qDen)) *
            (ε_X * (129 + osc_W) + osc_W * band1SigProbStep M_dir n k c₂ σ₂ * band1SigProbStep M_dir n k B₃.cell σ₃) :=
          Finset.sum_le_sum fun σ₂ _ => Finset.sum_le_sum fun σ₃ _ =>
            le_trans (hPer23 σ₂ σ₃) (le_of_eq (by
              set b2 := band1SigProbStep M_dir n k c₂ σ₂
              set b3 := band1SigProbStep M_dir n k B₃.cell σ₃
              ring))
      _ ≤ (δ_Y * (egloRScale n m * qDen)) * (card2D * (ε_X * (129 + osc_W)) + osc_W) := by
          simpa only [card2D] using sum_double_const_add_mul_le
            (mul_nonneg hδY0 hScNN) hOscW0 (hBeta0 c₂) (hBeta0 B₃.cell) (hSumBeta c₂) (hSumBeta B₃.cell)
      _ = δ_Y * (card2D * ε_X * (129 + osc_W) + osc_W) * egloRScale n m * qDen := by ring
  -- Combine all 3 coordinate cancellations by triangle inequality!
  have hTri3 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c => by
    linarith [abs_add_le (a + b) c, abs_add_le a b]
  refine le_trans (Finset.sum_le_sum fun σ₁ _ => Finset.sum_le_sum fun σ₂ _ => Finset.sum_le_sum fun σ₃ _ => hTri3 _ _ _) ?_
  simp_rw [Finset.sum_add_distrib]
  linarith [hC3, hC2, hC1]

/-! ### 4. Character (`χ ≠ 1`) & `S_k / Ŝ_k` `δ_B3` Cancellations, Creation Cancellation & Affected-Site Tail -/

/-- Constant character value on a residue class `r ∈ Fin D₀ × Fin D₀`. -/
noncomputable def egloCharResidueVal (D₀ : ℕ) (a : NonTrivCharIdx D₀) (isIm : Bool)
    (r : Fin D₀ × Fin D₀) : ℝ :=
  let θ : ℝ := 2 * Real.pi * (((a.1.1 : ℤ) * (r.1.1 : ℤ) + (a.1.2 : ℤ) * (r.2.1 : ℤ) : ℤ) : ℝ) / (D₀ : ℝ)
  if isIm then Real.sin θ else Real.cos θ

private lemma abs_egloCharResidueVal_le_one (D₀ : ℕ) (a : NonTrivCharIdx D₀) (isIm : Bool)
    (r : Fin D₀ × Fin D₀) : |egloCharResidueVal D₀ a isIm r| ≤ 1 := by
  unfold egloCharResidueVal; split_ifs
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

private lemma sum_band3CollinearPairs_residue_right {n D₀ RB2 : ℕ} (hD₀ : 0 < D₀)
    (w : Fin n × Fin n) (S₁ S₃ : Finset (Fin n × Fin n)) :
    (∑ r : Fin D₀ × Fin D₀, (band3CollinearPairs RB2 w S₁ (residueSubFinset D₀ S₃ r) : ℝ)) =
      (band3CollinearPairs RB2 w S₁ S₃ : ℝ) := by
  have hDisj : ((Finset.univ : Finset (Fin D₀ × Fin D₀)) : Set (Fin D₀ × Fin D₀)).PairwiseDisjoint
      (residueSubFinset D₀ S₃) := fun r₁ _ r₂ _ hNe => by
    rw [Function.onFun, Finset.disjoint_left]; intro v hv1 hv2
    rcases (Finset.mem_filter.mp hv1).2 with ⟨h1x, h1y⟩
    rcases (Finset.mem_filter.mp hv2).2 with ⟨h2x, h2y⟩
    exact hNe (Prod.ext (Fin.ext (h1x.symm.trans h2x)) (Fin.ext (h1y.symm.trans h2y)))
  have hBi : (Finset.univ : Finset (Fin D₀ × Fin D₀)).biUnion (residueSubFinset D₀ S₃) = S₃ := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, residueSubFinset, Finset.mem_filter]
    exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ⟨(⟨v.1.1 % D₀, Nat.mod_lt _ hD₀⟩, ⟨v.2.1 % D₀, Nat.mod_lt _ hD₀⟩), hv, rfl, rfl⟩⟩
  have hSing : (({0} : Finset (Fin 1)).biUnion (fun _ => S₁)) = S₁ := by simp
  have hU := band3CollinearPairs_biUnion RB2 w ({0} : Finset (Fin 1)) (fun _ => S₁) (by simp)
    Finset.univ (residueSubFinset D₀ S₃) hDisj
  rw [hSing, hBi] at hU; simpa only [Finset.sum_singleton] using hU.symm

private lemma sum_band3CollinearPairs_residue_left {n D₀ RB2 : ℕ} (hD₀ : 0 < D₀)
    (p : Fin n × Fin n) (S₃ S₂ : Finset (Fin n × Fin n)) :
    (∑ r : Fin D₀ × Fin D₀, (band3CollinearPairs RB2 p (residueSubFinset D₀ S₃ r) S₂ : ℝ)) =
      (band3CollinearPairs RB2 p S₃ S₂ : ℝ) := by
  have hSwap := sum_band3CollinearPairs_residue_right (RB2 := RB2) hD₀ p S₂ S₃
  simpa only [band3CollinearPairs_symm RB2 p] using hSwap

private lemma egloCharWeight_weighted_sum_right {n D₀ RB2 : ℕ} (hD₀ : 0 < D₀)
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (S₃ S₁ : Finset (Fin n × Fin n)) (w : Fin n × Fin n) :
    (∑ v ∈ S₃, egloCharWeight D₀ a isIm v * (band3CollinearPairs RB2 v S₁ {w} : ℝ)) =
      ∑ r : Fin D₀ × Fin D₀, egloCharResidueVal D₀ a isIm r *
        (band3CollinearPairs RB2 w S₁ (residueSubFinset D₀ S₃ r) : ℝ) := by
  rw [sum_residueSubFinset_eq hD₀ S₃]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hEq : (∑ v ∈ residueSubFinset D₀ S₃ r, egloCharWeight D₀ a isIm v * (band3CollinearPairs RB2 v S₁ {w} : ℝ)) =
      ∑ v ∈ residueSubFinset D₀ S₃ r, egloCharResidueVal D₀ a isIm r * (band3CollinearPairs RB2 v S₁ {w} : ℝ) :=
    Finset.sum_congr rfl fun v hv => by
      rw [egloCharWeight_eq_on_residue hD₀ a isIm r (Finset.mem_filter.mp hv).2]; rfl
  rw [hEq, ← Finset.mul_sum, sum_band3CollinearPairs_singleton_right_eq]

private lemma egloCharWeight_weighted_sum_left {n D₀ RB2 : ℕ} (hD₀ : 0 < D₀)
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (S₃ S₂ : Finset (Fin n × Fin n)) (p : Fin n × Fin n) :
    (∑ v ∈ S₃, egloCharWeight D₀ a isIm v * (band3CollinearPairs RB2 v {p} S₂ : ℝ)) =
      ∑ r : Fin D₀ × Fin D₀, egloCharResidueVal D₀ a isIm r *
        (band3CollinearPairs RB2 p (residueSubFinset D₀ S₃ r) S₂ : ℝ) := by
  rw [sum_residueSubFinset_eq hD₀ S₃]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hEq : (∑ v ∈ residueSubFinset D₀ S₃ r, egloCharWeight D₀ a isIm v * (band3CollinearPairs RB2 v {p} S₂ : ℝ)) =
      ∑ v ∈ residueSubFinset D₀ S₃ r, egloCharResidueVal D₀ a isIm r * (band3CollinearPairs RB2 v {p} S₂ : ℝ) :=
    Finset.sum_congr rfl fun v hv => by
      rw [egloCharWeight_eq_on_residue hD₀ a isIm r (Finset.mem_filter.mp hv).2]; rfl
  rw [hEq, ← Finset.mul_sum, sum_band3CollinearPairs_singleton_left_eq]

/-- Reusable static pair weight upper bound over `st.openSet ∩ C₂`. -/
private lemma sum_open_band3Pairs_c2_le {n R0 M_dir RB2 m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) {osc_W : ℝ}
    (hOpenWt2 : (∑ ij : Fin m × Fin m,
      egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOsc2 : (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
      |(band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) :
    (∑ w ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂,
      (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ)) ≤
      (128 + osc_W) * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂ := by
  let qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂
  have hDisjM : ((Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).PairwiseDisjoint
      (fun ij => st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) := fun a _ b _ hab => by
    refine Finset.disjoint_of_subset_right Finset.inter_subset_right (Finset.disjoint_of_subset_left Finset.inter_subset_right ?_)
    apply microSubCellPts_disjoint hn R0 M_dir hm; intro hEq
    exact hab (Prod.ext (congrArg MicroSubCell.ix hEq) (congrArg MicroSubCell.iy hEq))
  have hBiM : (Finset.univ : Finset (Fin m × Fin m)).biUnion
      (fun ij => st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) =
      st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂ := by
    rw [← Finset.inter_biUnion, biUnion_microSubCellPts_eq_cell]
  rw [← hBiM, Finset.sum_biUnion hDisjM]
  have hSplit : (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
      (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ)) ≤
      (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
        |(band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
         egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) +
      ∑ ij : Fin m × Fin m,
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ij _ => ?_
    have hConst : egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) =
        ∑ _w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
          egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hConst, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => by linarith [le_abs_self ((band3CollinearPairs RB2 w
      (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
      egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)]
  have hMain : (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * qSl2 := hOpenWt2
  linarith

/-- Reusable static pair weight upper bound over `st.openSet ∩ C₁`. -/
private lemma sum_open_band3Pairs_c1_le {n R0 M_dir RB2 m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) {osc_W : ℝ}
    (hOpenWt1 : (∑ ij : Fin m × Fin m,
      egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁)
    (hOsc1 : (∑ ij : Fin m × Fin m, ∑ p ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
      |(band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
        egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁) :
    (∑ p ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁,
      (band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) ≤
      (128 + osc_W) * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁ := by
  have hSymm : ∀ p : Fin n × Fin n,
      (band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) =
      (band3CollinearPairs RB2 p (paperRefinedCellPts hn R0 M_dir c₂) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) := fun p => by
    rw [band3CollinearPairs_symm]
  have hT1EqT2 : ∀ ij : Fin m × Fin m,
      egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ =
      egloT2 hn R0 M_dir RB2 hm c₂ ⟨c₁, ij.1, ij.2⟩ B₃ := fun ij => by
    unfold egloT1 egloT2; dsimp only; split_ifs with h0
    · rfl
    · congr 1; exact Finset.sum_congr rfl fun v _ => by rw [band3CollinearPairs_symm]
  simp_rw [hSymm]
  refine sum_open_band3Pairs_c2_le hn hm C0 uMax eta1 k st c₂ c₁ B₃ ?_ ?_
  · simpa only [← hT1EqT2] using hOpenWt1
  · simpa only [← hSymm, ← hT1EqT2] using hOsc1

/-- **EXACT `δ_B3` CANCELLATION FOR `R̂_k` (`χ ≠ 1`)**:
    Cancels all three coordinate `δ_B3` sums between `egloROpenWt (egloCharWeight D₀ a isIm)` and `egloTRHat`
    using residue-class depth-1 `I_stk`, `egloCharWeight_shift_cos_sin`, and `ruleGloOscWeight`! -/
theorem egloRHat_deltaB3_cancel_le {n R0 M_dir RB2 D₀ m : ℕ} (hn : 0 < n) (hm : 0 < m) (hD₀ : 0 < D₀)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (deltaB3 : (Fin n × Fin n) → ℝ)
    {δ_Y ε_X osc_T3 osc_W : ℝ} (hδY0 : 0 ≤ δ_Y) (hεX0 : 0 ≤ ε_X) (hOscT30 : 0 ≤ osc_T3) (hOscW0 : 0 ≤ osc_W)
    (hDeltaB3 : ∀ u ∈ st.openSet,
      (u ∈ paperRefinedCellPts hn R0 M_dir c₁ ∨ u ∈ paperRefinedCellPts hn R0 M_dir c₂ ∨
       u ∈ microSubCellPts hn R0 M_dir hm B₃) → |deltaB3 u| ≤ δ_Y)
    (hOpenB3 : ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ) ≤
      2 * egloScaleB n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpenC2 : ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) ≤
      ((n : ℝ) ^ 2) * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOpenC1 : ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) ≤
      ((n : ℝ) ^ 2) * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁)
    (hOpenWt2 : (∑ ij : Fin m × Fin m,
      egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOpenWt1 : (∑ ij : Fin m × Fin m,
      egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁)
    (_hBTripLe : egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ ≤ 64 * egloRScale n m)
    -- Depth-1 `I_stk` open-pair tracking (coord 3, plus residue-class coord 2 & coord 1):
    (hStk3 : ∀ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃, ∀ σ₁ σ₂ : Band1StateSig R0,
      |(band3CollinearPairs RB2 v
          (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
          (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
        (band3CollinearPairs RB2 v
          (paperRefinedCellPts hn R0 M_dir c₁)
          (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
          (band1SigProbStep M_dir n k c₁ σ₁ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁) *
          (band1SigProbStep M_dir n k c₂ σ₂ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)| ≤
      ε_X * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hStk2Res : ∀ w ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂,
      ∀ σ₁ σ₃ : Band1StateSig R0, ∀ r : Fin D₀ × Fin D₀,
      |(band3CollinearPairs RB2 w
          (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
          (residueSubFinset D₀ (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) r) : ℝ) -
        (band3CollinearPairs RB2 w
          (paperRefinedCellPts hn R0 M_dir c₁)
          (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r) : ℝ) *
          (band1SigProbStep M_dir n k c₁ σ₁ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁) *
          (band1SigProbStep M_dir n k B₃.cell σ₃ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)| ≤
      ε_X * ((band3CollinearPairs RB2 w
          (paperRefinedCellPts hn R0 M_dir c₁)
          (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hStk1Res : ∀ p ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁,
      ∀ σ₂ σ₃ : Band1StateSig R0, ∀ r : Fin D₀ × Fin D₀,
      |(band3CollinearPairs RB2 p
          (residueSubFinset D₀ (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) r)
          (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
        (band3CollinearPairs RB2 p
          (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r)
          (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
          (band1SigProbStep M_dir n k c₂ σ₂ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) *
          (band1SigProbStep M_dir n k B₃.cell σ₃ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)| ≤
      ε_X * ((band3CollinearPairs RB2 p
          (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r)
          (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    -- Oscillation bounds (`egloT3` + all 6 `ruleGloOscWeight` bounds):
    (hOsc3 : ∀ v ∈ microSubCellPts hn R0 M_dir hm B₃,
      |(band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
        egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| ≤ osc_T3 * (((n : ℝ) ^ 2) * Real.log (n : ℝ)))
    (hOsc2 : (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
      |(band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOsc1 : (∑ ij : Fin m × Fin m, ∑ p ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
      |(band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
        egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁)
    (hOsc2Hat : (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
      |(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
          band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) -
        egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOscSin2 : (∑ w ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂,
      |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
        band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOsc1Hat : (∑ ij : Fin m × Fin m, ∑ p ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
      |(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
          band3CollinearPairsCos D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true) -
        egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁)
    (hOscSin1 : (∑ p ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁,
      |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
        band3CollinearPairsSin D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁) :
    let wt : (Fin n × Fin n) → ℝ := egloCharWeight D₀ a isIm
    let qSl : PaperRefinedCell R0 → ℝ := fun c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
    let qDen := qSl c₁ * qSl c₂ * qSl B₃.cell
    let card2D : ℝ := (Fintype.card (Band1StateSig R0) : ℝ) ^ 2
    (∑ σ₁ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      |((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
            wt v * deltaB3 v *
              ((band3CollinearPairs RB2 v
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
               egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
                 (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
                 (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))) +
        (∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
            deltaB3 w *
              (egloCoord2OpenWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₁ σ₃ w -
               wt w * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                 (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
                 (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))) +
        (∑ ij : Fin m × Fin m, ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁,
            deltaB3 p *
              (egloCoord1OpenWt hn R0 M_dir RB2 hm wt st c₂ B₃ σ₂ σ₃ p -
               wt p * egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                 (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) *
                 (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))))|) ≤
      δ_Y * (2 * card2D * ε_X * (129 + ((D₀ : ℝ) ^ 2) + osc_W) + 2 * osc_T3 + 4 * osc_W) * egloRScale n m * qDen := by
  intro wt qSl qDen card2D
  have hwt : ∀ u : Fin n × Fin n, |wt u| ≤ 1 := egloCharWeight_abs_le_one D₀ a isIm
  have hwtAlt : ∀ u : Fin n × Fin n, |egloCharWeight D₀ a (!isIm) u| ≤ 1 := egloCharWeight_abs_le_one D₀ a (!isIm)
  have hQPos : ∀ c, 0 < qSl c := fun _ => Real.exp_pos _
  have hBeta0 : ∀ (c : PaperRefinedCell R0) (σ : Band1StateSig R0), 0 ≤ band1SigProbStep M_dir n k c σ :=
    fun c σ => (band1SigProbStep_bounds c σ).1
  have hSumBeta : ∀ (c : PaperRefinedCell R0), (∑ σ : Band1StateSig R0, band1SigProbStep M_dir n k c σ) ≤ 1 :=
    fun c => sum_band1SigProbStep_le_one c
  have hDisjSig : ∀ A : Finset (Fin n × Fin n),
      ((Finset.univ : Finset (Band1StateSig R0)) : Set (Band1StateSig R0)).PairwiseDisjoint
        (fun σ => stateLabeledOpenSet st A σ) := fun A x _ y _ hxy => by
    rw [Function.onFun, Finset.disjoint_left]; intro u hux huy
    exact hxy ((Finset.mem_filter.mp hux).2.symm.trans (Finset.mem_filter.mp huy).2)
  have hBiSig : ∀ A : Finset (Fin n × Fin n),
      (Finset.univ : Finset (Band1StateSig R0)).biUnion (fun σ => stateLabeledOpenSet st A σ) =
        st.openSet ∩ A := fun A => by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, stateLabeledOpenSet, Finset.mem_filter]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨siteStateSig st u, h, rfl⟩⟩
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hScNN : 0 ≤ egloRScale n m * qDen := by
    dsimp only [qDen]; unfold egloRScale; have := egloScaleB_pos n m; have := hQPos c₁; have := hQPos c₂; have := hQPos B₃.cell; positivity
  -- Coord 3 bound (identical to `χ = 1` using `|wt v| ≤ 1`):
  have hC3 : (∑ σ₁ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      |∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
        wt v * deltaB3 v *
          ((band3CollinearPairs RB2 v
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
           egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
             (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
             (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))|) ≤
      δ_Y * (2 * card2D * ε_X + 2 * osc_T3) * egloRScale n m * qDen := by
    have hPerSig : ∀ σ₁ σ₂ : Band1StateSig R0,
        (∑ σ₃ : Band1StateSig R0,
          |∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
            wt v * deltaB3 v *
              ((band3CollinearPairs RB2 v
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
               egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
                 (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
                 (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))|) ≤
        (δ_Y * (2 * egloRScale n m * qDen)) *
          (ε_X + osc_T3 * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) := by
      intro σ₁ σ₂
      have hPt : ∀ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
          |wt v * deltaB3 v *
            ((band3CollinearPairs RB2 v
                (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
                (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
             egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
               (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
               (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))| ≤
          δ_Y * (ε_X + osc_T3 * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) *
            (((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂) := by
        intro v hv
        have hvO : v ∈ st.openSet := (Finset.mem_inter.mp hv).1
        have hvB3 : v ∈ microSubCellPts hn R0 M_dir hm B₃ := (Finset.mem_inter.mp hv).2
        rw [abs_mul, abs_mul]
        have hWtDB : |wt v| * |deltaB3 v| ≤ δ_Y := by
          calc |wt v| * |deltaB3 v| ≤ 1 * δ_Y := mul_le_mul (hwt v) (hDeltaB3 v hvO (Or.inr (Or.inr hvB3))) (abs_nonneg _) zero_le_one
            _ = δ_Y := one_mul _
        have hS := hStk3 v hv σ₁ σ₂
        have hO := hOsc3 v hvB3
        have hSplit := abs_sub_le
          (band3CollinearPairs RB2 v (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
            (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)
          ((band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
            (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))
          (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
            (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))
        have hNN : 0 ≤ (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) :=
          mul_nonneg (mul_nonneg (hBeta0 c₁ σ₁) (hQPos c₁).le) (mul_nonneg (hBeta0 c₂ σ₂) (hQPos c₂).le)
        have hOscMul : |(band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
              (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) -
            egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
              (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂)| ≤
            osc_T3 * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) *
              ((band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂)) := by
          set b1 := band1SigProbStep M_dir n k c₁ σ₁; set b2 := band1SigProbStep M_dir n k c₂ σ₂
          rw [show (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
                (b1 * qSl c₁) * (b2 * qSl c₂) - egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 * qSl c₁) * (b2 * qSl c₂) =
              ((band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
                egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * ((b1 * qSl c₁) * (b2 * qSl c₂)) by ring,
            abs_mul, abs_of_nonneg hNN]
          exact mul_le_mul_of_nonneg_right hO hNN
        have hDiff : |(band3CollinearPairs RB2 v (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
            egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
              (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂)| ≤
            (ε_X + osc_T3 * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) *
              (((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂) := by
          set b1 := band1SigProbStep M_dir n k c₁ σ₁; set b2 := band1SigProbStep M_dir n k c₂ σ₂
          linarith [hSplit, hS, hOscMul, show (ε_X + osc_T3 * b1 * b2) * (((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂) =
            ε_X * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) * qSl c₁ * qSl c₂ +
            osc_T3 * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) * ((b1 * qSl c₁) * (b2 * qSl c₂)) by ring]
        exact le_trans (mul_le_mul hWtDB hDiff (abs_nonneg _) hδY0) (le_of_eq (by ring))
      calc ∑ σ₃, _
          ≤ ∑ σ₃, ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
              (δ_Y * (ε_X + osc_T3 * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) *
                (((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂)) :=
            Finset.sum_le_sum fun σ₃ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun v hv => hPt v (Finset.mem_filter.mp hv).1)
        _ = ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ) *
            (δ_Y * (ε_X + osc_T3 * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) *
              (((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂)) := by
            rw [← Finset.sum_biUnion (hDisjSig _), hBiSig, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * egloScaleB n m * qSl B₃.cell) *
            (δ_Y * (ε_X + osc_T3 * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) *
              (((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂)) := by
            refine mul_le_mul_of_nonneg_right hOpenB3 ?_
            have := hBeta0 c₁ σ₁; have := hBeta0 c₂ σ₂; have := (hQPos c₁).le; have := (hQPos c₂).le; positivity
        _ = (δ_Y * (2 * egloRScale n m * qDen)) *
            (ε_X + osc_T3 * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) := by
            set b1 := band1SigProbStep M_dir n k c₁ σ₁; set b2 := band1SigProbStep M_dir n k c₂ σ₂
            dsimp only [qDen]; unfold egloRScale; ring
    calc ∑ σ₁, ∑ σ₂, ∑ σ₃, _
        ≤ ∑ σ₁, ∑ σ₂, (δ_Y * (2 * egloRScale n m * qDen)) *
            (ε_X + osc_T3 * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) :=
          Finset.sum_le_sum fun σ₁ _ => Finset.sum_le_sum fun σ₂ _ => hPerSig σ₁ σ₂
      _ ≤ (δ_Y * (2 * egloRScale n m * qDen)) * (card2D * ε_X + osc_T3) := by
          have hA0 : 0 ≤ δ_Y * (2 * egloRScale n m * qDen) := by
            have hEqA : δ_Y * (2 * egloRScale n m * qDen) = 2 * (δ_Y * (egloRScale n m * qDen)) := by ring
            linarith [mul_nonneg hδY0 hScNN]
          dsimp only [card2D]
          exact sum_double_const_add_mul_le
            (f := fun σ₁ => band1SigProbStep M_dir n k c₁ σ₁)
            (g := fun σ₂ => band1SigProbStep M_dir n k c₂ σ₂)
            hA0 hOscT30 (hBeta0 c₁) (hBeta0 c₂) (hSumBeta c₁) (hSumBeta c₂)
      _ = δ_Y * (2 * card2D * ε_X + 2 * osc_T3) * egloRScale n m * qDen := by ring
  have hStat2 := sum_open_band3Pairs_c2_le hn hm C0 uMax eta1 k st c₁ c₂ B₃ hOpenWt2 hOsc2
  have hStat1 := sum_open_band3Pairs_c1_le hn hm C0 uMax eta1 k st c₁ c₂ B₃ hOpenWt1 hOsc1
  have hCardRes : (Fintype.card (Fin D₀ × Fin D₀) : ℝ) = (D₀ : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, sq]
  -- Coord 2 bound via `egloCharWeight_weighted_sum_right` + `sum_egloCharWeight_band3CollinearPairs_singleton_right`:
  have hC2 : (∑ σ₁ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      |∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
        deltaB3 w *
          (egloCoord2OpenWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₁ σ₃ w -
           wt w * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
             (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
             (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))|) ≤
      δ_Y * (card2D * ε_X * (128 + ((D₀ : ℝ) ^ 2) + osc_W) + 2 * osc_W) * egloRScale n m * qDen := by
    have hPer13 : ∀ σ₁ σ₃ : Band1StateSig R0,
        (∑ σ₂ : Band1StateSig R0,
          |∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
            deltaB3 w *
              (egloCoord2OpenWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₁ σ₃ w -
               wt w * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                 (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
                 (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))|) ≤
        (δ_Y * (egloRScale n m * qDen)) *
          (ε_X * (128 + ((D₀ : ℝ) ^ 2) + osc_W) +
            (2 * osc_W) * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k B₃.cell σ₃) := by
      intro σ₁ σ₃
      set q13 : ℝ := (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell)
      have hq13NN : 0 ≤ q13 := mul_nonneg (mul_nonneg (hBeta0 c₁ σ₁) (hQPos c₁).le) (mul_nonneg (hBeta0 B₃.cell σ₃) (hQPos B₃.cell).le)
      have hPtW : ∀ (ij : Fin m × Fin m), ∀ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
          |deltaB3 w *
            (egloCoord2OpenWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₁ σ₃ w -
             wt w * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
               (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
               (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))| ≤
          (δ_Y * ε_X * qSl c₁ * qSl B₃.cell) *
            ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) +
              ((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ))) +
          (δ_Y * q13) *
            (|(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) -
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| +
             |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false|) := by
        intro ij w hw
        have hwO : w ∈ st.openSet := (Finset.mem_inter.mp hw).1
        have hwC : w ∈ paperRefinedCellPts hn R0 M_dir c₂ := microSubCellPts_subset_cell hn R0 M_dir hm _ (Finset.mem_inter.mp hw).2
        have hDB := hDeltaB3 w hwO (Or.inr (Or.inl hwC))
        -- Split coord2 open sum via residue classes:
        let Wstat := ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
          wt v * (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} : ℝ)
        have hResDiff : |egloCoord2OpenWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₁ σ₃ w - Wstat * q13| ≤
            ε_X * ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) +
              ((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ))) * qSl c₁ * qSl B₃.cell := by
          have hL : egloCoord2OpenWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₁ σ₃ w =
              ∑ r : Fin D₀ × Fin D₀, egloCharResidueVal D₀ a isIm r *
                (band3CollinearPairs RB2 w (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
                  (residueSubFinset D₀ (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) r) : ℝ) :=
            egloCharWeight_weighted_sum_right hD₀ a isIm _ _ w
          have hR : Wstat * q13 =
              ∑ r : Fin D₀ × Fin D₀, egloCharResidueVal D₀ a isIm r *
                ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁)
                  (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r) : ℝ) * q13) := by
            dsimp only [Wstat]
            rw [egloCharWeight_weighted_sum_right hD₀ a isIm _ _ w, Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ => by ring
          rw [hL, hR, ← Finset.sum_sub_distrib]
          calc |∑ r : Fin D₀ × Fin D₀, _|
              ≤ ∑ r : Fin D₀ × Fin D₀, |egloCharResidueVal D₀ a isIm r *
                  ((band3CollinearPairs RB2 w (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
                      (residueSubFinset D₀ (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) r) : ℝ) -
                   (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁)
                      (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r) : ℝ) * q13)| := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r _ => le_of_eq (congrArg abs (by ring)))
            _ ≤ ∑ r : Fin D₀ × Fin D₀,
                  (ε_X * ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁)
                      (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r) : ℝ) +
                    egloScaleB n m * Real.log (n : ℝ)) * qSl c₁ * qSl B₃.cell) := by
                refine Finset.sum_le_sum fun r _ => ?_
                rw [abs_mul]
                have hR0 := hStk2Res w (Finset.mem_inter.mpr ⟨hwO, hwC⟩) σ₁ σ₃ r
                have hEqR : (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁)
                      (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r) : ℝ) * q13 =
                    (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁)
                      (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r) : ℝ) *
                    (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell) := by
                  dsimp only [q13]; ring
                rw [hEqR]
                exact le_trans (mul_le_mul (abs_egloCharResidueVal_le_one D₀ a isIm r) hR0 (abs_nonneg _) zero_le_one)
                  (by rw [one_mul])
            _ = ε_X * ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) +
                  ((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ))) * qSl c₁ * qSl B₃.cell := by
                have hPull : ∀ r : Fin D₀ × Fin D₀,
                    ε_X * ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁)
                      (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r) : ℝ) +
                    egloScaleB n m * Real.log (n : ℝ)) * qSl c₁ * qSl B₃.cell =
                    (ε_X * qSl c₁ * qSl B₃.cell) *
                      ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁)
                        (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r) : ℝ) +
                       egloScaleB n m * Real.log (n : ℝ)) := fun _ => by ring
                simp_rw [hPull, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  nsmul_eq_mul, hCardRes, sum_band3CollinearPairs_residue_right hD₀]
                ring
        -- Shift `Wstat` using `sum_egloCharWeight_band3CollinearPairs_singleton_right`:
        have hShiftDiff : |Wstat - wt w * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| ≤
            |(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) -
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| +
            |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false| := by
          have hSh := sum_egloCharWeight_band3CollinearPairs_singleton_right (RB2 := RB2) a isIm
            (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₁) w
          have hEq : Wstat - wt w * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ =
              wt w * ((∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                  band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) -
                egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) +
              ((if isIm then (1 : ℝ) else -1) * egloCharWeight D₀ a (!isIm) w) *
                (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                  band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) := by
            dsimp only [Wstat]; rw [hSh]; ring
          rw [hEq]
          refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
          · rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_right (hwt w) (abs_nonneg _)) (by rw [one_mul])
          · rw [abs_mul, abs_mul]
            have hSgn : |(if isIm then (1 : ℝ) else -1)| = 1 := by cases isIm <;> norm_num
            rw [hSgn, one_mul]
            exact le_trans (mul_le_mul_of_nonneg_right (hwtAlt w) (abs_nonneg _)) (by rw [one_mul])
        have hTotDiff : |egloCoord2OpenWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₁ σ₃ w -
              wt w * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
                (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell)| ≤
            ε_X * ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) +
              ((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ))) * qSl c₁ * qSl B₃.cell +
            q13 * (|(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) -
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| +
             |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false|) := by
          have hSplit := abs_sub_le
            (egloCoord2OpenWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₁ σ₃ w) (Wstat * q13)
            (wt w * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * q13)
          have hR2 : |Wstat * q13 - wt w * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * q13| ≤
              q13 * (|(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                  band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) -
                egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| +
               |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                  band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false|) := by
            rw [← sub_mul, abs_mul, abs_of_nonneg hq13NN, mul_comm]
            exact mul_le_mul_of_nonneg_left hShiftDiff hq13NN
          have hAssoc : wt w * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (band1SigProbStep M_dir n k c₁ σ₁ * qSl c₁) *
                (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell) =
              wt w * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * q13 := by
            dsimp only [q13]; ring
          rw [hAssoc]; linarith
        rw [abs_mul]
        have hM := mul_le_mul hDB hTotDiff (abs_nonneg _) hδY0
        refine le_trans hM (le_of_eq (by ring))
      have hDisjM : ((Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).PairwiseDisjoint
          (fun ij => st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) := fun a _ b _ hab => by
        refine Finset.disjoint_of_subset_right Finset.inter_subset_right (Finset.disjoint_of_subset_left Finset.inter_subset_right ?_)
        apply microSubCellPts_disjoint hn R0 M_dir hm; intro hEq
        exact hab (Prod.ext (congrArg MicroSubCell.ix hEq) (congrArg MicroSubCell.iy hEq))
      have hBiM : (Finset.univ : Finset (Fin m × Fin m)).biUnion
          (fun ij => st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) =
          st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂ := by
        rw [← Finset.inter_biUnion, biUnion_microSubCellPts_eq_cell]
      calc ∑ σ₂, _
          ≤ ∑ σ₂, ∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
              ((δ_Y * ε_X * qSl c₁ * qSl B₃.cell) *
                ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) +
                  ((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ))) +
               (δ_Y * q13) *
                (|(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                    band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) -
                  egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| +
                 |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                    band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false|)) :=
            Finset.sum_le_sum fun σ₂ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun ij _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun w hw => hPtW ij w (Finset.mem_filter.mp hw).1))
        _ = ∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩, _ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ij _ => ?_
            rw [← Finset.sum_biUnion (hDisjSig _), hBiSig]
        _ = (δ_Y * ε_X * qSl c₁ * qSl B₃.cell) *
              ((∑ w ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂,
                (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ)) +
               ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) * (((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ)))) +
            (δ_Y * q13) *
              ((∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
                  |(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                      band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) -
                    egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) +
               (∑ w ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂,
                  |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                      band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false|)) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            · congr 1
              simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
              congr 1
              · rw [← hBiM, Finset.sum_biUnion hDisjM]
              · have hC : (∑ ij : Fin m × Fin m, ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) =
                    ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := by
                  rw [← hBiM, Finset.card_biUnion hDisjM]; push_cast; rfl
                rw [← Finset.sum_mul, hC]
            · congr 1
              simp_rw [Finset.sum_add_distrib]
              congr 1
              rw [← hBiM, Finset.sum_biUnion hDisjM]
        _ ≤ (δ_Y * ε_X * qSl c₁ * qSl B₃.cell) *
              ((128 + osc_W) * egloRScale n m * qSl c₂ +
               (((n : ℝ) ^ 2) * qSl c₂) * (((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ)))) +
            (δ_Y * q13) * (osc_W * egloRScale n m * qSl c₂ + osc_W * egloRScale n m * qSl c₂) := by
            have hScBNN : 0 ≤ ((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ)) :=
              mul_nonneg (sq_nonneg _) (mul_nonneg (egloScaleB_pos n m).le hLogNN)
            have hC1NN : 0 ≤ δ_Y * ε_X * qSl c₁ * qSl B₃.cell := by have := (hQPos c₁).le; have := (hQPos B₃.cell).le; positivity
            exact add_le_add
              (mul_le_mul_of_nonneg_left (add_le_add hStat2 (mul_le_mul_of_nonneg_right hOpenC2 hScBNN)) hC1NN)
              (mul_le_mul_of_nonneg_left (add_le_add hOsc2Hat hOscSin2) (mul_nonneg hδY0 hq13NN))
        _ = (δ_Y * (egloRScale n m * qDen)) *
            (ε_X * (128 + ((D₀ : ℝ) ^ 2) + osc_W) +
              (2 * osc_W) * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k B₃.cell σ₃) := by
            dsimp only [q13, qDen]; set b1 := band1SigProbStep M_dir n k c₁ σ₁; set b3 := band1SigProbStep M_dir n k B₃.cell σ₃
            unfold egloRScale; ring
    rw [Finset.sum_congr rfl fun σ₁ _ => Finset.sum_comm]
    calc _ ≤ ∑ σ₁, ∑ σ₃, (δ_Y * (egloRScale n m * qDen)) *
            (ε_X * (128 + ((D₀ : ℝ) ^ 2) + osc_W) +
              (2 * osc_W) * band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k B₃.cell σ₃) :=
          Finset.sum_le_sum fun σ₁ _ => Finset.sum_le_sum fun σ₃ _ => hPer13 σ₁ σ₃
      _ ≤ (δ_Y * (egloRScale n m * qDen)) * (card2D * (ε_X * (128 + ((D₀ : ℝ) ^ 2) + osc_W)) + (2 * osc_W)) := by
          dsimp only [card2D]
          exact sum_double_const_add_mul_le
            (f := fun σ₁ => band1SigProbStep M_dir n k c₁ σ₁)
            (g := fun σ₃ => band1SigProbStep M_dir n k B₃.cell σ₃)
            (mul_nonneg hδY0 hScNN) (by linarith) (hBeta0 c₁) (hBeta0 B₃.cell) (hSumBeta c₁) (hSumBeta B₃.cell)
      _ = δ_Y * (card2D * ε_X * (128 + ((D₀ : ℝ) ^ 2) + osc_W) + 2 * osc_W) * egloRScale n m * qDen := by ring
  -- Coord 1 bound via `egloCharWeight_weighted_sum_left` + `sum_egloCharWeight_band3CollinearPairs_singleton_left`:
  have hC1 : (∑ σ₁ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      |∑ ij : Fin m × Fin m, ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁,
        deltaB3 p *
          (egloCoord1OpenWt hn R0 M_dir RB2 hm wt st c₂ B₃ σ₂ σ₃ p -
           wt p * egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
             (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) *
             (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))|) ≤
      δ_Y * (card2D * ε_X * (128 + ((D₀ : ℝ) ^ 2) + osc_W) + 2 * osc_W) * egloRScale n m * qDen := by
    have hPer23 : ∀ σ₂ σ₃ : Band1StateSig R0,
        (∑ σ₁ : Band1StateSig R0,
          |∑ ij : Fin m × Fin m, ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁,
            deltaB3 p *
              (egloCoord1OpenWt hn R0 M_dir RB2 hm wt st c₂ B₃ σ₂ σ₃ p -
               wt p * egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                 (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) *
                 (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))|) ≤
        (δ_Y * (egloRScale n m * qDen)) *
          (ε_X * (128 + ((D₀ : ℝ) ^ 2) + osc_W) +
            (2 * osc_W) * band1SigProbStep M_dir n k c₂ σ₂ * band1SigProbStep M_dir n k B₃.cell σ₃) := by
      intro σ₂ σ₃
      set q23 : ℝ := (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell)
      have hq23NN : 0 ≤ q23 := mul_nonneg (mul_nonneg (hBeta0 c₂ σ₂) (hQPos c₂).le) (mul_nonneg (hBeta0 B₃.cell σ₃) (hQPos B₃.cell).le)
      have hPtP : ∀ (ij : Fin m × Fin m), ∀ p ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
          |deltaB3 p *
            (egloCoord1OpenWt hn R0 M_dir RB2 hm wt st c₂ B₃ σ₂ σ₃ p -
             wt p * egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
               (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) *
               (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))| ≤
          (δ_Y * ε_X * qSl c₂ * qSl B₃.cell) *
            ((band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) +
              ((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ))) +
          (δ_Y * q23) *
            (|(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                band3CollinearPairsCos D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true) -
              egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| +
             |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                band3CollinearPairsSin D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true|) := by
        intro ij p hp
        have hpO : p ∈ st.openSet := (Finset.mem_inter.mp hp).1
        have hpC : p ∈ paperRefinedCellPts hn R0 M_dir c₁ := microSubCellPts_subset_cell hn R0 M_dir hm _ (Finset.mem_inter.mp hp).2
        have hDB := hDeltaB3 p hpO (Or.inl hpC)
        let Wstat := ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
          wt v * (band3CollinearPairs RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
        have hResDiff : |egloCoord1OpenWt hn R0 M_dir RB2 hm wt st c₂ B₃ σ₂ σ₃ p - Wstat * q23| ≤
            ε_X * ((band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) +
              ((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ))) * qSl c₂ * qSl B₃.cell := by
          have hL : egloCoord1OpenWt hn R0 M_dir RB2 hm wt st c₂ B₃ σ₂ σ₃ p =
              ∑ r : Fin D₀ × Fin D₀, egloCharResidueVal D₀ a isIm r *
                (band3CollinearPairs RB2 p
                  (residueSubFinset D₀ (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) r)
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) :=
            egloCharWeight_weighted_sum_left hD₀ a isIm _ _ p
          have hR : Wstat * q23 =
              ∑ r : Fin D₀ × Fin D₀, egloCharResidueVal D₀ a isIm r *
                ((band3CollinearPairs RB2 p
                  (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r)
                  (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) * q23) := by
            dsimp only [Wstat]
            rw [egloCharWeight_weighted_sum_left hD₀ a isIm _ _ p, Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ => by ring
          rw [hL, hR, ← Finset.sum_sub_distrib]
          calc |∑ r : Fin D₀ × Fin D₀, _|
              ≤ ∑ r : Fin D₀ × Fin D₀, |egloCharResidueVal D₀ a isIm r *
                  ((band3CollinearPairs RB2 p
                      (residueSubFinset D₀ (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) r)
                      (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
                   (band3CollinearPairs RB2 p
                      (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r)
                      (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) * q23)| := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r _ => le_of_eq (congrArg abs (by ring)))
            _ ≤ ∑ r : Fin D₀ × Fin D₀,
                  (ε_X * ((band3CollinearPairs RB2 p
                      (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r)
                      (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) +
                    egloScaleB n m * Real.log (n : ℝ)) * qSl c₂ * qSl B₃.cell) := by
                refine Finset.sum_le_sum fun r _ => ?_
                rw [abs_mul]
                have hR0 := hStk1Res p (Finset.mem_inter.mpr ⟨hpO, hpC⟩) σ₂ σ₃ r
                have hEqR : (band3CollinearPairs RB2 p
                      (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r)
                      (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) * q23 =
                    (band3CollinearPairs RB2 p
                      (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r)
                      (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
                    (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) * (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell) := by
                  dsimp only [q23]; ring
                rw [hEqR]
                exact le_trans (mul_le_mul (abs_egloCharResidueVal_le_one D₀ a isIm r) hR0 (abs_nonneg _) zero_le_one)
                  (by rw [one_mul])
            _ = ε_X * ((band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) +
                  ((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ))) * qSl c₂ * qSl B₃.cell := by
                have hPull : ∀ r : Fin D₀ × Fin D₀,
                    ε_X * ((band3CollinearPairs RB2 p
                      (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r)
                      (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) +
                    egloScaleB n m * Real.log (n : ℝ)) * qSl c₂ * qSl B₃.cell =
                    (ε_X * qSl c₂ * qSl B₃.cell) *
                      ((band3CollinearPairs RB2 p
                        (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r)
                        (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) +
                       egloScaleB n m * Real.log (n : ℝ)) := fun _ => by ring
                simp_rw [hPull, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  nsmul_eq_mul, hCardRes, sum_band3CollinearPairs_residue_left hD₀]
                ring
        have hShiftDiff : |Wstat - wt p * egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| ≤
            |(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                band3CollinearPairsCos D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true) -
              egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| +
            |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                band3CollinearPairsSin D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true| := by
          have hSh := sum_egloCharWeight_band3CollinearPairs_singleton_left (RB2 := RB2) a isIm
            (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) p
          have hEq : Wstat - wt p * egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ =
              wt p * ((∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                  band3CollinearPairsCos D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true) -
                egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) +
              ((if isIm then (1 : ℝ) else -1) * egloCharWeight D₀ a (!isIm) p) *
                (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                  band3CollinearPairsSin D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true) := by
            dsimp only [Wstat]; rw [hSh]; ring
          rw [hEq]
          refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
          · rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_right (hwt p) (abs_nonneg _)) (by rw [one_mul])
          · rw [abs_mul, abs_mul]
            have hSgn : |(if isIm then (1 : ℝ) else -1)| = 1 := by cases isIm <;> norm_num
            rw [hSgn, one_mul]
            exact le_trans (mul_le_mul_of_nonneg_right (hwtAlt p) (abs_nonneg _)) (by rw [one_mul])
        have hTotDiff : |egloCoord1OpenWt hn R0 M_dir RB2 hm wt st c₂ B₃ σ₂ σ₃ p -
              wt p * egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) *
                (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell)| ≤
            ε_X * ((band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) +
              ((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ))) * qSl c₂ * qSl B₃.cell +
            q23 * (|(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                band3CollinearPairsCos D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true) -
              egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| +
             |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                band3CollinearPairsSin D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true|) := by
          have hSplit := abs_sub_le
            (egloCoord1OpenWt hn R0 M_dir RB2 hm wt st c₂ B₃ σ₂ σ₃ p) (Wstat * q23)
            (wt p * egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * q23)
          have hR2 : |Wstat * q23 - wt p * egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * q23| ≤
              q23 * (|(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                  band3CollinearPairsCos D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true) -
                egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| +
               |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                  band3CollinearPairsSin D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true|) := by
            rw [← sub_mul, abs_mul, abs_of_nonneg hq23NN, mul_comm]
            exact mul_le_mul_of_nonneg_left hShiftDiff hq23NN
          have hAssoc : wt p * egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) *
                (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell) =
              wt p * egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * q23 := by
            dsimp only [q23]; ring
          rw [hAssoc]; linarith
        rw [abs_mul]
        have hM := mul_le_mul hDB hTotDiff (abs_nonneg _) hδY0
        refine le_trans hM (le_of_eq (by ring))
      have hDisjM : ((Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).PairwiseDisjoint
          (fun ij => st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) := fun a _ b _ hab => by
        refine Finset.disjoint_of_subset_right Finset.inter_subset_right (Finset.disjoint_of_subset_left Finset.inter_subset_right ?_)
        apply microSubCellPts_disjoint hn R0 M_dir hm; intro hEq
        exact hab (Prod.ext (congrArg MicroSubCell.ix hEq) (congrArg MicroSubCell.iy hEq))
      have hBiM : (Finset.univ : Finset (Fin m × Fin m)).biUnion
          (fun ij => st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) =
          st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁ := by
        rw [← Finset.inter_biUnion, biUnion_microSubCellPts_eq_cell]
      calc ∑ σ₁, _
          ≤ ∑ σ₁, ∑ ij : Fin m × Fin m, ∑ p ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁,
              ((δ_Y * ε_X * qSl c₂ * qSl B₃.cell) *
                ((band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) +
                  ((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ))) +
               (δ_Y * q23) *
                (|(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                    band3CollinearPairsCos D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true) -
                  egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| +
                 |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                    band3CollinearPairsSin D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true|)) :=
            Finset.sum_le_sum fun σ₁ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun ij _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun p hp => hPtP ij p (Finset.mem_filter.mp hp).1))
        _ = ∑ ij : Fin m × Fin m, ∑ p ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩, _ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ij _ => ?_
            rw [← Finset.sum_biUnion (hDisjSig _), hBiSig]
        _ = (δ_Y * ε_X * qSl c₂ * qSl B₃.cell) *
              ((∑ p ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁,
                (band3CollinearPairs RB2 p (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) +
               ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) * (((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ)))) +
            (δ_Y * q23) *
              ((∑ ij : Fin m × Fin m, ∑ p ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
                  |(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                      band3CollinearPairsCos D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true) -
                    egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) +
               (∑ p ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁,
                  |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                      band3CollinearPairsSin D₀ a RB2 v {p} (paperRefinedCellPts hn R0 M_dir c₂) true|)) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            · congr 1
              simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
              congr 1
              · rw [← hBiM, Finset.sum_biUnion hDisjM]
              · have hC : (∑ ij : Fin m × Fin m, ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) =
                    ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) := by
                  rw [← hBiM, Finset.card_biUnion hDisjM]; push_cast; rfl
                rw [← Finset.sum_mul, hC]
            · congr 1
              simp_rw [Finset.sum_add_distrib]
              congr 1
              rw [← hBiM, Finset.sum_biUnion hDisjM]
        _ ≤ (δ_Y * ε_X * qSl c₂ * qSl B₃.cell) *
              ((128 + osc_W) * egloRScale n m * qSl c₁ +
               (((n : ℝ) ^ 2) * qSl c₁) * (((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ)))) +
            (δ_Y * q23) * (osc_W * egloRScale n m * qSl c₁ + osc_W * egloRScale n m * qSl c₁) := by
            have hScBNN : 0 ≤ ((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ)) :=
              mul_nonneg (sq_nonneg _) (mul_nonneg (egloScaleB_pos n m).le hLogNN)
            have hC1NN : 0 ≤ δ_Y * ε_X * qSl c₂ * qSl B₃.cell := by have := (hQPos c₂).le; have := (hQPos B₃.cell).le; positivity
            exact add_le_add
              (mul_le_mul_of_nonneg_left (add_le_add hStat1 (mul_le_mul_of_nonneg_right hOpenC1 hScBNN)) hC1NN)
              (mul_le_mul_of_nonneg_left (add_le_add hOsc1Hat hOscSin1) (mul_nonneg hδY0 hq23NN))
        _ = (δ_Y * (egloRScale n m * qDen)) *
            (ε_X * (128 + ((D₀ : ℝ) ^ 2) + osc_W) +
              (2 * osc_W) * band1SigProbStep M_dir n k c₂ σ₂ * band1SigProbStep M_dir n k B₃.cell σ₃) := by
            dsimp only [q23, qDen]; set b2 := band1SigProbStep M_dir n k c₂ σ₂; set b3 := band1SigProbStep M_dir n k B₃.cell σ₃
            unfold egloRScale; ring
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun σ₂ _ => Finset.sum_comm]
    calc _ ≤ ∑ σ₂, ∑ σ₃, (δ_Y * (egloRScale n m * qDen)) *
            (ε_X * (128 + ((D₀ : ℝ) ^ 2) + osc_W) +
              (2 * osc_W) * band1SigProbStep M_dir n k c₂ σ₂ * band1SigProbStep M_dir n k B₃.cell σ₃) :=
          Finset.sum_le_sum fun σ₂ _ => Finset.sum_le_sum fun σ₃ _ => hPer23 σ₂ σ₃
      _ ≤ (δ_Y * (egloRScale n m * qDen)) * (card2D * (ε_X * (128 + ((D₀ : ℝ) ^ 2) + osc_W)) + (2 * osc_W)) := by
          dsimp only [card2D]
          exact sum_double_const_add_mul_le
            (f := fun σ₂ => band1SigProbStep M_dir n k c₂ σ₂)
            (g := fun σ₃ => band1SigProbStep M_dir n k B₃.cell σ₃)
            (mul_nonneg hδY0 hScNN) (by linarith) (hBeta0 c₂) (hBeta0 B₃.cell) (hSumBeta c₂) (hSumBeta B₃.cell)
      _ = δ_Y * (card2D * ε_X * (128 + ((D₀ : ℝ) ^ 2) + osc_W) + 2 * osc_W) * egloRScale n m * qDen := by ring
  have hTri3 : ∀ x y z : ℝ, |x + y + z| ≤ |x| + |y| + |z| := fun x y z => by
    linarith [abs_add_le (x + y) z, abs_add_le x y]
  refine le_trans (Finset.sum_le_sum fun σ₁ _ => Finset.sum_le_sum fun σ₂ _ => Finset.sum_le_sum fun σ₃ _ => hTri3 _ _ _) ?_
  simp_rw [Finset.sum_add_distrib]
  linarith [hC3, hC2, hC1]

/-- **EXACT `δ_B3` CANCELLATION FOR `S_k` (`χ = 1`)**:
    Cancels both coordinate-3 (`v ∈ B₃`) and coordinate-2 (`w ∈ C₂`) `δ_B3` sums between
    `egloSOpenWt (fun _ => 1)` and `egloTSClean`! -/
theorem egloS_deltaB3_cancel_le {n R0 M_dir RB2 m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (deltaB3 : (Fin n × Fin n) → ℝ)
    {δ_Y ε_Y ρ_max osc_T3 osc_W : ℝ}
    (hδY0 : 0 ≤ δ_Y) (hεY0 : 0 ≤ ε_Y) (hρMax0 : 0 ≤ ρ_max) (hOscT30 : 0 ≤ osc_T3) (hOscW0 : 0 ≤ osc_W)
    (hρLe : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) n k c₁ ≤ ρ_max)
    (hDeltaB3 : ∀ u ∈ st.openSet,
      (u ∈ paperRefinedCellPts hn R0 M_dir c₂ ∨ u ∈ microSubCellPts hn R0 M_dir hm B₃) → |deltaB3 u| ≤ δ_Y)
    (hOpenB3 : ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ) ≤
      2 * egloScaleB n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpenC2 : ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) ≤
      ((n : ℝ) ^ 2) * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOpenWt2 : (∑ ij : Fin m × Fin m,
      egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (_hBTripLe : egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ ≤ 64 * egloRScale n m)
    -- Depth-1 `I_stk` placed-open tracking for coordinates 3 and 2:
    (hStkS3 : ∀ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃, ∀ σ₂ : Band1StateSig R0,
      |(band3CollinearPairs RB2 v
          (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
          (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 v
          (paperRefinedCellPts hn R0 M_dir c₁)
          (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
          (band1SigProbStep M_dir n k c₂ σ₂ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)| ≤
      ε_Y * ((n : ℝ) * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hStkS2 : ∀ w ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂, ∀ σ₃ : Band1StateSig R0,
      |(band3CollinearPairs RB2 w
          (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
          (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) : ℝ) -
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 w
          (paperRefinedCellPts hn R0 M_dir c₁)
          (microSubCellPts hn R0 M_dir hm B₃) : ℝ) *
          (band1SigProbStep M_dir n k B₃.cell σ₃ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)| ≤
      ε_Y * (((band3CollinearPairs RB2 w
          (paperRefinedCellPts hn R0 M_dir c₁)
          (microSubCellPts hn R0 M_dir hm B₃) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    -- Oscillation bounds (`egloT3` + `ruleGloOscWeight` for `T2`):
    (hOsc3 : ∀ v ∈ microSubCellPts hn R0 M_dir hm B₃,
      |(band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
        egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| ≤ osc_T3 * (((n : ℝ) ^ 2) * Real.log (n : ℝ)))
    (hOsc2 : (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
      |(band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) :
    let ρ1 : ℝ := unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)
    let qSl : PaperRefinedCell R0 → ℝ := fun c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
    let qDen := qSl c₂ * qSl B₃.cell
    let card1D : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      |((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
            deltaB3 v *
              ((band3CollinearPairs RB2 v
                  (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
               ρ1 * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
                 (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))) +
        (∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
            deltaB3 w *
              (egloCoord2PlacedWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ σ₃ w -
               ρ1 * egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                 (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))))|) ≤
      δ_Y * (card1D * ε_Y * (131 + osc_W) + ρ_max * (2 * osc_T3 + osc_W)) * egloSScale n m * qDen := by
  intro ρ1 qSl qDen card1D
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hQPos : ∀ c, 0 < qSl c := fun _ => Real.exp_pos _
  have hρ1NN : 0 ≤ ρ1 := div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ n k c₁) hnPos.le
  have hρ1Le : ρ1 ≤ ρ_max / (n : ℝ) := div_le_div_of_nonneg_right hρLe hnPos.le
  have hBeta0 : ∀ (c : PaperRefinedCell R0) (σ : Band1StateSig R0), 0 ≤ band1SigProbStep M_dir n k c σ :=
    fun c σ => (band1SigProbStep_bounds c σ).1
  have hSumBeta : ∀ (c : PaperRefinedCell R0), (∑ σ : Band1StateSig R0, band1SigProbStep M_dir n k c σ) ≤ 1 :=
    fun c => sum_band1SigProbStep_le_one c
  have hDisjSig : ∀ A : Finset (Fin n × Fin n),
      ((Finset.univ : Finset (Band1StateSig R0)) : Set (Band1StateSig R0)).PairwiseDisjoint
        (fun σ => stateLabeledOpenSet st A σ) := fun A x _ y _ hxy => by
    rw [Function.onFun, Finset.disjoint_left]; intro u hux huy
    exact hxy ((Finset.mem_filter.mp hux).2.symm.trans (Finset.mem_filter.mp huy).2)
  have hBiSig : ∀ A : Finset (Fin n × Fin n),
      (Finset.univ : Finset (Band1StateSig R0)).biUnion (fun σ => stateLabeledOpenSet st A σ) =
        st.openSet ∩ A := fun A => by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, stateLabeledOpenSet, Finset.mem_filter]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨siteStateSig st u, h, rfl⟩⟩
  have hScNN : 0 ≤ egloSScale n m * qDen := by
    dsimp only [qDen]; unfold egloSScale; have := egloScaleB_pos n m; have := hQPos c₂; have := hQPos B₃.cell; positivity
  have hRDivN : egloRScale n m / (n : ℝ) = egloSScale n m := by
    unfold egloRScale egloSScale; field_simp [hnPos.ne']
  -- Coord 3 bound:
  have hC3 : (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      |∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
        deltaB3 v *
          ((band3CollinearPairs RB2 v
              (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
           ρ1 * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
             (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))|) ≤
      δ_Y * (2 * card1D * ε_Y + 2 * ρ_max * osc_T3) * egloSScale n m * qDen := by
    have hPer2 : ∀ σ₂ : Band1StateSig R0,
        (∑ σ₃ : Band1StateSig R0,
          |∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
            deltaB3 v *
              ((band3CollinearPairs RB2 v
                  (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
               ρ1 * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
                 (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))|) ≤
        (δ_Y * (2 * egloSScale n m * qDen)) * (ε_Y + (ρ_max * osc_T3) * band1SigProbStep M_dir n k c₂ σ₂) := by
      intro σ₂
      have hPt : ∀ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
          |deltaB3 v *
            ((band3CollinearPairs RB2 v
                (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
             ρ1 * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
               (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))| ≤
          δ_Y * (ε_Y + (ρ_max * osc_T3) * band1SigProbStep M_dir n k c₂ σ₂) *
            ((n : ℝ) * Real.log (n : ℝ) * qSl c₂) := by
        intro v hv
        have hvO : v ∈ st.openSet := (Finset.mem_inter.mp hv).1
        have hvB3 : v ∈ microSubCellPts hn R0 M_dir hm B₃ := (Finset.mem_inter.mp hv).2
        rw [abs_mul]
        have hDB := hDeltaB3 v hvO (Or.inr hvB3)
        have hS := hStkS3 v hv σ₂
        have hO := hOsc3 v hvB3
        have hSplit := abs_sub_le
          (band3CollinearPairs RB2 v (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
            (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)
          (ρ1 * (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
            (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))
          (ρ1 * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))
        have hNN : 0 ≤ ρ1 * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) :=
          mul_nonneg hρ1NN (mul_nonneg (hBeta0 c₂ σ₂) (hQPos c₂).le)
        have hOscMul : |ρ1 * (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
              (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) -
            ρ1 * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂)| ≤
            (ρ_max * osc_T3) * band1SigProbStep M_dir n k c₂ σ₂ * ((n : ℝ) * Real.log (n : ℝ) * qSl c₂) := by
          set b2 := band1SigProbStep M_dir n k c₂ σ₂
          rw [show ρ1 * (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
                (b2 * qSl c₂) - ρ1 * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b2 * qSl c₂) =
              ((band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
                egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * (ρ1 * (b2 * qSl c₂)) by ring,
            abs_mul, abs_of_nonneg hNN]
          calc _ ≤ (osc_T3 * (((n : ℝ) ^ 2) * Real.log (n : ℝ))) * (ρ1 * (b2 * qSl c₂)) :=
                mul_le_mul_of_nonneg_right hO hNN
            _ ≤ (osc_T3 * (((n : ℝ) ^ 2) * Real.log (n : ℝ))) * ((ρ_max / (n : ℝ)) * (b2 * qSl c₂)) := by
                have hb2NN : 0 ≤ b2 * qSl c₂ := mul_nonneg (hBeta0 c₂ σ₂) (hQPos c₂).le
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ1Le hb2NN) (by positivity)
            _ = (ρ_max * osc_T3) * b2 * ((n : ℝ) * Real.log (n : ℝ) * qSl c₂) := by field_simp [hnPos.ne']
        have hDiff : |(band3CollinearPairs RB2 v (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
            ρ1 * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂)| ≤
            (ε_Y + (ρ_max * osc_T3) * band1SigProbStep M_dir n k c₂ σ₂) * ((n : ℝ) * Real.log (n : ℝ) * qSl c₂) := by
          set b2 := band1SigProbStep M_dir n k c₂ σ₂
          linarith [hSplit, hS, hOscMul, show (ε_Y + (ρ_max * osc_T3) * b2) * ((n : ℝ) * Real.log (n : ℝ) * qSl c₂) =
            ε_Y * ((n : ℝ) * Real.log (n : ℝ)) * qSl c₂ +
            (ρ_max * osc_T3) * b2 * ((n : ℝ) * Real.log (n : ℝ) * qSl c₂) by ring]
        exact le_trans (mul_le_mul hDB hDiff (abs_nonneg _) hδY0) (le_of_eq (by ring))
      calc ∑ σ₃, _
          ≤ ∑ σ₃, ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
              (δ_Y * (ε_Y + (ρ_max * osc_T3) * band1SigProbStep M_dir n k c₂ σ₂) *
                ((n : ℝ) * Real.log (n : ℝ) * qSl c₂)) :=
            Finset.sum_le_sum fun σ₃ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun v hv => hPt v (Finset.mem_filter.mp hv).1)
        _ = ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ) *
            (δ_Y * (ε_Y + (ρ_max * osc_T3) * band1SigProbStep M_dir n k c₂ σ₂) *
              ((n : ℝ) * Real.log (n : ℝ) * qSl c₂)) := by
            rw [← Finset.sum_biUnion (hDisjSig _), hBiSig, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * egloScaleB n m * qSl B₃.cell) *
            (δ_Y * (ε_Y + (ρ_max * osc_T3) * band1SigProbStep M_dir n k c₂ σ₂) *
              ((n : ℝ) * Real.log (n : ℝ) * qSl c₂)) := by
            refine mul_le_mul_of_nonneg_right hOpenB3 ?_
            have := hBeta0 c₂ σ₂; have := (hQPos c₂).le; positivity
        _ = (δ_Y * (2 * egloSScale n m * qDen)) * (ε_Y + (ρ_max * osc_T3) * band1SigProbStep M_dir n k c₂ σ₂) := by
            set b2 := band1SigProbStep M_dir n k c₂ σ₂; dsimp only [qDen]; unfold egloSScale; ring
    calc ∑ σ₂, ∑ σ₃, _
        ≤ ∑ σ₂, (δ_Y * (2 * egloSScale n m * qDen)) * (ε_Y + (ρ_max * osc_T3) * band1SigProbStep M_dir n k c₂ σ₂) :=
          Finset.sum_le_sum fun σ₂ _ => hPer2 σ₂
      _ ≤ (δ_Y * (2 * egloSScale n m * qDen)) * (card1D * ε_Y + ρ_max * osc_T3) := by
          have hA0 : 0 ≤ δ_Y * (2 * egloSScale n m * qDen) := by
            have hEqA : δ_Y * (2 * egloSScale n m * qDen) = 2 * (δ_Y * (egloSScale n m * qDen)) := by ring
            linarith [mul_nonneg hδY0 hScNN]
          dsimp only [card1D]
          exact sum_single_const_add_mul_le (f := fun σ₂ => band1SigProbStep M_dir n k c₂ σ₂)
            hA0 (mul_nonneg hρMax0 hOscT30) (hSumBeta c₂)
      _ = δ_Y * (2 * card1D * ε_Y + 2 * ρ_max * osc_T3) * egloSScale n m * qDen := by ring
  -- Coord 2 bound:
  have hStat2 := sum_open_band3Pairs_c2_le hn hm C0 uMax eta1 k st c₁ c₂ B₃ hOpenWt2 hOsc2
  have hC2 : (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      |∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
        deltaB3 w *
          (egloCoord2PlacedWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ σ₃ w -
           ρ1 * egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
             (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))|) ≤
      δ_Y * (card1D * ε_Y * (129 + osc_W) + ρ_max * osc_W) * egloSScale n m * qDen := by
    have hCoord2Eq : ∀ σ₃ w, egloCoord2PlacedWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ σ₃ w =
        (band3CollinearPairs RB2 w (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
          (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) : ℝ) := fun σ₃ w => by
      unfold egloCoord2PlacedWt; simp only [one_mul]
      exact sum_band3CollinearPairs_singleton_right_eq _ _ w
    have hPer3 : ∀ σ₃ : Band1StateSig R0,
        (∑ σ₂ : Band1StateSig R0,
          |∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
            deltaB3 w *
              (egloCoord2PlacedWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ σ₃ w -
               ρ1 * egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                 (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))|) ≤
        (δ_Y * (egloSScale n m * qDen)) *
          (ε_Y * (129 + osc_W) + (ρ_max * osc_W) * band1SigProbStep M_dir n k B₃.cell σ₃) := by
      intro σ₃
      set q3 : ℝ := band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell
      have hq3NN : 0 ≤ q3 := mul_nonneg (hBeta0 B₃.cell σ₃) (hQPos B₃.cell).le
      have hPtW : ∀ ij : Fin m × Fin m, ∀ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
          |deltaB3 w *
            (egloCoord2PlacedWt hn R0 M_dir RB2 hm (fun _ => 1) st c₁ B₃ σ₃ w -
             ρ1 * egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * q3)| ≤
          (δ_Y * ε_Y * qSl B₃.cell / (n : ℝ)) *
            ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) +
              egloScaleB n m * Real.log (n : ℝ)) +
          (δ_Y * (ρ_max / (n : ℝ)) * q3) *
            |(band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
              egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| := by
        intro ij w hw
        have hwO : w ∈ st.openSet := (Finset.mem_inter.mp hw).1
        have hwC : w ∈ paperRefinedCellPts hn R0 M_dir c₂ := microSubCellPts_subset_cell hn R0 M_dir hm _ (Finset.mem_inter.mp hw).2
        rw [abs_mul, hCoord2Eq]
        have hDB := hDeltaB3 w hwO (Or.inl hwC)
        have hS := hStkS2 w (Finset.mem_inter.mpr ⟨hwO, hwC⟩) σ₃
        have hSplit := abs_sub_le
          (band3CollinearPairs RB2 w (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
            (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) : ℝ)
          (ρ1 * (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) * q3)
          (ρ1 * egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * q3)
        have hFac : |ρ1 * (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) * q3 -
              ρ1 * egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * q3| ≤
            ((ρ_max / (n : ℝ)) * q3) *
              |(band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
                egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| := by
          rw [show ρ1 * (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) * q3 -
                ρ1 * egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * q3 =
              (ρ1 * q3) * ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
                egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) by ring,
            abs_mul, abs_of_nonneg (mul_nonneg hρ1NN hq3NN)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ1Le hq3NN) (abs_nonneg _)
        have hDiff : |(band3CollinearPairs RB2 w (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
              (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) : ℝ) -
            ρ1 * egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * q3| ≤
            ε_Y * (((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) +
                egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ)) * qSl B₃.cell +
            ((ρ_max / (n : ℝ)) * q3) *
              |(band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
                egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| := by linarith
        exact le_trans (mul_le_mul hDB hDiff (abs_nonneg _) hδY0) (le_of_eq (by ring))
      have hDisjM : ((Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).PairwiseDisjoint
          (fun ij => st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) := fun a _ b _ hab => by
        refine Finset.disjoint_of_subset_right Finset.inter_subset_right (Finset.disjoint_of_subset_left Finset.inter_subset_right ?_)
        apply microSubCellPts_disjoint hn R0 M_dir hm; intro hEq
        exact hab (Prod.ext (congrArg MicroSubCell.ix hEq) (congrArg MicroSubCell.iy hEq))
      have hBiM : (Finset.univ : Finset (Fin m × Fin m)).biUnion
          (fun ij => st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) =
          st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂ := by
        rw [← Finset.inter_biUnion, biUnion_microSubCellPts_eq_cell]
      calc ∑ σ₂, _
          ≤ ∑ σ₂, ∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
              ((δ_Y * ε_Y * qSl B₃.cell / (n : ℝ)) *
                ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) +
                  egloScaleB n m * Real.log (n : ℝ)) +
               (δ_Y * (ρ_max / (n : ℝ)) * q3) *
                |(band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
                  egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) :=
            Finset.sum_le_sum fun σ₂ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun ij _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun w hw => hPtW ij w (Finset.mem_filter.mp hw).1))
        _ = ∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩, _ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ij _ => ?_
            rw [← Finset.sum_biUnion (hDisjSig _), hBiSig]
        _ = (δ_Y * ε_Y * qSl B₃.cell / (n : ℝ)) *
              ((∑ w ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂,
                (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ)) +
               ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) * (egloScaleB n m * Real.log (n : ℝ))) +
            (δ_Y * (ρ_max / (n : ℝ)) * q3) *
              (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
                |(band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
                  egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1; congr 1
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            congr 1
            · rw [← hBiM, Finset.sum_biUnion hDisjM]
            · have hC : (∑ ij : Fin m × Fin m, ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) =
                  ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := by
                rw [← hBiM, Finset.card_biUnion hDisjM]; push_cast; rfl
              rw [← Finset.sum_mul, hC]
        _ ≤ (δ_Y * ε_Y * qSl B₃.cell / (n : ℝ)) *
              ((128 + osc_W) * egloRScale n m * qSl c₂ +
               (((n : ℝ) ^ 2) * qSl c₂) * (egloScaleB n m * Real.log (n : ℝ))) +
            (δ_Y * (ρ_max / (n : ℝ)) * q3) * (osc_W * egloRScale n m * qSl c₂) := by
            have hScBNN : 0 ≤ egloScaleB n m * Real.log (n : ℝ) := mul_nonneg (egloScaleB_pos n m).le hLogNN
            have hC1NN : 0 ≤ δ_Y * ε_Y * qSl B₃.cell / (n : ℝ) := by have := (hQPos B₃.cell).le; positivity
            have hC2NN : 0 ≤ δ_Y * (ρ_max / (n : ℝ)) * q3 := by positivity
            exact add_le_add
              (mul_le_mul_of_nonneg_left (add_le_add hStat2 (mul_le_mul_of_nonneg_right hOpenC2 hScBNN)) hC1NN)
              (mul_le_mul_of_nonneg_left hOsc2 hC2NN)
        _ = (δ_Y * (egloSScale n m * qDen)) *
            (ε_Y * (129 + osc_W) + (ρ_max * osc_W) * band1SigProbStep M_dir n k B₃.cell σ₃) := by
            dsimp only [q3, qDen]; set b3 := band1SigProbStep M_dir n k B₃.cell σ₃
            unfold egloRScale egloSScale; field_simp [hnPos.ne']; ring
    rw [Finset.sum_comm]
    calc _ ≤ ∑ σ₃, (δ_Y * (egloSScale n m * qDen)) *
            (ε_Y * (129 + osc_W) + (ρ_max * osc_W) * band1SigProbStep M_dir n k B₃.cell σ₃) :=
          Finset.sum_le_sum fun σ₃ _ => hPer3 σ₃
      _ ≤ (δ_Y * (egloSScale n m * qDen)) * (card1D * (ε_Y * (129 + osc_W)) + ρ_max * osc_W) := by
          dsimp only [card1D]
          exact sum_single_const_add_mul_le (f := fun σ₃ => band1SigProbStep M_dir n k B₃.cell σ₃)
            (mul_nonneg hδY0 hScNN) (mul_nonneg hρMax0 hOscW0) (hSumBeta B₃.cell)
      _ = δ_Y * (card1D * ε_Y * (129 + osc_W) + ρ_max * osc_W) * egloSScale n m * qDen := by ring
  refine le_trans (Finset.sum_le_sum fun σ₂ _ => Finset.sum_le_sum fun σ₃ _ => abs_add_le _ _) ?_
  simp_rw [Finset.sum_add_distrib]
  linarith [hC3, hC2]

/-- **EXACT `δ_B3` CANCELLATION FOR `Ŝ_k` (`χ ≠ 1`)**:
    Cancels both coordinate-3 (`v ∈ B₃`) and coordinate-2 (`w ∈ C₂`) `δ_B3` sums between
    `egloSOpenWt (egloCharWeight D₀ a isIm)` and `egloTSHat`! -/
theorem egloSHat_deltaB3_cancel_le {n R0 M_dir RB2 D₀ m : ℕ} (hn : 0 < n) (hm : 0 < m) (hD₀ : 0 < D₀)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (deltaB3 : (Fin n × Fin n) → ℝ)
    {δ_Y ε_Y ρ_max osc_T3 osc_W : ℝ}
    (hδY0 : 0 ≤ δ_Y) (hεY0 : 0 ≤ ε_Y) (hρMax0 : 0 ≤ ρ_max) (hOscT30 : 0 ≤ osc_T3) (hOscW0 : 0 ≤ osc_W)
    (hρLe : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) n k c₁ ≤ ρ_max)
    (hDeltaB3 : ∀ u ∈ st.openSet,
      (u ∈ paperRefinedCellPts hn R0 M_dir c₂ ∨ u ∈ microSubCellPts hn R0 M_dir hm B₃) → |deltaB3 u| ≤ δ_Y)
    (hOpenB3 : ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ) ≤
      2 * egloScaleB n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpenC2 : ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) ≤
      ((n : ℝ) ^ 2) * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOpenWt2 : (∑ ij : Fin m × Fin m,
      egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (_hBTripLe : egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ ≤ 64 * egloRScale n m)
    (hStkS3 : ∀ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃, ∀ σ₂ : Band1StateSig R0,
      |(band3CollinearPairs RB2 v
          (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
          (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 v
          (paperRefinedCellPts hn R0 M_dir c₁)
          (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
          (band1SigProbStep M_dir n k c₂ σ₂ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)| ≤
      ε_Y * ((n : ℝ) * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hStkS2Res : ∀ w ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂,
      ∀ σ₃ : Band1StateSig R0, ∀ r : Fin D₀ × Fin D₀,
      |(band3CollinearPairs RB2 w
          (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
          (residueSubFinset D₀ (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) r) : ℝ) -
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 w
          (paperRefinedCellPts hn R0 M_dir c₁)
          (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r) : ℝ) *
          (band1SigProbStep M_dir n k B₃.cell σ₃ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)| ≤
      ε_Y * (((band3CollinearPairs RB2 w
          (paperRefinedCellPts hn R0 M_dir c₁)
          (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r) : ℝ) +
          egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOsc3 : ∀ v ∈ microSubCellPts hn R0 M_dir hm B₃,
      |(band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
        egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃| ≤ osc_T3 * (((n : ℝ) ^ 2) * Real.log (n : ℝ)))
    (hOsc2 : (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
      |(band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) -
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOsc2Hat : (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
      |(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
          band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) -
        egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOscSin2 : (∑ w ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂,
      |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
        band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false|) ≤
      osc_W * egloRScale n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) :
    let wt : (Fin n × Fin n) → ℝ := egloCharWeight D₀ a isIm
    let ρ1 : ℝ := unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)
    let qSl : PaperRefinedCell R0 → ℝ := fun c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
    let qDen := qSl c₂ * qSl B₃.cell
    let card1D : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      |((∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
            wt v * deltaB3 v *
              ((band3CollinearPairs RB2 v
                  (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
               ρ1 * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
                 (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))) +
        (∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
            deltaB3 w *
              (egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w -
               wt w * ρ1 * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                 (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))))|) ≤
      δ_Y * (card1D * ε_Y * (130 + ((D₀ : ℝ) ^ 2) + osc_W) + 2 * ρ_max * (osc_T3 + osc_W)) * egloSScale n m * qDen := by
  intro wt ρ1 qSl qDen card1D
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hwt : ∀ u : Fin n × Fin n, |wt u| ≤ 1 := egloCharWeight_abs_le_one D₀ a isIm
  have hwtAlt : ∀ u : Fin n × Fin n, |egloCharWeight D₀ a (!isIm) u| ≤ 1 := egloCharWeight_abs_le_one D₀ a (!isIm)
  have hQPos : ∀ c, 0 < qSl c := fun _ => Real.exp_pos _
  have hρ1NN : 0 ≤ ρ1 := div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ n k c₁) hnPos.le
  have hρ1Le : ρ1 ≤ ρ_max / (n : ℝ) := div_le_div_of_nonneg_right hρLe hnPos.le
  have hBeta0 : ∀ (c : PaperRefinedCell R0) (σ : Band1StateSig R0), 0 ≤ band1SigProbStep M_dir n k c σ :=
    fun c σ => (band1SigProbStep_bounds c σ).1
  have hSumBeta : ∀ (c : PaperRefinedCell R0), (∑ σ : Band1StateSig R0, band1SigProbStep M_dir n k c σ) ≤ 1 :=
    fun c => sum_band1SigProbStep_le_one c
  have hDisjSig : ∀ A : Finset (Fin n × Fin n),
      ((Finset.univ : Finset (Band1StateSig R0)) : Set (Band1StateSig R0)).PairwiseDisjoint
        (fun σ => stateLabeledOpenSet st A σ) := fun A x _ y _ hxy => by
    rw [Function.onFun, Finset.disjoint_left]; intro u hux huy
    exact hxy ((Finset.mem_filter.mp hux).2.symm.trans (Finset.mem_filter.mp huy).2)
  have hBiSig : ∀ A : Finset (Fin n × Fin n),
      (Finset.univ : Finset (Band1StateSig R0)).biUnion (fun σ => stateLabeledOpenSet st A σ) =
        st.openSet ∩ A := fun A => by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, stateLabeledOpenSet, Finset.mem_filter]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨siteStateSig st u, h, rfl⟩⟩
  have hScNN : 0 ≤ egloSScale n m * qDen := by
    dsimp only [qDen]; unfold egloSScale; have := egloScaleB_pos n m; have := hQPos c₂; have := hQPos B₃.cell; positivity
  have hCardRes : (Fintype.card (Fin D₀ × Fin D₀) : ℝ) = (D₀ : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, sq]
  -- Coord 3 bound (with `|wt v| ≤ 1`):
  have hC3 : (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      |∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
        wt v * deltaB3 v *
          ((band3CollinearPairs RB2 v
              (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
           ρ1 * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
             (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))|) ≤
      δ_Y * (2 * card1D * ε_Y + 2 * ρ_max * osc_T3) * egloSScale n m * qDen := by
    have hPer2 : ∀ σ₂ : Band1StateSig R0,
        (∑ σ₃ : Band1StateSig R0,
          |∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
            wt v * deltaB3 v *
              ((band3CollinearPairs RB2 v
                  (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                  (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
               ρ1 * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
                 (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))|) ≤
        (δ_Y * (2 * egloSScale n m * qDen)) * (ε_Y + (ρ_max * osc_T3) * band1SigProbStep M_dir n k c₂ σ₂) := by
      intro σ₂
      have hPt : ∀ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
          |wt v * deltaB3 v *
            ((band3CollinearPairs RB2 v
                (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
             ρ1 * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
               (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))| ≤
          δ_Y * (ε_Y + (ρ_max * osc_T3) * band1SigProbStep M_dir n k c₂ σ₂) *
            ((n : ℝ) * Real.log (n : ℝ) * qSl c₂) := by
        intro v hv
        have hvO : v ∈ st.openSet := (Finset.mem_inter.mp hv).1
        have hvB3 : v ∈ microSubCellPts hn R0 M_dir hm B₃ := (Finset.mem_inter.mp hv).2
        rw [abs_mul, abs_mul]
        have hWtDB : |wt v| * |deltaB3 v| ≤ δ_Y := by
          calc |wt v| * |deltaB3 v| ≤ 1 * δ_Y := mul_le_mul (hwt v) (hDeltaB3 v hvO (Or.inr hvB3)) (abs_nonneg _) zero_le_one
            _ = δ_Y := one_mul _
        have hS := hStkS3 v hv σ₂
        have hO := hOsc3 v hvB3
        have hSplit := abs_sub_le
          (band3CollinearPairs RB2 v (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
            (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)
          (ρ1 * (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
            (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))
          (ρ1 * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂))
        have hNN : 0 ≤ ρ1 * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) :=
          mul_nonneg hρ1NN (mul_nonneg (hBeta0 c₂ σ₂) (hQPos c₂).le)
        have hOscMul : |ρ1 * (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
              (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂) -
            ρ1 * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂)| ≤
            (ρ_max * osc_T3) * band1SigProbStep M_dir n k c₂ σ₂ * ((n : ℝ) * Real.log (n : ℝ) * qSl c₂) := by
          set b2 := band1SigProbStep M_dir n k c₂ σ₂
          rw [show ρ1 * (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
                (b2 * qSl c₂) - ρ1 * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b2 * qSl c₂) =
              ((band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
                egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * (ρ1 * (b2 * qSl c₂)) by ring,
            abs_mul, abs_of_nonneg hNN]
          calc _ ≤ (osc_T3 * (((n : ℝ) ^ 2) * Real.log (n : ℝ))) * (ρ1 * (b2 * qSl c₂)) :=
                mul_le_mul_of_nonneg_right hO hNN
            _ ≤ (osc_T3 * (((n : ℝ) ^ 2) * Real.log (n : ℝ))) * ((ρ_max / (n : ℝ)) * (b2 * qSl c₂)) := by
                have hb2NN : 0 ≤ b2 * qSl c₂ := mul_nonneg (hBeta0 c₂ σ₂) (hQPos c₂).le
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ1Le hb2NN) (by positivity)
            _ = (ρ_max * osc_T3) * b2 * ((n : ℝ) * Real.log (n : ℝ) * qSl c₂) := by field_simp [hnPos.ne']
        have hDiff : |(band3CollinearPairs RB2 v (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
            ρ1 * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (band1SigProbStep M_dir n k c₂ σ₂ * qSl c₂)| ≤
            (ε_Y + (ρ_max * osc_T3) * band1SigProbStep M_dir n k c₂ σ₂) * ((n : ℝ) * Real.log (n : ℝ) * qSl c₂) := by
          set b2 := band1SigProbStep M_dir n k c₂ σ₂
          linarith [hSplit, hS, hOscMul, show (ε_Y + (ρ_max * osc_T3) * b2) * ((n : ℝ) * Real.log (n : ℝ) * qSl c₂) =
            ε_Y * ((n : ℝ) * Real.log (n : ℝ)) * qSl c₂ +
            (ρ_max * osc_T3) * b2 * ((n : ℝ) * Real.log (n : ℝ) * qSl c₂) by ring]
        exact le_trans (mul_le_mul hWtDB hDiff (abs_nonneg _) hδY0) (le_of_eq (by ring))
      calc ∑ σ₃, _
          ≤ ∑ σ₃, ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
              (δ_Y * (ε_Y + (ρ_max * osc_T3) * band1SigProbStep M_dir n k c₂ σ₂) *
                ((n : ℝ) * Real.log (n : ℝ) * qSl c₂)) :=
            Finset.sum_le_sum fun σ₃ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun v hv => hPt v (Finset.mem_filter.mp hv).1)
        _ = ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ) *
            (δ_Y * (ε_Y + (ρ_max * osc_T3) * band1SigProbStep M_dir n k c₂ σ₂) *
              ((n : ℝ) * Real.log (n : ℝ) * qSl c₂)) := by
            rw [← Finset.sum_biUnion (hDisjSig _), hBiSig, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * egloScaleB n m * qSl B₃.cell) *
            (δ_Y * (ε_Y + (ρ_max * osc_T3) * band1SigProbStep M_dir n k c₂ σ₂) *
              ((n : ℝ) * Real.log (n : ℝ) * qSl c₂)) := by
            refine mul_le_mul_of_nonneg_right hOpenB3 ?_
            have := hBeta0 c₂ σ₂; have := (hQPos c₂).le; positivity
        _ = (δ_Y * (2 * egloSScale n m * qDen)) * (ε_Y + (ρ_max * osc_T3) * band1SigProbStep M_dir n k c₂ σ₂) := by
            set b2 := band1SigProbStep M_dir n k c₂ σ₂; dsimp only [qDen]; unfold egloSScale; ring
    calc ∑ σ₂, ∑ σ₃, _
        ≤ ∑ σ₂, (δ_Y * (2 * egloSScale n m * qDen)) * (ε_Y + (ρ_max * osc_T3) * band1SigProbStep M_dir n k c₂ σ₂) :=
          Finset.sum_le_sum fun σ₂ _ => hPer2 σ₂
      _ ≤ (δ_Y * (2 * egloSScale n m * qDen)) * (card1D * ε_Y + ρ_max * osc_T3) := by
          have hA0 : 0 ≤ δ_Y * (2 * egloSScale n m * qDen) := by
            have hEqA : δ_Y * (2 * egloSScale n m * qDen) = 2 * (δ_Y * (egloSScale n m * qDen)) := by ring
            linarith [mul_nonneg hδY0 hScNN]
          dsimp only [card1D]
          exact sum_single_const_add_mul_le (f := fun σ₂ => band1SigProbStep M_dir n k c₂ σ₂)
            hA0 (mul_nonneg hρMax0 hOscT30) (hSumBeta c₂)
      _ = δ_Y * (2 * card1D * ε_Y + 2 * ρ_max * osc_T3) * egloSScale n m * qDen := by ring
  -- Coord 2 bound via `egloCharWeight_weighted_sum_right` + `sum_egloCharWeight_band3CollinearPairs_singleton_right`:
  have hStat2 := sum_open_band3Pairs_c2_le hn hm C0 uMax eta1 k st c₁ c₂ B₃ hOpenWt2 hOsc2
  have hC2 : (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      |∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
        deltaB3 w *
          (egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w -
           wt w * ρ1 * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
             (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))|) ≤
      δ_Y * (card1D * ε_Y * (128 + ((D₀ : ℝ) ^ 2) + osc_W) + 2 * ρ_max * osc_W) * egloSScale n m * qDen := by
    have hPer3 : ∀ σ₃ : Band1StateSig R0,
        (∑ σ₂ : Band1StateSig R0,
          |∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
            deltaB3 w *
              (egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w -
               wt w * ρ1 * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                 (band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell))|) ≤
        (δ_Y * (egloSScale n m * qDen)) *
          (ε_Y * (128 + ((D₀ : ℝ) ^ 2) + osc_W) +
            (2 * ρ_max * osc_W) * band1SigProbStep M_dir n k B₃.cell σ₃) := by
      intro σ₃
      set q3 : ℝ := band1SigProbStep M_dir n k B₃.cell σ₃ * qSl B₃.cell
      have hq3NN : 0 ≤ q3 := mul_nonneg (hBeta0 B₃.cell σ₃) (hQPos B₃.cell).le
      have hPtW : ∀ ij : Fin m × Fin m, ∀ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
          |deltaB3 w *
            (egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w -
             wt w * ρ1 * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * q3)| ≤
          (δ_Y * ε_Y * qSl B₃.cell / (n : ℝ)) *
            ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) +
              ((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ))) +
          (δ_Y * (ρ_max / (n : ℝ)) * q3) *
            (|(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) -
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| +
             |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false|) := by
        intro ij w hw
        have hwO : w ∈ st.openSet := (Finset.mem_inter.mp hw).1
        have hwC : w ∈ paperRefinedCellPts hn R0 M_dir c₂ := microSubCellPts_subset_cell hn R0 M_dir hm _ (Finset.mem_inter.mp hw).2
        have hDB := hDeltaB3 w hwO (Or.inl hwC)
        let Wstat := ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
          wt v * (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} : ℝ)
        have hResDiff : |egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w - ρ1 * Wstat * q3| ≤
            ε_Y * (((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) +
              ((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ))) / (n : ℝ)) * qSl B₃.cell := by
          have hL : egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w =
              ∑ r : Fin D₀ × Fin D₀, egloCharResidueVal D₀ a isIm r *
                (band3CollinearPairs RB2 w (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                  (residueSubFinset D₀ (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) r) : ℝ) :=
            egloCharWeight_weighted_sum_right hD₀ a isIm _ _ w
          have hR : ρ1 * Wstat * q3 =
              ∑ r : Fin D₀ × Fin D₀, egloCharResidueVal D₀ a isIm r *
                (ρ1 * (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁)
                  (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r) : ℝ) * q3) := by
            dsimp only [Wstat]
            rw [egloCharWeight_weighted_sum_right hD₀ a isIm _ _ w, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ => by ring
          rw [hL, hR, ← Finset.sum_sub_distrib]
          calc |∑ r : Fin D₀ × Fin D₀, _|
              ≤ ∑ r : Fin D₀ × Fin D₀, |egloCharResidueVal D₀ a isIm r *
                  ((band3CollinearPairs RB2 w (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                      (residueSubFinset D₀ (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) r) : ℝ) -
                   ρ1 * (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁)
                      (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r) : ℝ) * q3)| := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r _ => le_of_eq (congrArg abs (by ring)))
            _ ≤ ∑ r : Fin D₀ × Fin D₀,
                  (ε_Y * (((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁)
                      (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r) : ℝ) +
                    egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ)) * qSl B₃.cell) := by
                refine Finset.sum_le_sum fun r _ => ?_
                rw [abs_mul]
                have hR0 := hStkS2Res w (Finset.mem_inter.mpr ⟨hwO, hwC⟩) σ₃ r
                exact le_trans (mul_le_mul (abs_egloCharResidueVal_le_one D₀ a isIm r) hR0 (abs_nonneg _) zero_le_one)
                  (by rw [one_mul])
            _ = ε_Y * (((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) +
                  ((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ))) / (n : ℝ)) * qSl B₃.cell := by
                have hPull : ∀ r : Fin D₀ × Fin D₀,
                    ε_Y * (((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁)
                      (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r) : ℝ) +
                    egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ)) * qSl B₃.cell =
                    (ε_Y * qSl B₃.cell / (n : ℝ)) *
                      ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁)
                        (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r) : ℝ) +
                       egloScaleB n m * Real.log (n : ℝ)) := fun _ => by ring
                simp_rw [hPull, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  nsmul_eq_mul, hCardRes, sum_band3CollinearPairs_residue_right hD₀]
                ring
        have hShiftDiff : |Wstat - wt w * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| ≤
            |(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) -
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| +
            |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false| := by
          have hSh := sum_egloCharWeight_band3CollinearPairs_singleton_right (RB2 := RB2) a isIm
            (microSubCellPts hn R0 M_dir hm B₃) (paperRefinedCellPts hn R0 M_dir c₁) w
          have hEq : Wstat - wt w * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ =
              wt w * ((∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                  band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) -
                egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) +
              ((if isIm then (1 : ℝ) else -1) * egloCharWeight D₀ a (!isIm) w) *
                (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                  band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) := by
            dsimp only [Wstat]; rw [hSh]; ring
          rw [hEq]
          refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
          · rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_right (hwt w) (abs_nonneg _)) (by rw [one_mul])
          · rw [abs_mul, abs_mul]
            have hSgn : |(if isIm then (1 : ℝ) else -1)| = 1 := by cases isIm <;> norm_num
            rw [hSgn, one_mul]
            exact le_trans (mul_le_mul_of_nonneg_right (hwtAlt w) (abs_nonneg _)) (by rw [one_mul])
        have hTotDiff : |egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w -
              wt w * ρ1 * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * q3| ≤
            ε_Y * (((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) +
              ((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ))) / (n : ℝ)) * qSl B₃.cell +
            ((ρ_max / (n : ℝ)) * q3) *
              (|(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                  band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) -
                egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| +
               |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                  band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false|) := by
          have hSplit := abs_sub_le
            (egloCoord2PlacedWt hn R0 M_dir RB2 hm wt st c₁ B₃ σ₃ w) (ρ1 * Wstat * q3)
            (wt w * ρ1 * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * q3)
          have hR2 : |ρ1 * Wstat * q3 - wt w * ρ1 * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * q3| ≤
              ((ρ_max / (n : ℝ)) * q3) *
                (|(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                    band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) -
                  egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| +
                 |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                    band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false|) := by
            rw [show ρ1 * Wstat * q3 - wt w * ρ1 * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * q3 =
                (ρ1 * q3) * (Wstat - wt w * egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) by ring,
              abs_mul, abs_of_nonneg (mul_nonneg hρ1NN hq3NN)]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hρ1Le hq3NN) hShiftDiff (abs_nonneg _) (by positivity)
          linarith
        rw [abs_mul]
        exact le_trans (mul_le_mul hDB hTotDiff (abs_nonneg _) hδY0) (le_of_eq (by ring))
      have hDisjM : ((Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).PairwiseDisjoint
          (fun ij => st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) := fun a _ b _ hab => by
        refine Finset.disjoint_of_subset_right Finset.inter_subset_right (Finset.disjoint_of_subset_left Finset.inter_subset_right ?_)
        apply microSubCellPts_disjoint hn R0 M_dir hm; intro hEq
        exact hab (Prod.ext (congrArg MicroSubCell.ix hEq) (congrArg MicroSubCell.iy hEq))
      have hBiM : (Finset.univ : Finset (Fin m × Fin m)).biUnion
          (fun ij => st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) =
          st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂ := by
        rw [← Finset.inter_biUnion, biUnion_microSubCellPts_eq_cell]
      calc ∑ σ₂, _
          ≤ ∑ σ₂, ∑ ij : Fin m × Fin m, ∑ w ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂,
              ((δ_Y * ε_Y * qSl B₃.cell / (n : ℝ)) *
                ((band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ) +
                  ((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ))) +
               (δ_Y * (ρ_max / (n : ℝ)) * q3) *
                (|(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                    band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) -
                  egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| +
                 |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                    band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false|)) :=
            Finset.sum_le_sum fun σ₂ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun ij _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun w hw => hPtW ij w (Finset.mem_filter.mp hw).1))
        _ = ∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩, _ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ij _ => ?_
            rw [← Finset.sum_biUnion (hDisjSig _), hBiSig]
        _ = (δ_Y * ε_Y * qSl B₃.cell / (n : ℝ)) *
              ((∑ w ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂,
                (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ)) +
               ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) * (((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ)))) +
            (δ_Y * (ρ_max / (n : ℝ)) * q3) *
              ((∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
                  |(∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                      band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false) -
                    egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) +
               (∑ w ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂,
                  |∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
                      band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} false|)) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            · congr 1
              simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
              congr 1
              · rw [← hBiM, Finset.sum_biUnion hDisjM]
              · have hC : (∑ ij : Fin m × Fin m, ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) =
                    ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := by
                  rw [← hBiM, Finset.card_biUnion hDisjM]; push_cast; rfl
                rw [← Finset.sum_mul, hC]
            · congr 1
              simp_rw [Finset.sum_add_distrib]
              congr 1
              rw [← hBiM, Finset.sum_biUnion hDisjM]
        _ ≤ (δ_Y * ε_Y * qSl B₃.cell / (n : ℝ)) *
              ((128 + osc_W) * egloRScale n m * qSl c₂ +
               (((n : ℝ) ^ 2) * qSl c₂) * (((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ)))) +
            (δ_Y * (ρ_max / (n : ℝ)) * q3) * (osc_W * egloRScale n m * qSl c₂ + osc_W * egloRScale n m * qSl c₂) := by
            have hScBNN : 0 ≤ ((D₀ : ℝ) ^ 2) * (egloScaleB n m * Real.log (n : ℝ)) :=
              mul_nonneg (sq_nonneg _) (mul_nonneg (egloScaleB_pos n m).le hLogNN)
            have hC1NN : 0 ≤ δ_Y * ε_Y * qSl B₃.cell / (n : ℝ) := by have := (hQPos B₃.cell).le; positivity
            have hC2NN : 0 ≤ δ_Y * (ρ_max / (n : ℝ)) * q3 := by positivity
            exact add_le_add
              (mul_le_mul_of_nonneg_left (add_le_add hStat2 (mul_le_mul_of_nonneg_right hOpenC2 hScBNN)) hC1NN)
              (mul_le_mul_of_nonneg_left (add_le_add hOsc2Hat hOscSin2) hC2NN)
        _ = (δ_Y * (egloSScale n m * qDen)) *
            (ε_Y * (128 + ((D₀ : ℝ) ^ 2) + osc_W) +
              (2 * ρ_max * osc_W) * band1SigProbStep M_dir n k B₃.cell σ₃) := by
            dsimp only [q3, qDen]; set b3 := band1SigProbStep M_dir n k B₃.cell σ₃
            unfold egloRScale egloSScale; field_simp [hnPos.ne']; ring
    rw [Finset.sum_comm]
    calc _ ≤ ∑ σ₃, (δ_Y * (egloSScale n m * qDen)) *
            (ε_Y * (128 + ((D₀ : ℝ) ^ 2) + osc_W) +
              (2 * ρ_max * osc_W) * band1SigProbStep M_dir n k B₃.cell σ₃) :=
          Finset.sum_le_sum fun σ₃ _ => hPer3 σ₃
      _ ≤ (δ_Y * (egloSScale n m * qDen)) * (card1D * (ε_Y * (128 + ((D₀ : ℝ) ^ 2) + osc_W)) + 2 * ρ_max * osc_W) := by
          dsimp only [card1D]
          exact sum_single_const_add_mul_le (f := fun σ₃ => band1SigProbStep M_dir n k B₃.cell σ₃)
            (mul_nonneg hδY0 hScNN) (by positivity) (hSumBeta B₃.cell)
      _ = δ_Y * (card1D * ε_Y * (128 + ((D₀ : ℝ) ^ 2) + osc_W) + 2 * ρ_max * osc_W) * egloSScale n m * qDen := by ring
  refine le_trans (Finset.sum_le_sum fun σ₂ _ => Finset.sum_le_sum fun σ₃ _ => abs_add_le _ _) ?_
  simp_rw [Finset.sum_add_distrib]
  linarith [hC3, hC2]

/-! ### 5. Exact Creation Cancellations for `S_k` and `Ŝ_k` (Sliver-Safe `intSq + bdySq` Bound!) -/

/-- Universal sliver-free upper bound on `egloT3` (even if `|B₃| = 1`!):
    `0 ≤ egloT3 c₁ c₂ B₃ ≤ 12 * n² * (1 + ln n)`. -/
lemma egloT3_bounds {n R0 M_dir RB2 m : ℕ} (hn2 : 2 ≤ n) (hRB2 : 1 ≤ RB2) (hm : 0 < m)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    0 ≤ egloT3 (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ ∧
    egloT3 (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ 12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) := by
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  unfold egloT3; dsimp only
  split_ifs with h0
  · exact ⟨le_rfl, by positivity⟩
  · have hPos : 0 < ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
    refine ⟨div_nonneg (egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃) hPos.le, ?_⟩
    rw [div_le_iff₀ hPos]
    unfold egloBTrip
    calc ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
        ≤ ∑ _v ∈ microSubCellPts hn R0 M_dir hm B₃, (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hMono : band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) ≤
              band3CollinearPairs RB2 v Finset.univ Finset.univ := by
            unfold band3CollinearPairs
            exact Finset.card_le_card (Finset.filter_subset_filter _
              (Finset.product_subset_product (Finset.subset_univ _) (Finset.subset_univ _)))
          have hUnivEq : (Finset.univ : Finset (Fin n × Fin n)) =
              Finset.univ.filter fun pt : Fin n × Fin n => 0 ≤ pt.1.1 ∧ pt.1.1 < 0 + n ∧ 0 ≤ pt.2.1 ∧ pt.2.1 < 0 + n := by
            ext pt; simp [pt.1.2, pt.2.2]
          have hBoxU := band3CollinearPairs_box_univ_le hn2 hRB2 hn 0 0 v
          rw [← hUnivEq] at hBoxU
          have hDivLe : (n : ℝ) / (RB2 : ℝ) ≤ (n : ℝ) := div_le_self hnPos.le (by exact_mod_cast hRB2)
          have hSqLe : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) := by
            have h1 : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
              sq_le_sq' (by linarith [div_nonneg hnPos.le (Nat.cast_nonneg (α := ℝ) RB2)]) hDivLe
            nlinarith [sq_nonneg (n : ℝ)]
          have hMonoR : (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
              (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) ≤ (band3CollinearPairs RB2 v Finset.univ Finset.univ : ℝ) := by
            exact_mod_cast hMono
          linarith
      _ = 12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Uniform sliver-free single-micro-cell bound on `egloT2` (exact corollary of `sum_egloT1_le_box_bound`!). -/
lemma egloT2_le_box_bound {n R0 M_dir RB2 m : ℕ} (hn2 : 2 ≤ n) (hRB2 : 1 ≤ RB2) (hm : 0 < m)
    (c₁ : PaperRefinedCell R0) (B₂ B₃ : MicroSubCell R0 m) :
    egloT2 (by omega : 0 < n) R0 M_dir RB2 hm c₁ B₂ B₃ ≤
      8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 := by
  have hEq : egloT2 (by omega : 0 < n) R0 M_dir RB2 hm c₁ B₂ B₃ =
      ∑ c ∈ ({c₁} : Finset (PaperRefinedCell R0)), egloT1 (by omega : 0 < n) R0 M_dir RB2 hm B₂ c B₃ := by
    rw [Finset.sum_singleton]; unfold egloT2 egloT1; dsimp only; split_ifs
    · rfl
    · congr 1; exact Finset.sum_congr rfl fun v _ => by rw [band3CollinearPairs_symm]
  rw [hEq]
  exact sum_egloT1_le_box_bound hn2 R0 M_dir RB2 hRB2 hm {c₁} B₂ B₃

lemma abs_egloT2Hat_le_egloT2 {n R0 M_dir RB2 D₀ m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : NonTrivCharIdx D₀) (isIm : Bool) (c₁ : PaperRefinedCell R0) (B₂ B₃ : MicroSubCell R0 m) :
    |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ B₂ B₃| ≤ egloT2 hn R0 M_dir RB2 hm c₁ B₂ B₃ := by
  unfold egloT2Hat egloT2; dsimp only; split_ifs with h0
  · rw [abs_zero]
  · have hPos : 0 < ((microSubCellPts hn R0 M_dir hm B₂).card : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
    rw [abs_div, abs_of_pos hPos]
    exact div_le_div_of_nonneg_right
      (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v _ => abs_band3CollinearPairsCos_le D₀ a RB2 v _ _ false))
      hPos.le

/-- **SLIVER-FREE `intSq + bdySq` BOUND ON `egloScaleB n m * ∑ ij, egloT2(c₁, B₂(ij), B₃)`**:
    Avoids ALL `m²` sliver blow-up by splitting `nonEmptySq` of `c₂` into interior squares (`|B₂| ≥ (n/m)²`)
    and `≤ K_bdy * m` boundary squares (`card_bdySq_in_cell_le`)! -/
theorem egloScaleB_sum_egloT2_le {n R0 M_dir RB2 m : ℕ} (hn2 : 2 ≤ n) (hM : 0 < M_dir)
    (hRB2 : 1 ≤ RB2) (hm : 0 < m) (hScaleRatio : egloScaleB n m ≤ 2 * (((n / m) ^ 2 : ℕ) : ℝ))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    let hn : 0 < n := by omega
    let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)
    egloScaleB n m * (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ≤
      2 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ +
      egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) *
        (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2)) := by
  intro hn K_bdy
  let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
    (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty
  let intSq := nonEmptySq.filter fun ij => microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c₂
  let bdySq := nonEmptySq.filter fun ij => ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c₂)
  have hDropEmpty : (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) =
      ∑ ij ∈ nonEmptySq, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun ij _ hNot => ?_
    have hEmp : microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp fun hNe => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNe⟩)
    unfold egloT2; simp [hEmp]
  rw [hDropEmpty, ← Finset.sum_filter_add_sum_filter_not nonEmptySq
      (fun ij => microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c₂), mul_add]
  refine add_le_add ?_ ?_
  · rw [Finset.mul_sum]
    have hEachInt : ∀ ij ∈ intSq,
        egloScaleB n m * egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ ≤
        2 * ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
          (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
            (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ) := by
      intro ij hij
      have hSubC2 := (Finset.mem_filter.mp hij).2
      have hEqSq : microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ = microSquarePts hn hm ij.1 ij.2 := by
        ext pt; simp only [mem_microSubCellPts_iff, microSquarePts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨hSubC2 (Finset.mem_filter.mpr ⟨Finset.mem_univ pt, h⟩), h⟩⟩
      have hCardGe : (((n / m) ^ 2 : ℕ) : ℝ) ≤ ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := by
        rw [hEqSq]; exact_mod_cast (microSquarePts_card_bounds hn hm ij.1 ij.2).1
      have hCardPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hij).1).2.card_pos
      have hRatio : egloScaleB n m / ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hCardPos]; linarith
      unfold egloT2; rw [if_neg hCardPos.ne']
      calc egloScaleB n m * ((∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, _) / _)
          = (egloScaleB n m / _) * (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, _) := by ring
        _ ≤ 2 * (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, _) :=
            mul_le_mul_of_nonneg_right hRatio (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    calc _ ≤ ∑ ij ∈ intSq, 2 * ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
              (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ) := Finset.sum_le_sum hEachInt
      _ ≤ ∑ ij : Fin m × Fin m, 2 * ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
              (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
      _ = 2 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
          rw [← Finset.mul_sum, Finset.sum_comm]; unfold egloBTrip
          refine congrArg (2 * ·) (Finset.sum_congr rfl fun v _ => ?_)
          have hDisj : ((Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).PairwiseDisjoint
              (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) := fun a _ b _ hNe =>
            microSubCellPts_disjoint hn R0 M_dir hm fun h => hNe (Prod.ext (congrArg MicroSubCell.ix h) (congrArg MicroSubCell.iy h))
          have hBi := band3CollinearPairs_biUnion RB2 v
            ({0} : Finset (Fin 1)) (fun _ => paperRefinedCellPts hn R0 M_dir c₁) (by simp)
            (Finset.univ : Finset (Fin m × Fin m)) (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) hDisj
          rw [biUnion_microSubCellPts_eq_cell hn R0 M_dir hm c₂, Finset.singleton_biUnion] at hBi
          simpa only [Finset.sum_singleton] using hBi.symm
  · refine mul_le_mul_of_nonneg_left ?_ (egloScaleB_pos n m).le
    have hBdyCard : (bdySq.card : ℝ) ≤ (K_bdy : ℝ) * (m : ℝ) := by
      exact_mod_cast card_bdySq_in_cell_le hn R0 hM hm c₂
    have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    calc ∑ ij ∈ bdySq, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃
        ≤ ∑ _ij ∈ bdySq, (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun ij _ => egloT2_le_box_bound hn2 hRB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃
      _ = (bdySq.card : ℝ) * (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K_bdy : ℝ) * (m : ℝ) * (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hBdyCard (by positivity)

/-- **EXACT CREATION CANCELLATION FOR `S_k` (`χ = 1`)**:
    Cancels `(1 / qDen2(k+1)) * pickC1 * ∑ σ₁, egloTR(k, st)` against the creation increment of
    `egloTSClean / qDen2`, with ZERO sliver blow-up! -/
theorem egloS_creation_cancel_le {n N k R0 M_dir RB2 m : ℕ} (hn2 : 2 ≤ n) (hM : 0 < M_dir)
    (hRB2 : 1 ≤ RB2) (hm : 0 < m) (hk : k < N)
    (C0 uMax eta1 : ℝ)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    {M_wh M_F M_T2 Δ_pick ε_ratio : ℝ}
    (hMwh0 : 0 ≤ M_wh) (hMF0 : 0 ≤ M_F) (hMT20 : 0 ≤ M_T2) (hΔp0 : 0 ≤ Δ_pick) (hεR0 : 0 ≤ ε_ratio)
    (hQ1Ne : c₁ ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k →
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁).card ≠ 0)
    (hWhStepLe :
      |egloWhRho (N := N) (by omega : 0 < n) R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
          (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ -
       egloWhRho (N := N) (by omega : 0 < n) R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
          (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃| ≤ M_wh)
    (hRatioDiff :
      let hn : 0 < n := by omega
      let qSl := fun t c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
      let qDen := fun t => qSl t c₂ * qSl t B₃.cell
      (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
        |(qDen k / qDen (k + 1)) * (band1SigProbStep M_dir n k c₂ σ₂ * band1SigProbStep M_dir n k B₃.cell σ₃) -
         band1SigProbStep M_dir n (k + 1) c₂ σ₂ * band1SigProbStep M_dir n (k + 1) B₃.cell σ₃|) ≤ ε_ratio)
    (hPickMatch :
      let hn : 0 < n := by omega
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let qSl := fun t c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
      let qDen := fun t => qSl t c₂ * qSl t B₃.cell
      let pickC1 : ℝ := if c₁ ∈ spec.A_cur k then spec.pCell k c₁ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) else 0
      let qHat1 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁
      let u1 := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n k) c₁
      (paperRefinedCellPts hn R0 M_dir c₁).card ≠ 0 →
      |(qDen k / qDen (k + 1)) * (pickC1 * qHat1) - u1 / ((n : ℝ) ^ 2)| ≤ Δ_pick)
    (hDQ3Le :
      let hn : 0 < n := by omega
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let qSl3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell
      (∑ σ₃ : Band1StateSig R0, |egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st B₃ σ₃| / qSl3) ≤ M_F)
    (hDQ2Le :
      let hn : 0 < n := by omega
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂
      ∀ ij : Fin m × Fin m,
        (∑ σ₂ : Band1StateSig R0, |egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂| / qSl2) ≤ M_F)
    (hT2SumLe : (∑ ij : Fin m × Fin m, egloT2 (by omega : 0 < n) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ≤ M_T2) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₂ * qSl t B₃.cell
    let pickC1 : ℝ := if c₁ ∈ spec.A_cur k then spec.pCell k c₁ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) else 0
    let Δwh : ℝ :=
      egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
          (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ -
      egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
          (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃
    let u1 : ℝ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₁
    (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      |(1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
            egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃) -
        (Δwh * (band1SigProbStep M_dir n (k + 1) c₂ σ₂ * band1SigProbStep M_dir n (k + 1) B₃.cell σ₃) +
         (u1 / ((n : ℝ) ^ 2)) *
           (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
              (egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st B₃ σ₃ / qSl k B₃.cell) *
              band1SigProbStep M_dir n k c₂ σ₂ +
            (∑ ij : Fin m × Fin m,
              egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂ / qSl k c₂)) *
              band1SigProbStep M_dir n k B₃.cell σ₃))|) ≤
      M_wh * ε_ratio + Δ_pick * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + M_T2) * M_F := by
  intro hn spec st qSl qDen pickC1 Δwh u1
  have hQPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
  have hQDenPos : ∀ t, 0 < qDen t := fun t => mul_pos (hQPos t c₂) (hQPos t B₃.cell)
  have hBeta0 : ∀ (c : PaperRefinedCell R0) (σ : Band1StateSig R0), 0 ≤ band1SigProbStep M_dir n k c σ :=
    fun c σ => (band1SigProbStep_bounds c σ).1
  have hSumBeta : ∀ (c : PaperRefinedCell R0), (∑ σ : Band1StateSig R0, band1SigProbStep M_dir n k c σ) ≤ 1 :=
    fun c => sum_band1SigProbStep_le_one c
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  by_cases hC1Emp : (paperRefinedCellPts hn R0 M_dir c₁).card = 0
  · -- Empty cell `c₁`: `egloBTrip = 0`, `egloT3 = 0`, `egloT2 = 0`, `egloT1 = 0`, `Δwh = 0`, `egloTR = 0`!
    have hEmp : paperRefinedCellPts hn R0 M_dir c₁ = ∅ := Finset.card_eq_zero.mp hC1Emp
    have hB0 : egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ = 0 := by
      unfold egloBTrip; refine Finset.sum_eq_zero fun v _ => by unfold band3CollinearPairs; rw [hEmp, Finset.empty_product]; simp
    have hT30 : egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ = 0 := by unfold egloT3; rw [hB0]; simp
    have hT20 : ∀ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ = 0 := fun ij => by
      unfold egloT2; dsimp only; split_ifs
      · rfl
      · rw [Finset.sum_eq_zero fun v _ => by unfold band3CollinearPairs; rw [hEmp, Finset.empty_product]; simp, zero_div]
    have hT10 : ∀ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ = 0 := fun ij => by
      have hSubEmp : microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩ = ∅ :=
        Finset.subset_empty.mp (hEmp ▸ microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩)
      unfold egloT1; simp [hSubEmp]
    have hΔwh0 : Δwh = 0 := by
      have hSub := egloWhRho_step_sub (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 hk ω c₁ c₂ B₃
      dsimp only at hSub
      dsimp only [Δwh]; rw [hSub]
      split_ifs <;> simp [hB0, hT10]
    have hTR0 : ∀ σ₁ σ₂ σ₃, egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ = 0 := fun σ₁ σ₂ σ₃ => by
      unfold egloTR; simp [hB0, hT30, hT20, hT10]
    simp only [hTR0, hΔwh0, hT30, hT20, Finset.sum_const_zero, mul_zero, zero_mul, add_zero, sub_self, abs_zero]
    positivity
  · have hPickMatch' := hPickMatch hC1Emp
    have hWhEq : Δwh = pickC1 * (egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ *
          concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁ +
        ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₁, ij.1, ij.2⟩) := by
      have hSub := egloWhRho_step_sub (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 hk ω c₁ c₂ B₃
      dsimp only at hSub
      dsimp only [Δwh, pickC1]; rw [hSub]
      by_cases hA : c₁ ∈ spec.A_cur k
      · have hNeR : ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (hQ1Ne hA)
        dsimp only [spec, st] at hA hNeR ⊢
        rw [if_pos hA, if_pos hA, if_neg hNeR]
      · dsimp only [spec, st] at hA ⊢
        rw [if_neg hA, if_neg hA, zero_mul]
    set qHat1 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁
    let F : Band1StateSig R0 → Band1StateSig R0 → ℝ := fun σ₂ σ₃ =>
      egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
        (egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st B₃ σ₃ / qSl k B₃.cell) *
        band1SigProbStep M_dir n k c₂ σ₂ +
      (∑ ij : Fin m × Fin m,
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          (egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂ / qSl k c₂)) *
        band1SigProbStep M_dir n k B₃.cell σ₃
    have hTermEq : ∀ σ₂ σ₃ : Band1StateSig R0,
        (1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
            egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃) -
          (Δwh * (band1SigProbStep M_dir n (k + 1) c₂ σ₂ * band1SigProbStep M_dir n (k + 1) B₃.cell σ₃) +
           (u1 / ((n : ℝ) ^ 2)) * F σ₂ σ₃) =
        Δwh * ((qDen k / qDen (k + 1)) * (band1SigProbStep M_dir n k c₂ σ₂ * band1SigProbStep M_dir n k B₃.cell σ₃) -
          band1SigProbStep M_dir n (k + 1) c₂ σ₂ * band1SigProbStep M_dir n (k + 1) B₃.cell σ₃) +
        ((qDen k / qDen (k + 1)) * (pickC1 * qHat1) - u1 / ((n : ℝ) ^ 2)) * F σ₂ σ₃ := by
      intro σ₂ σ₃
      rw [sum_egloTR_over_sig1_eq]
      set S1 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * qHat1 +
        ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₁, ij.1, ij.2⟩
      set b2k := band1SigProbStep M_dir n k c₂ σ₂
      set b3k := band1SigProbStep M_dir n k B₃.cell σ₃
      set b2n := band1SigProbStep M_dir n (k + 1) c₂ σ₂
      set b3n := band1SigProbStep M_dir n (k + 1) B₃.cell σ₃
      have hDQ2Pull : (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂) =
          qSl k c₂ * (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            (egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂ / qSl k c₂)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ij _ => by field_simp [(hQPos k c₂).ne']
      have hWhS1 : Δwh = pickC1 * S1 := hWhEq
      have hQDenDef : qDen k = qSl k c₂ * qSl k B₃.cell := rfl
      rw [hWhS1, hDQ2Pull]
      dsimp only [F]
      have hq2ne : qSl k c₂ ≠ 0 := (hQPos k c₂).ne'
      have hq3ne : qSl k B₃.cell ≠ 0 := (hQPos k B₃.cell).ne'
      have hqDne : qDen (k + 1) ≠ 0 := (hQDenPos (k + 1)).ne'
      rw [hQDenDef]; field_simp [hq2ne, hq3ne, hqDne]; ring
    have hSumF : (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0, |F σ₂ σ₃|) ≤
        (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + M_T2) * M_F := by
      have hT3B := egloT3_bounds (R0 := R0) (M_dir := M_dir) hn2 hRB2 hm c₁ c₂ B₃
      have hT2NN : ∀ ij : Fin m × Fin m, 0 ≤ egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ := fun ij => by
        unfold egloT2; dsimp only; split_ifs
        · exact le_rfl
        · exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hPt : ∀ σ₂ σ₃, |F σ₂ σ₃| ≤
          egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (|egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st B₃ σ₃| / qSl k B₃.cell) *
            band1SigProbStep M_dir n k c₂ σ₂ +
          (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            (|egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂| / qSl k c₂)) *
            band1SigProbStep M_dir n k B₃.cell σ₃ := fun σ₂ σ₃ => by
        dsimp only [F]
        refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_nonneg hT3B.1, abs_div, abs_of_pos (hQPos k B₃.cell), abs_of_nonneg (hBeta0 c₂ σ₂)]
        · rw [abs_mul, abs_of_nonneg (hBeta0 B₃.cell σ₃)]
          refine mul_le_mul_of_nonneg_right (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => ?_)) (hBeta0 B₃.cell σ₃)
          rw [abs_mul, abs_of_nonneg (hT2NN ij), abs_div, abs_of_pos (hQPos k c₂)]
      have hPart1 : (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
            egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
              (|egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st B₃ σ₃| / qSl k B₃.cell) *
              band1SigProbStep M_dir n k c₂ σ₂) ≤
          (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) * M_F := by
        have hEq1 : (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
              egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
                (|egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st B₃ σ₃| / qSl k B₃.cell) *
                band1SigProbStep M_dir n k c₂ σ₂) =
            (∑ σ₂ : Band1StateSig R0, band1SigProbStep M_dir n k c₂ σ₂) *
            (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
              (∑ σ₃ : Band1StateSig R0, |egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st B₃ σ₃| / qSl k B₃.cell)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun σ₂ _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
        rw [hEq1]
        have hInNN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
            (∑ σ₃ : Band1StateSig R0, |egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st B₃ σ₃| / qSl k B₃.cell) :=
          mul_nonneg hT3B.1 (Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (hQPos k B₃.cell).le)
        calc _ ≤ 1 * ((12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) * M_F) :=
              mul_le_mul (hSumBeta c₂) (mul_le_mul hT3B.2 hDQ3Le (Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (hQPos k B₃.cell).le) (by positivity))
                hInNN zero_le_one
          _ = _ := one_mul _
      have hPart2 : (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
            (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (|egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂| / qSl k c₂)) *
              band1SigProbStep M_dir n k B₃.cell σ₃) ≤
          M_T2 * M_F := by
        have hEq2 : (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
              (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (|egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂| / qSl k c₂)) *
                band1SigProbStep M_dir n k B₃.cell σ₃) =
            (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (∑ σ₂ : Band1StateSig R0, |egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂| / qSl k c₂)) *
            (∑ σ₃ : Band1StateSig R0, band1SigProbStep M_dir n k B₃.cell σ₃) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ij _ => (Finset.mul_sum _ _ _).symm
        rw [hEq2]
        have hSumIjLe : (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (∑ σ₂ : Band1StateSig R0, |egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂| / qSl k c₂)) ≤
            M_T2 * M_F := by
          calc _ ≤ ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * M_F :=
                Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_left (hDQ2Le ij) (hT2NN ij)
            _ = (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) * M_F := (Finset.sum_mul _ _ _).symm
            _ ≤ M_T2 * M_F := mul_le_mul_of_nonneg_right hT2SumLe hMF0
        calc _ ≤ (M_T2 * M_F) * 1 :=
              mul_le_mul hSumIjLe (hSumBeta B₃.cell) (Finset.sum_nonneg fun _ _ => hBeta0 B₃.cell _) (mul_nonneg hMT20 hMF0)
          _ = M_T2 * M_F := mul_one _
      refine le_trans (Finset.sum_le_sum fun σ₂ _ => Finset.sum_le_sum fun σ₃ _ => hPt σ₂ σ₃) ?_
      simp_rw [Finset.sum_add_distrib]; linarith
    calc ∑ σ₂, ∑ σ₃, _
        = ∑ σ₂, ∑ σ₃, |Δwh * ((qDen k / qDen (k + 1)) * (band1SigProbStep M_dir n k c₂ σ₂ * band1SigProbStep M_dir n k B₃.cell σ₃) -
            band1SigProbStep M_dir n (k + 1) c₂ σ₂ * band1SigProbStep M_dir n (k + 1) B₃.cell σ₃) +
          ((qDen k / qDen (k + 1)) * (pickC1 * qHat1) - u1 / ((n : ℝ) ^ 2)) * F σ₂ σ₃| :=
          Finset.sum_congr rfl fun σ₂ _ => Finset.sum_congr rfl fun σ₃ _ => congrArg abs (hTermEq σ₂ σ₃)
      _ ≤ |Δwh| * (∑ σ₂, ∑ σ₃, |(qDen k / qDen (k + 1)) * (band1SigProbStep M_dir n k c₂ σ₂ * band1SigProbStep M_dir n k B₃.cell σ₃) -
            band1SigProbStep M_dir n (k + 1) c₂ σ₂ * band1SigProbStep M_dir n (k + 1) B₃.cell σ₃|) +
          |(qDen k / qDen (k + 1)) * (pickC1 * qHat1) - u1 / ((n : ℝ) ^ 2)| * (∑ σ₂, ∑ σ₃, |F σ₂ σ₃|) := by
          refine le_trans (Finset.sum_le_sum fun σ₂ _ => Finset.sum_le_sum fun σ₃ _ => abs_add_le _ _) ?_
          simp_rw [Finset.sum_add_distrib, abs_mul, ← Finset.mul_sum]; exact le_rfl
      _ ≤ M_wh * ε_ratio + Δ_pick * ((12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + M_T2) * M_F) :=
          add_le_add
            (mul_le_mul hWhStepLe hRatioDiff (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hMwh0)
            (mul_le_mul hPickMatch' hSumF (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hΔp0)
      _ = M_wh * ε_ratio + Δ_pick * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + M_T2) * M_F := by ring

/-- **EXACT CREATION CANCELLATION FOR `Ŝ_k` (`χ ≠ 1`)**:
    Exact character analogue of `egloS_creation_cancel_le`, using `sum_egloTRHat_over_sig1_eq`,
    `egloWhRhoHat_step_sub`, and `abs_egloT2Hat_le_egloT2`! -/
theorem egloSHat_creation_cancel_le {n N k R0 M_dir RB2 D₀ m : ℕ} (hn2 : 2 ≤ n) (hM : 0 < M_dir)
    (hRB2 : 1 ≤ RB2) (hm : 0 < m) (hk : k < N)
    (C0 uMax eta1 : ℝ)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    {M_wh M_F M_T2 Δ_pick ε_ratio : ℝ}
    (hMwh0 : 0 ≤ M_wh) (hMF0 : 0 ≤ M_F) (hMT20 : 0 ≤ M_T2) (hΔp0 : 0 ≤ Δ_pick) (hεR0 : 0 ≤ ε_ratio)
    (hQ1Ne : c₁ ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k →
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁).card ≠ 0)
    (hWhStepLe :
      |egloWhRhoHat (N := N) (by omega : 0 < n) R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
          (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ a isIm -
       egloWhRhoHat (N := N) (by omega : 0 < n) R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
          (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm| ≤ M_wh)
    (hRatioDiff :
      let hn : 0 < n := by omega
      let qSl := fun t c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
      let qDen := fun t => qSl t c₂ * qSl t B₃.cell
      (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
        |(qDen k / qDen (k + 1)) * (band1SigProbStep M_dir n k c₂ σ₂ * band1SigProbStep M_dir n k B₃.cell σ₃) -
         band1SigProbStep M_dir n (k + 1) c₂ σ₂ * band1SigProbStep M_dir n (k + 1) B₃.cell σ₃|) ≤ ε_ratio)
    (hPickMatch :
      let hn : 0 < n := by omega
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let qSl := fun t c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
      let qDen := fun t => qSl t c₂ * qSl t B₃.cell
      let pickC1 : ℝ := if c₁ ∈ spec.A_cur k then spec.pCell k c₁ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) else 0
      let qHat1 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁
      let u1 := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n k) c₁
      (paperRefinedCellPts hn R0 M_dir c₁).card ≠ 0 →
      |(qDen k / qDen (k + 1)) * (pickC1 * qHat1) - u1 / ((n : ℝ) ^ 2)| ≤ Δ_pick)
    (hQHat3Le :
      let hn : 0 < n := by omega
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let qSl3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell
      (∑ σ₃ : Band1StateSig R0, |egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm| / qSl3) ≤ M_F)
    (hQHat2Le :
      let hn : 0 < n := by omega
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂
      ∀ ij : Fin m × Fin m,
        (∑ σ₂ : Band1StateSig R0, |egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm| / qSl2) ≤ M_F)
    (hT2SumLe : (∑ ij : Fin m × Fin m, egloT2 (by omega : 0 < n) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ≤ M_T2) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₂ * qSl t B₃.cell
    let pickC1 : ℝ := if c₁ ∈ spec.A_cur k then spec.pCell k c₁ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) else 0
    let Δwh : ℝ :=
      egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k + 1, Nat.succ_lt_succ hk⟩
          (pathPrefix ω ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ a isIm -
      egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩
          (pathPrefix ω ⟨k, Nat.lt_succ_of_lt hk⟩) c₁ c₂ B₃ a isIm
    let u1 : ℝ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₁
    (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      |(1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
            egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm) -
        (Δwh * (band1SigProbStep M_dir n (k + 1) c₂ σ₂ * band1SigProbStep M_dir n (k + 1) B₃.cell σ₃) +
         (u1 / ((n : ℝ) ^ 2)) *
           (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
              (egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm / qSl k B₃.cell) *
              band1SigProbStep M_dir n k c₂ σ₂ +
            (∑ ij : Fin m × Fin m,
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm / qSl k c₂)) *
              band1SigProbStep M_dir n k B₃.cell σ₃))|) ≤
      M_wh * ε_ratio + Δ_pick * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + M_T2) * M_F := by
  intro hn spec st qSl qDen pickC1 Δwh u1
  have hQPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
  have hQDenPos : ∀ t, 0 < qDen t := fun t => mul_pos (hQPos t c₂) (hQPos t B₃.cell)
  have hBeta0 : ∀ (c : PaperRefinedCell R0) (σ : Band1StateSig R0), 0 ≤ band1SigProbStep M_dir n k c σ :=
    fun c σ => (band1SigProbStep_bounds c σ).1
  have hSumBeta : ∀ (c : PaperRefinedCell R0), (∑ σ : Band1StateSig R0, band1SigProbStep M_dir n k c σ) ≤ 1 :=
    fun c => sum_band1SigProbStep_le_one c
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  by_cases hC1Emp : (paperRefinedCellPts hn R0 M_dir c₁).card = 0
  · have hEmp : paperRefinedCellPts hn R0 M_dir c₁ = ∅ := Finset.card_eq_zero.mp hC1Emp
    have hB0 : egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ = 0 := by
      unfold egloBTrip; refine Finset.sum_eq_zero fun v _ => by unfold band3CollinearPairs; rw [hEmp, Finset.empty_product]; simp
    have hT30 : egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ = 0 := by unfold egloT3; rw [hB0]; simp
    have hT2H0 : ∀ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ = 0 := fun ij => by
      unfold egloT2Hat; dsimp only; split_ifs
      · rfl
      · rw [Finset.sum_eq_zero fun v _ => by unfold band3CollinearPairsCos; rw [hEmp, Finset.empty_product]; simp, zero_div]
    have hT1H0 : ∀ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ = 0 := fun ij => by
      have hSubEmp : microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩ = ∅ :=
        Finset.subset_empty.mp (hEmp ▸ microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩)
      unfold egloT1Hat; simp [hSubEmp]
    have hΔwh0 : Δwh = 0 := by
      have hSub := egloWhRhoHat_step_sub (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 hk ω c₁ c₂ B₃ a isIm
      dsimp only at hSub
      dsimp only [Δwh]; rw [hSub]
      split_ifs <;> simp [hT1H0]
    have hTRH0 : ∀ σ₁ σ₂ σ₃, egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm = 0 := fun σ₁ σ₂ σ₃ => by
      unfold egloTRHat; simp [hT30, hT2H0, hT1H0]
    simp only [hTRH0, hΔwh0, hT30, hT2H0, Finset.sum_const_zero, mul_zero, zero_mul, add_zero, sub_self, abs_zero]
    positivity
  · have hPickMatch' := hPickMatch hC1Emp
    have hWhEq : Δwh = pickC1 * (∑ ij : Fin m × Fin m,
          egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
            (∑ σ₁ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm)) := by
      have hSub := egloWhRhoHat_step_sub (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 hk ω c₁ c₂ B₃ a isIm
      dsimp only at hSub
      dsimp only [Δwh, pickC1]; rw [hSub]
      by_cases hA : c₁ ∈ spec.A_cur k
      · have hNeR : ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (hQ1Ne hA)
        dsimp only [spec, st] at hA hNeR ⊢
        rw [if_pos hA, if_pos hA, if_neg hNeR]
      · dsimp only [spec, st] at hA ⊢
        rw [if_neg hA, if_neg hA, zero_mul]
    set qHat1 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁
    let F : Band1StateSig R0 → Band1StateSig R0 → ℝ := fun σ₂ σ₃ =>
      egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
        (egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm / qSl k B₃.cell) *
        band1SigProbStep M_dir n k c₂ σ₂ +
      (∑ ij : Fin m × Fin m,
        egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          (egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm / qSl k c₂)) *
        band1SigProbStep M_dir n k B₃.cell σ₃
    have hTermEq : ∀ σ₂ σ₃ : Band1StateSig R0,
        (1 / qDen (k + 1)) * (pickC1 * ∑ σ₁ : Band1StateSig R0,
            egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm) -
          (Δwh * (band1SigProbStep M_dir n (k + 1) c₂ σ₂ * band1SigProbStep M_dir n (k + 1) B₃.cell σ₃) +
           (u1 / ((n : ℝ) ^ 2)) * F σ₂ σ₃) =
        Δwh * ((qDen k / qDen (k + 1)) * (band1SigProbStep M_dir n k c₂ σ₂ * band1SigProbStep M_dir n k B₃.cell σ₃) -
          band1SigProbStep M_dir n (k + 1) c₂ σ₂ * band1SigProbStep M_dir n (k + 1) B₃.cell σ₃) +
        ((qDen k / qDen (k + 1)) * (pickC1 * qHat1) - u1 / ((n : ℝ) ^ 2)) * F σ₂ σ₃ := by
      intro σ₂ σ₃
      rw [sum_egloTRHat_over_sig1_eq]
      set S1 := ∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        (∑ σ₁ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm)
      set b2k := band1SigProbStep M_dir n k c₂ σ₂
      set b3k := band1SigProbStep M_dir n k B₃.cell σ₃
      set b2n := band1SigProbStep M_dir n (k + 1) c₂ σ₂
      set b3n := band1SigProbStep M_dir n (k + 1) B₃.cell σ₃
      have hQ2Pull : (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm) =
          qSl k c₂ * (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            (egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm / qSl k c₂)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ij _ => by field_simp [(hQPos k c₂).ne']
      have hWhS1 : Δwh = pickC1 * S1 := hWhEq
      have hQDenDef : qDen k = qSl k c₂ * qSl k B₃.cell := rfl
      rw [hWhS1, hQ2Pull]
      dsimp only [F]
      have hq2ne : qSl k c₂ ≠ 0 := (hQPos k c₂).ne'
      have hq3ne : qSl k B₃.cell ≠ 0 := (hQPos k B₃.cell).ne'
      have hqDne : qDen (k + 1) ≠ 0 := (hQDenPos (k + 1)).ne'
      rw [hQDenDef]; field_simp [hq2ne, hq3ne, hqDne]; ring
    have hSumF : (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0, |F σ₂ σ₃|) ≤
        (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + M_T2) * M_F := by
      have hT3B := egloT3_bounds (R0 := R0) (M_dir := M_dir) hn2 hRB2 hm c₁ c₂ B₃
      have hT2NN : ∀ ij : Fin m × Fin m, 0 ≤ egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ := fun ij => by
        unfold egloT2; dsimp only; split_ifs
        · exact le_rfl
        · exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hPt : ∀ σ₂ σ₃, |F σ₂ σ₃| ≤
          egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (|egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm| / qSl k B₃.cell) *
            band1SigProbStep M_dir n k c₂ σ₂ +
          (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            (|egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm| / qSl k c₂)) *
            band1SigProbStep M_dir n k B₃.cell σ₃ := fun σ₂ σ₃ => by
        dsimp only [F]
        refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_nonneg hT3B.1, abs_div, abs_of_pos (hQPos k B₃.cell), abs_of_nonneg (hBeta0 c₂ σ₂)]
        · rw [abs_mul, abs_of_nonneg (hBeta0 B₃.cell σ₃)]
          refine mul_le_mul_of_nonneg_right (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => ?_)) (hBeta0 B₃.cell σ₃)
          rw [abs_mul, abs_div, abs_of_pos (hQPos k c₂)]
          exact mul_le_mul_of_nonneg_right (abs_egloT2Hat_le_egloT2 hn hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
            (div_nonneg (abs_nonneg _) (hQPos k c₂).le)
      have hPart1 : (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
            egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
              (|egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm| / qSl k B₃.cell) *
              band1SigProbStep M_dir n k c₂ σ₂) ≤
          (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) * M_F := by
        have hEq1 : (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
              egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
                (|egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm| / qSl k B₃.cell) *
                band1SigProbStep M_dir n k c₂ σ₂) =
            (∑ σ₂ : Band1StateSig R0, band1SigProbStep M_dir n k c₂ σ₂) *
            (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
              (∑ σ₃ : Band1StateSig R0, |egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm| / qSl k B₃.cell)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun σ₂ _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
        rw [hEq1]
        have hInNN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
            (∑ σ₃ : Band1StateSig R0, |egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm| / qSl k B₃.cell) :=
          mul_nonneg hT3B.1 (Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (hQPos k B₃.cell).le)
        calc _ ≤ 1 * ((12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) * M_F) :=
              mul_le_mul (hSumBeta c₂) (mul_le_mul hT3B.2 hQHat3Le (Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (hQPos k B₃.cell).le) (by positivity))
                hInNN zero_le_one
          _ = _ := one_mul _
      have hPart2 : (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
            (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (|egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm| / qSl k c₂)) *
              band1SigProbStep M_dir n k B₃.cell σ₃) ≤
          M_T2 * M_F := by
        have hEq2 : (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
              (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (|egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm| / qSl k c₂)) *
                band1SigProbStep M_dir n k B₃.cell σ₃) =
            (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (∑ σ₂ : Band1StateSig R0, |egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm| / qSl k c₂)) *
            (∑ σ₃ : Band1StateSig R0, band1SigProbStep M_dir n k B₃.cell σ₃) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ij _ => (Finset.mul_sum _ _ _).symm
        rw [hEq2]
        have hSumIjLe : (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (∑ σ₂ : Band1StateSig R0, |egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm| / qSl k c₂)) ≤
            M_T2 * M_F := by
          calc _ ≤ ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * M_F :=
                Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_left (hQHat2Le ij) (hT2NN ij)
            _ = (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) * M_F := (Finset.sum_mul _ _ _).symm
            _ ≤ M_T2 * M_F := mul_le_mul_of_nonneg_right hT2SumLe hMF0
        calc _ ≤ (M_T2 * M_F) * 1 :=
              mul_le_mul hSumIjLe (hSumBeta B₃.cell) (Finset.sum_nonneg fun _ _ => hBeta0 B₃.cell _) (mul_nonneg hMT20 hMF0)
          _ = M_T2 * M_F := mul_one _
      refine le_trans (Finset.sum_le_sum fun σ₂ _ => Finset.sum_le_sum fun σ₃ _ => hPt σ₂ σ₃) ?_
      simp_rw [Finset.sum_add_distrib]; linarith
    calc ∑ σ₂, ∑ σ₃, _
        = ∑ σ₂, ∑ σ₃, |Δwh * ((qDen k / qDen (k + 1)) * (band1SigProbStep M_dir n k c₂ σ₂ * band1SigProbStep M_dir n k B₃.cell σ₃) -
            band1SigProbStep M_dir n (k + 1) c₂ σ₂ * band1SigProbStep M_dir n (k + 1) B₃.cell σ₃) +
          ((qDen k / qDen (k + 1)) * (pickC1 * qHat1) - u1 / ((n : ℝ) ^ 2)) * F σ₂ σ₃| :=
          Finset.sum_congr rfl fun σ₂ _ => Finset.sum_congr rfl fun σ₃ _ => congrArg abs (hTermEq σ₂ σ₃)
      _ ≤ |Δwh| * (∑ σ₂, ∑ σ₃, |(qDen k / qDen (k + 1)) * (band1SigProbStep M_dir n k c₂ σ₂ * band1SigProbStep M_dir n k B₃.cell σ₃) -
            band1SigProbStep M_dir n (k + 1) c₂ σ₂ * band1SigProbStep M_dir n (k + 1) B₃.cell σ₃|) +
          |(qDen k / qDen (k + 1)) * (pickC1 * qHat1) - u1 / ((n : ℝ) ^ 2)| * (∑ σ₂, ∑ σ₃, |F σ₂ σ₃|) := by
          refine le_trans (Finset.sum_le_sum fun σ₂ _ => Finset.sum_le_sum fun σ₃ _ => abs_add_le _ _) ?_
          simp_rw [Finset.sum_add_distrib, abs_mul, ← Finset.mul_sum]; exact le_rfl
      _ ≤ M_wh * ε_ratio + Δ_pick * ((12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + M_T2) * M_F) :=
          add_le_add
            (mul_le_mul hWhStepLe hRatioDiff (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hMwh0)
            (mul_le_mul hPickMatch' hSumF (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hΔp0)
      _ = M_wh * ε_ratio + Δ_pick * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + M_T2) * M_F := by ring

/-! ### 6. One-Step Affected Open Sites (`cellAffectedSet`) & `p_bad` Chernoff Tail -/

/-- Set of open sites in `C` that are either deleted OR experience a Band-1 signature change in one step. -/
noncomputable def cellAffectedSet {n R0 : ℕ}
    (st next : FullProcessState n (PaperBand1LineIdx n R0))
    (C : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  (st.openSet ∩ C).filter fun u => u ∉ next.openSet ∨ siteStateSig next u ≠ siteStateSig st u

/-- Exact 6-way deterministic bound on `(cellAffectedSet st st' C).card` combining
    `stepFromCoins_cell_openSet_del_card_le` with Band-1 real+virtual line promotions! -/
theorem stepFromCoins_cell_affected_card_le
    {n R0 M_dir RB2 : ℕ} (hn : 0 < n) (hR0RB2 : R0 ≤ RB2) (C0 uMax eta1 : ℝ)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (hDisj : Disjoint st.openSet st.placed)
    (c : PaperRefinedCell R0)
    (w_pick : Fin n × Fin n) (hwOpen : w_pick ∈ st.openSet)
    (v : PaperBand1LineIdx n R0 → Bool) (t : (Fin n × Fin n) → Bool)
    {B1_cap B2_cap : ℝ}
    (hB1Cap : ∀ l : PaperBand1LineIdx n R0,
      ((latticeLinePts l.dir l.toLatticeIntercept ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) ≤ B1_cap)
    (hB2Cap : (((band2KillerSet (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st w_pick) ∩
      paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤ B2_cap) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let C := paperRefinedCellPts hn R0 M_dir c
    let st' := stepFromCoins spec.linePts st w_pick v t
    ((cellAffectedSet st st' C).card : ℝ) ≤
      1 + 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * B1_cap + B2_cap +
      (band3CollinearPairs RB2 w_pick st.placed (st.openSet ∩ C) : ℝ) +
      2 * B1_cap * bernHitCount (band1LinesMeeting (R0 := R0) C) v +
      bernHitCount (st.openSet ∩ C) t := by
  intro spec C st'
  set S_b1real : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (PaperBand1DirIdx R0)).biUnion fun d =>
      latticeLinePts (band1LineOfPtDir d w_pick).dir (band1LineOfPtDir d w_pick).toLatticeIntercept ∩ (st.openSet ∩ C)
  set S_b1virt : Finset (Fin n × Fin n) :=
    ((band1LinesMeeting (R0 := R0) C).filter fun l => v l = true).biUnion fun l =>
      latticeLinePts l.dir l.toLatticeIntercept ∩ (st.openSet ∩ C)
  have hSub : cellAffectedSet st st' C ⊆ ((st.openSet \ st'.openSet) ∩ C) ∪ (S_b1real ∪ S_b1virt) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huOC, hDel | hSigNe⟩
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp huOC).1, hDel⟩, (Finset.mem_inter.mp huOC).2⟩)
    · apply Finset.mem_union_right
      have hExD : ∃ d : PaperBand1DirIdx R0, siteStateSig st' u d ≠ siteStateSig st u d := by
        by_contra hAll; push Not at hAll; exact hSigNe (funext hAll)
      rcases hExD with ⟨d, hdNe⟩
      set l := band1LineOfPtDir d u
      have huL : u ∈ latticeLinePts l.dir l.toLatticeIntercept := mem_latticeLinePts_band1LineOfPtDir d u
      by_cases hwL : w_pick ∈ spec.linePts l
      · have hlEq : l = band1LineOfPtDir d w_pick := by
          have h1 := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l w_pick).mp hwL
          have hDir : l.dirIdx = d := band1LineOfPtDir_dirIdx d u
          rw [hDir] at h1; exact h1
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, Finset.mem_inter.mpr ⟨hlEq ▸ huL, huOC⟩⟩)
      · by_cases hvl : v l = true
        · have hlMeet : l ∈ band1LinesMeeting (R0 := R0) C :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨u, Finset.mem_inter.mpr ⟨huL, (Finset.mem_inter.mp huOC).2⟩⟩⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨hlMeet, hvl⟩, Finset.mem_inter.mpr ⟨huL, huOC⟩⟩)
        · exfalso; apply hdNe
          have hStEq : st'.lineState l = st.lineState l := by
            unfold st' stepFromCoins; dsimp only
            rw [if_neg (fun h => hvl h.2.2), if_neg hwL]
          unfold siteStateSig; rw [hStEq]
  have hCardReal : (S_b1real.card : ℝ) ≤ (Fintype.card (PaperBand1DirIdx R0) : ℝ) * B1_cap := by
    have hNat : S_b1real.card ≤ ∑ d : PaperBand1DirIdx R0,
        (latticeLinePts (band1LineOfPtDir d w_pick).dir (band1LineOfPtDir d w_pick).toLatticeIntercept ∩ (st.openSet ∩ C)).card :=
      Finset.card_biUnion_le
    calc (S_b1real.card : ℝ)
        ≤ ∑ d : PaperBand1DirIdx R0,
            ((latticeLinePts (band1LineOfPtDir d w_pick).dir (band1LineOfPtDir d w_pick).toLatticeIntercept ∩ (st.openSet ∩ C)).card : ℝ) := by
          exact_mod_cast hNat
      _ ≤ ∑ _d : PaperBand1DirIdx R0, B1_cap := Finset.sum_le_sum fun d _ => hB1Cap (band1LineOfPtDir d w_pick)
      _ = (Fintype.card (PaperBand1DirIdx R0) : ℝ) * B1_cap := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCardVirt : (S_b1virt.card : ℝ) ≤ B1_cap * bernHitCount (band1LinesMeeting (R0 := R0) C) v := by
    have hNat : S_b1virt.card ≤ ∑ l ∈ (band1LinesMeeting (R0 := R0) C).filter (fun l => v l = true),
        (latticeLinePts l.dir l.toLatticeIntercept ∩ (st.openSet ∩ C)).card := Finset.card_biUnion_le
    calc (S_b1virt.card : ℝ)
        ≤ ∑ l ∈ (band1LinesMeeting (R0 := R0) C).filter (fun l => v l = true),
            ((latticeLinePts l.dir l.toLatticeIntercept ∩ (st.openSet ∩ C)).card : ℝ) := by exact_mod_cast hNat
      _ ≤ ∑ _l ∈ (band1LinesMeeting (R0 := R0) C).filter (fun l => v l = true), B1_cap :=
            Finset.sum_le_sum fun l _ => hB1Cap l
      _ = (((band1LinesMeeting (R0 := R0) C).filter (fun l => v l = true)).card : ℝ) * B1_cap := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = B1_cap * bernHitCount (band1LinesMeeting (R0 := R0) C) v := by rw [bernHitCount_eq_card_filter]; ring
  have hDel := stepFromCoins_cell_openSet_del_card_le hn hR0RB2 C0 uMax eta1 st hDisj c w_pick hwOpen v t hB1Cap hB2Cap
  have hNat : (cellAffectedSet st st' C).card ≤ ((st.openSet \ st'.openSet) ∩ C).card + S_b1real.card + S_b1virt.card := by
    have h0 := Finset.card_le_card hSub
    have h1 := Finset.card_union_le ((st.openSet \ st'.openSet) ∩ C) (S_b1real ∪ S_b1virt)
    have h2 := Finset.card_union_le S_b1real S_b1virt
    omega
  have hR : ((cellAffectedSet st st' C).card : ℝ) ≤
      (((st.openSet \ st'.openSet) ∩ C).card : ℝ) + (S_b1real.card : ℝ) + (S_b1virt.card : ℝ) := by exact_mod_cast hNat
  linarith

/-- **ONE-STEP CONDITIONAL CHERNOFF BOUND FOR LARGE `cellAffectedSet` ON `concretePaperSpecFull`**:
    Directly discharges both `cellAffectedSet` (`R, S, R̂, Ŝ`) and `(st.openSet \ st'.openSet) ∩ C`
    (`ruleGloOscWeight`) bad-step probabilities via `fullThreeBandKernel_oneStep_bad_of_large_coin_count`! -/
theorem concretePaperSpecFull_cellAffected_bad_prob_le
    {n N k R0 M_dir RB2 : ℕ} (hn : 0 < n) (hR0RB2 : R0 ≤ RB2) (hk : k < N)
    {C0 uMax eta1 : ℝ}
    (c : PaperRefinedCell R0)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hFiber : (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
        (initFullState n (PaperBand1LineIdx n R0)) N).fiberProb
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hDisj : Disjoint (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).placed)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    {B1_cap B2_cap B3_cap aV aT θV θT B_tot : ℝ}
    (hB1NN : 0 ≤ B1_cap) (hθV : 0 ≤ θV) (hθT : 0 ≤ θT)
    (hB1Cap : ∀ l : PaperBand1LineIdx n R0,
      ((latticeLinePts l.dir l.toLatticeIntercept ∩
        ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) ≤ B1_cap)
    (hB2Cap : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ∀ w ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c',
      (((band2KillerSet (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
          (ω ⟨k, Nat.lt_succ_of_le hk.le⟩) w) ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤ B2_cap)
    (hB3Cap : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ∀ w ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c',
      (band3CollinearPairs RB2 w (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).placed
        ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c) : ℝ) ≤ B3_cap)
    (hBTotGe : 1 + 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * B1_cap + B2_cap + B3_cap + 2 * B1_cap * aV + aT ≤ B_tot) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let C := paperRefinedCellPts hn R0 M_dir c
    μ.condExp ℱ k (fun ω' => if B_tot < ((cellAffectedSet st (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) C).card : ℝ) then (1 : ℝ) else 0) ω ≤
      Real.exp ((Real.exp θV - 1) * (∑ l ∈ band1LinesMeeting (R0 := R0) C, pVirtOfState spec k st l) - θV * aV) +
      Real.exp ((Real.exp θT - 1) * (∑ u ∈ st.openSet ∩ C, pThinOfState spec k st u) - θT * aT) := by
  intro spec μ ℱ st C
  refine fullThreeBandKernel_oneStep_bad_of_large_coin_count spec hk ω hFiber hNotAb hNonempty
    (fun next => B_tot < ((cellAffectedSet st next C).card : ℝ))
    (band1LinesMeeting (R0 := R0) C) (st.openSet ∩ C) hθV hθT aV aT ?_
  intro c' hc' w hw v t hBad
  have hDet := stepFromCoins_cell_affected_card_le hn hR0RB2 C0 uMax eta1 st hDisj c w
    (Finset.mem_inter.mp hw).1 v t hB1Cap (hB2Cap c' hc' w hw)
  have hB3 := hB3Cap c' hc' w hw
  by_cases hv : aV ≤ bernHitCount (band1LinesMeeting (R0 := R0) C) v
  · exact Or.inl hv
  · right
    have hvLt : bernHitCount (band1LinesMeeting (R0 := R0) C) v < aV := not_le.mp hv
    have hMul : 2 * B1_cap * bernHitCount (band1LinesMeeting (R0 := R0) C) v ≤ 2 * B1_cap * aV :=
      mul_le_mul_of_nonneg_left hvLt.le (by positivity)
    linarith

end NoThreeInLine.Closure
