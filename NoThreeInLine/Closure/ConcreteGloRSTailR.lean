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
import NoThreeInLine.Closure.ConcreteGloRSTailSetup

/-!
# Concrete `I_glo` Triple-Residual Sub-Tails 4–5 (`R_k` and `R̂_k`) & Shared Helpers (`ConcreteGloRSTailR`)

Provides shared fiber/rate/variation/boundary utilities for Sub-tails 4–7 and complete
first-failure tail discharges for Sub-tail 4 (`ruleGloEgloR`) and Sub-tail 5 (`ruleGloEgloRHat`)
directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` at
`certScheduleBaseActual` (`uMax = 165000`, `RB2 = ⌊n^{eta1}⌋`) with **ZERO `sorry`, ZERO
`native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Shared Micro-Utilities** (`condExp_le_of_pos_fiber`, `lt_prefixStop_of_hist_eq`,
   `pathPrefix_eq_ext_of_hist_eq`, `egloT2_le_24_sq_log`, `egloT1_le_24_sq_log`,
   `egloRS_varB_le`, `prod3Rates_nonneg_and_sum_le`, `prod2Rates_nonneg_and_sum_le`,
   `eglo_qSl_step_ratio_le_two`, `eglo_hBdySmall_of_bound`, `eglo_sum_T2_le_const_sq_log`);
2. **Asymptotic Calibration for `R_k / R̂_k` (`exists_N_egloRS_R_calibrations`)**;
3. **Discharged Sub-Tails 4–5**:
   - `concretePaperSpecFull_egloR_tail_discharged` (`egloRSRTailBound → 0`),
   - `concretePaperSpecFull_egloRHat_tail_discharged` (`egloRSRHatTailBound → 0`).
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Shared Fiber, Prefix, Rate, Variation & Geometric Utilities for Sub-Tails 4–7 -/

/-- Lift a conditional-expectation upper bound from strictly positive paths in the fiber
    to ALL paths `ω` (on zero-probability fibers `condExp = 0 ≤ B`). -/
lemma condExp_le_of_pos_fiber {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω)
    (ℱ : FinFiltration Ω) (j : ℕ) (f : Ω → ℝ) (B : ℝ) (hB0 : 0 ≤ B) (ω : Ω)
    (hPos : ∀ ω₀ : Ω, ℱ.hist j ω₀ = ℱ.hist j ω → 0 < μ.prob ω₀ → μ.condExp ℱ j f ω₀ ≤ B) :
    μ.condExp ℱ j f ω ≤ B := by
  by_cases hFib : μ.fiberProb ℱ j ω = 0
  · unfold FinProbSpace.condExp
    simp only [hFib, ↓reduceIte]
    exact hB0
  · have hExist : ∃ ω₀ ∈ (Finset.univ : Finset Ω),
        (if ℱ.hist j ω₀ = ℱ.hist j ω then μ.prob ω₀ else 0) ≠ 0 := by
      apply Finset.exists_ne_zero_of_sum_ne_zero
      exact hFib
    rcases hExist with ⟨ω₀, _, hNe⟩
    by_cases hH : ℱ.hist j ω₀ = ℱ.hist j ω
    · simp only [hH, ↓reduceIte] at hNe
      have hP0 : 0 < μ.prob ω₀ := lt_of_le_of_ne (μ.prob_nonneg ω₀) (Ne.symm hNe)
      have hEq : μ.condExp ℱ j f ω = μ.condExp ℱ j f ω₀ :=
        (μ.condExp_isMeasurable ℱ j f ω₀ ω hH).symm
      rw [hEq]
      exact hPos ω₀ hH hP0
    · simp only [hH, ↓reduceIte] at hNe
      exact absurd rfl hNe

/-- Adaptedness of `j < prefixStop r ω` with respect to `pathFiltration`:
    agreeing up to step `j ≤ N` preserves `j < prefixStop r`. -/
lemma lt_prefixStop_of_hist_eq {S : Type*} {N j : ℕ} (hj : j ≤ N)
    (r : FailureRule S N) {ω₁ ω₂ : Fin (N + 1) → S}
    (hEq : (pathFiltration S N).hist j ω₁ = (pathFiltration S N).hist j ω₂)
    (hLt : j < prefixStop r ω₂) :
    j < prefixStop r ω₁ := by
  have hAgree : ∀ i : Fin (N + 1), i.1 ≤ j → ω₁ i = ω₂ i :=
    agree_of_pathFiltration_eq hj hEq
  by_contra hNot
  push Not at hNot
  let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hEx := (firstFailure_le_iff (fun k => r k (pathPrefix ω₁ k)) jF).mp hNot
  rcases hEx with ⟨i, hij, hBad⟩
  have hPrefEq : pathPrefix ω₁ i = pathPrefix ω₂ i :=
    pathPrefix_eq_of_agree hij fun t ht => hAgree t (Fin.le_iff_val_le_val.mp ht)
  rw [hPrefEq] at hBad
  have hLe2 : prefixStop r ω₂ ≤ j :=
    (firstFailure_le_iff (fun k => r k (pathPrefix ω₂ k)) jF).mpr ⟨i, hij, hBad⟩
  omega

/-- Pointwise single-step extension path `ω_ext ω j s'`: agrees with `ω` on `0..j`,
    and equals `s'` at step `j + 1`. Used to reduce `pathPrefix ω' (j + 1)` inside
    `condExp ℱ j` to a pure function of the next state `s' = ω' (j + 1)`. -/
def stepExtPath {S : Type*} {N : ℕ} (ω : Fin (N + 1) → S) (j : ℕ) (s' : S) : Fin (N + 1) → S :=
  fun t => if t.1 = j + 1 then s' else ω t

lemma pathPrefix_stepExtPath_le {S : Type*} {N j : ℕ} (_hj : j < N)
    (ω : Fin (N + 1) → S) (s' : S) (t : Fin (N + 1)) (ht : t.1 ≤ j) :
    pathPrefix (stepExtPath ω j s') t = pathPrefix ω t := by
  funext i
  unfold pathPrefix stepExtPath
  have hi : i.1 ≤ j := le_trans (Nat.le_of_lt_succ i.2) ht
  have hNe : ¬ (i.1 = j + 1) := by omega
  simp only [hNe, ↓reduceIte]

lemma pathPrefix_eq_stepExtPath_of_hist_eq {S : Type*} {N j : ℕ} (hj : j < N)
    {ω ω' : Fin (N + 1) → S}
    (hEq : (pathFiltration S N).hist j ω' = (pathFiltration S N).hist j ω) :
    pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ =
      pathPrefix (stepExtPath ω j (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)) ⟨j + 1, Nat.succ_lt_succ hj⟩ := by
  have hAgree := agree_of_pathFiltration_eq hj.le hEq
  funext i
  unfold pathPrefix stepExtPath
  by_cases hi : i.1 = j + 1
  · simp only [hi, ↓reduceIte]
  · simp only [hi, ↓reduceIte]
    have hiLe : i.1 ≤ j := by
      have hiLt : i.1 < j + 2 := i.2
      omega
    exact hAgree ⟨i.1, lt_of_lt_of_le i.2 (Nat.succ_le_succ hj)⟩ hiLe

/-- Replace a function `f` inside `condExp ℱ k` by any function `g` agreeing with `f`
    on every path in the fiber `ℱ.hist k ω' = ℱ.hist k ω`. -/
lemma condExp_congr_fiber {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω)
    (ℱ : FinFiltration Ω) (k : ℕ) {f g : Ω → ℝ} (ω : Ω)
    (hAgree : ∀ ω' : Ω, ℱ.hist k ω' = ℱ.hist k ω → f ω' = g ω') :
    μ.condExp ℱ k f ω = μ.condExp ℱ k g ω := by
  unfold FinProbSpace.condExp
  split_ifs with h0
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun ω' _ => ?_
    split_ifs with hH
    · rw [hAgree ω' hH]
    · rfl

/-- Swapping the outer summation set and right-hand set in `band3CollinearPairs`. -/
lemma band3CollinearPairs_sum_swap_23 {n : ℕ} (RB2 : ℕ) (S₁ S₂ S₃ : Finset (Fin n × Fin n)) :
    ∑ w ∈ S₂, band3CollinearPairs RB2 w S₁ S₃ = ∑ v ∈ S₃, band3CollinearPairs RB2 v S₁ S₂ := by
  unfold band3CollinearPairs
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  rw [Finset.sum_comm]
  trans (∑ u ∈ S₁, ∑ v ∈ S₃, ∑ w ∈ S₂,
    if v ≠ u ∧ v ≠ w ∧ u ≠ w ∧ Collinear (toZ v) (toZ u) (toZ w) ∧
       RB2 < rInfVec (primVec ((u.1.1 : ℤ) - (v.1.1 : ℤ), (u.2.1 : ℤ) - (v.2.1 : ℤ)))
    then 1 else 0)
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    have hIff : (w ≠ u ∧ w ≠ v ∧ u ≠ v ∧ Collinear (toZ w) (toZ u) (toZ v) ∧
          RB2 < rInfVec (primVec ((u.1.1 : ℤ) - (w.1.1 : ℤ), (u.2.1 : ℤ) - (w.2.1 : ℤ)))) ↔
        (v ≠ u ∧ v ≠ w ∧ u ≠ w ∧ Collinear (toZ v) (toZ u) (toZ w) ∧
          RB2 < rInfVec (primVec ((u.1.1 : ℤ) - (v.1.1 : ℤ), (u.2.1 : ℤ) - (v.2.1 : ℤ)))) := by
      constructor
      · rintro ⟨hwu, hwv, huv, hCol, hB3⟩
        have hCol' : Collinear (Process.toZ v) (Process.toZ u) (Process.toZ w) := by
          unfold Collinear Process.toZ at hCol ⊢; dsimp only at hCol ⊢; linarith only [hCol]
        have hB3' : RB2 < rInfVec (primVec ((u.1.1 : ℤ) - (v.1.1 : ℤ), (u.2.1 : ℤ) - (v.2.1 : ℤ))) := by
          have h1 := rInfVec_primVec_symm hwu
          have h2 := rInfVec_primVec_eq_of_collinear hwu.symm huv (by
            unfold Collinear Process.toZ at hCol ⊢; dsimp only at hCol ⊢; linarith only [hCol])
          have h3 := rInfVec_primVec_symm huv
          rw [h3, ← h2, h1]; exact hB3
        exact ⟨huv.symm, hwv.symm, hwu.symm, hCol', hB3'⟩
      · rintro ⟨hvu, hvw, huw, hCol, hB3⟩
        have hCol' : Collinear (Process.toZ w) (Process.toZ u) (Process.toZ v) := by
          unfold Collinear Process.toZ at hCol ⊢; dsimp only at hCol ⊢; linarith only [hCol]
        have hB3' : RB2 < rInfVec (primVec ((u.1.1 : ℤ) - (w.1.1 : ℤ), (u.2.1 : ℤ) - (w.2.1 : ℤ))) := by
          have h1 := rInfVec_primVec_symm hvu
          have h2 := rInfVec_primVec_eq_of_collinear hvu.symm huw (by
            unfold Collinear Process.toZ at hCol ⊢; dsimp only at hCol ⊢; linarith only [hCol])
          have h3 := rInfVec_primVec_symm huw
          rw [h3, ← h2, h1]; exact hB3
        exact ⟨huw.symm, hvw.symm, hvu.symm, hCol', hB3'⟩
    simp only [hIff]
  · rw [Finset.sum_comm]

/-- Monotonicity of `band1CumLoadStep` in the step index `k`. -/
lemma band1CumLoadStep_mono_step (M_dir n : ℕ) (d : ℤ × ℤ) (b : ℤ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    band1CumLoadStep M_dir n k₁ d b ≤ band1CumLoadStep M_dir n k₂ d b := by
  unfold band1CumLoadStep band1CumLoadStepGen
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      fun _ _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (by positivity)

/-- Uniform `24 * n² * ln n` upper bound on `egloT2`. -/
lemma egloT2_le_24_sq_log {n R0 M_dir RB2 m : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hm : 0 < m)
    (c₁ : PaperRefinedCell R0) (B₂ B₃ : MicroSubCell R0 m) :
    egloT2 (by omega : 0 < n) R0 M_dir RB2 hm c₁ B₂ B₃ ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
  have hn : 0 < n := by omega
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  unfold egloT2; dsimp only
  split_ifs with h0
  · positivity
  · have hPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm B₂).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp h0))
    rw [div_le_iff₀ hPos]
    have hSum : (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
        (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
          (microSubCellPts hn R0 M_dir hm B₂) : ℝ)) =
        ∑ w ∈ microSubCellPts hn R0 M_dir hm B₂,
          (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁)
            (microSubCellPts hn R0 M_dir hm B₃) : ℝ) := by
      have hNat : (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
          band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
            (microSubCellPts hn R0 M_dir hm B₂)) =
          ∑ w ∈ microSubCellPts hn R0 M_dir hm B₂,
            band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁)
              (microSubCellPts hn R0 M_dir hm B₃) := by
        simpa only [Finset.sum_mul, Finset.mul_sum] using
          (band3CollinearPairs_sum_swap_23 RB2 (paperRefinedCellPts hn R0 M_dir c₁)
            (microSubCellPts hn R0 M_dir hm B₂) (microSubCellPts hn R0 M_dir hm B₃)).symm
      exact_mod_cast hNat
    rw [hSum]
    calc ∑ w ∈ microSubCellPts hn R0 M_dir hm B₂,
            (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁)
              (microSubCellPts hn R0 M_dir hm B₃) : ℝ)
        ≤ ∑ _w ∈ microSubCellPts hn R0 M_dir hm B₂, (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) :=
          Finset.sum_le_sum fun w _ => band3CollinearPairs_le_24_sq_log hn3 hRB2 w _ _
      _ = 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * ((microSubCellPts hn R0 M_dir hm B₂).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Uniform `24 * n² * ln n` upper bound on `egloT1`. -/
lemma egloT1_le_24_sq_log {n R0 M_dir RB2 m : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hm : 0 < m)
    (B₁ : MicroSubCell R0 m) (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    egloT1 (by omega : 0 < n) R0 M_dir RB2 hm B₁ c₂ B₃ ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
  rw [egloT1_eq_egloT2_swap]
  exact egloT2_le_24_sq_log hn3 hRB2 hm c₂ B₁ B₃

/-- Uniform `24 * n² * ln n` upper bound on `egloT3` (for `n ≥ 3`). -/
lemma egloT3_le_24_sq_log {n R0 M_dir RB2 m : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hm : 0 < m)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    egloT3 (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
  have hn : 0 < n := by omega
  have hLog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (Nat.cast_pos.mpr hn)]
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith [Real.exp_one_lt_three]
  have hT3 := (egloT3_bounds (M_dir := M_dir) (by omega : 2 ≤ n) hRB2 hm c₁ c₂ B₃).2
  have hn2NN : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
  nlinarith

/-- Concrete Band-1 Euler & variation quantities matching `sum_abs_band1SigProbStep_step_sub_le`
    and `egloR_stepDrift_le` / `egloRHat_stepDrift_le` / `egloS_stepDrift_le` / `egloSHat_stepDrift_le`. -/
noncomputable def egloRScCap : ℝ := (45 / 100 : ℝ) * certEpsDir
noncomputable def egloRSe1 (n : ℕ) : ℝ := 4 * (certMaxStageRate / (n : ℝ)) ^ 2 / egloRScCap
noncomputable def egloRSstepB (n : ℕ) : ℝ := 2 * certMaxStageRate / (egloRScCap * (n : ℝ)) + egloRSe1 n
noncomputable def egloRSerrE (R0 n : ℕ) : ℝ :=
  (Fintype.card (PaperBand1DirIdx R0) : ℝ) * egloRSe1 n +
    ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * egloRSstepB n) ^ 2
noncomputable def egloRSvarB (R0 n : ℕ) : ℝ :=
  2 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ))) +
    (Fintype.card (Band1StateSig R0) : ℝ) * egloRSerrE R0 n

lemma egloRScCap_pos : 0 < egloRScCap := by
  unfold egloRScCap certEpsDir; norm_num

lemma certMaxStageRate_pos_rs : 0 < certMaxStageRate := certMaxStageRate_pos

/-- Explicit `O(1 / n²)` constant for `egloRSerrE R0 n` (for all `n ≥ 1`). -/
noncomputable def egloRSerrEConst (R0 : ℕ) : ℝ :=
  let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
  let e1C : ℝ := 4 * certMaxStageRate ^ 2 / egloRScCap
  let stepBC : ℝ := 2 * certMaxStageRate / egloRScCap + e1C
  D * e1C + (D * stepBC) ^ 2

/-- Explicit `O(1 / n)` constant for `egloRSvarB R0 n` (for all `n ≥ 1`). -/
noncomputable def egloRSvarBConst (R0 : ℕ) : ℝ :=
  2 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst) +
    (Fintype.card (Band1StateSig R0) : ℝ) * egloRSerrEConst R0

lemma egloRSerrE_le_const_div_sq {R0 n : ℕ} (hn1 : 1 ≤ n) :
    egloRSerrE R0 n ≤ egloRSerrEConst R0 / ((n : ℝ) ^ 2) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hcPos : 0 < egloRScCap := egloRScCap_pos
  have hLPos : 0 < certMaxStageRate := certMaxStageRate_pos_rs
  have he1Eq : egloRSe1 n = (4 * certMaxStageRate ^ 2 / egloRScCap) / ((n : ℝ) ^ 2) := by
    unfold egloRSe1; field_simp [hnPos.ne', hcPos.ne']
  have he1LeN : egloRSe1 n ≤ (4 * certMaxStageRate ^ 2 / egloRScCap) / (n : ℝ) := by
    rw [he1Eq]
    have hSq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; nlinarith
    exact div_le_div_of_nonneg_left (by positivity) hnPos hSq
  have hStepLe : egloRSstepB n ≤ (2 * certMaxStageRate / egloRScCap + 4 * certMaxStageRate ^ 2 / egloRScCap) / (n : ℝ) := by
    unfold egloRSstepB
    have h1 : 2 * certMaxStageRate / (egloRScCap * (n : ℝ)) = (2 * certMaxStageRate / egloRScCap) / (n : ℝ) := by
      field_simp [hnPos.ne', hcPos.ne']
    rw [h1, add_div]; linarith only [he1LeN]
  have hStep0 : 0 ≤ egloRSstepB n := by unfold egloRSstepB egloRSe1; positivity
  have hSqLe : ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * egloRSstepB n) ^ 2 ≤
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) *
        (2 * certMaxStageRate / egloRScCap + 4 * certMaxStageRate ^ 2 / egloRScCap)) ^ 2 / ((n : ℝ) ^ 2) := by
    have hM := mul_le_mul_of_nonneg_left hStepLe (Nat.cast_nonneg (α := ℝ) (Fintype.card (PaperBand1DirIdx R0)))
    have hP := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hStep0) hM 2
    have hEq : ((Fintype.card (PaperBand1DirIdx R0) : ℝ) *
        ((2 * certMaxStageRate / egloRScCap + 4 * certMaxStageRate ^ 2 / egloRScCap) / (n : ℝ))) ^ 2 =
        ((Fintype.card (PaperBand1DirIdx R0) : ℝ) *
          (2 * certMaxStageRate / egloRScCap + 4 * certMaxStageRate ^ 2 / egloRScCap)) ^ 2 / ((n : ℝ) ^ 2) := by
      field_simp [hnPos.ne']
    rwa [hEq] at hP
  unfold egloRSerrE egloRSerrEConst; dsimp only
  rw [add_div, he1Eq]
  have hEq1 : (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (4 * certMaxStageRate ^ 2 / egloRScCap / (n : ℝ) ^ 2) =
      (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (4 * certMaxStageRate ^ 2 / egloRScCap) / (n : ℝ) ^ 2 := by ring
  linarith only [hSqLe, hEq1]

lemma egloRSvarB_le_const_div_n {R0 n : ℕ} (hn1 : 1 ≤ n) :
    egloRSvarB R0 n ≤ egloRSvarBConst R0 / (n : ℝ) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hE := egloRSerrE_le_const_div_sq (R0 := R0) hn1
  have hConstNN : 0 ≤ egloRSerrEConst R0 := by
    unfold egloRSerrEConst; have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity
  have hE1 : egloRSerrE R0 n ≤ egloRSerrEConst R0 / (n : ℝ) := by
    refine le_trans hE ?_
    exact div_le_div_of_nonneg_left hConstNN hnPos (by rw [sq]; nlinarith)
  unfold egloRSvarB egloRSvarBConst
  rw [add_div]
  have h1 := mul_le_mul_of_nonneg_left hE1 (Nat.cast_nonneg (α := ℝ) (Fintype.card (Band1StateSig R0)))
  have hEq1 : 2 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ))) =
      2 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst) / (n : ℝ) := by ring
  have hEq2 : (Fintype.card (Band1StateSig R0) : ℝ) * (egloRSerrEConst R0 / (n : ℝ)) =
      (Fintype.card (Band1StateSig R0) : ℝ) * egloRSerrEConst R0 / (n : ℝ) := by ring
  linarith only [h1, hEq1, hEq2]

/-- Direct `L¹` and pointwise Band-1 step variation bound `≤ egloRSvarB R0 n` on every cell `c`. -/
lemma egloRS_band1SigProbStep_var_le {R0 M_dir n k : ℕ} (hn : 0 < n) (hM : 0 < M_dir)
    (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hk : k < Nat.floor (certMass * (n : ℝ))) (c : PaperRefinedCell R0) :
    (∑ σ : Band1StateSig R0, |band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ|) ≤
      egloRSvarB R0 n ∧
    (∀ σ : Band1StateSig R0, |band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ| ≤
      egloRSvarB R0 n) := by
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  have hCapNext : ∀ d : PaperBand1DirIdx R0, band1CumLoadStep M_dir n (k + 1) d.1 (c.band1Band d) ≤ 2 - egloRScCap :=
    fun d => le_trans (band1CumLoadStep_mono_step M_dir n d.1 (c.band1Band d) (Nat.succ_le_of_lt hk))
      (band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize d (c.band1Band d))
  have hRateLeL : ∀ d : PaperBand1DirIdx R0,
      band1TildeLambda M_dir (certStageOfStep n k) d.1 (c.band1Band d) ≤ certMaxStageRate :=
    fun d => band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n k) d.1 (c.band1Band d)
  have hR1Le : ∀ d : PaperBand1DirIdx R0,
      band1BlockTargetRate M_dir n k d.1 (c.band1Band d) ≤ certBand1RateConst / (n : ℝ) :=
    fun d => band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hk.le d (c.band1Band d)
  have hSum := sum_abs_band1SigProbStep_step_sub_le hn c egloRScCap_pos certMaxStageRate_pos_rs
    hCapNext hRateLeL hR1Le
  refine ⟨hSum, fun σ => le_trans ?_ hSum⟩
  exact Finset.single_le_sum (f := fun τ : Band1StateSig R0 =>
    |band1SigProbStep M_dir n (k + 1) c τ - band1SigProbStep M_dir n k c τ|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)

/-- Exact `prod3Rates` nonnegativity, per-step sum `≤ 1`, and cumulative sum `≤ 6 * D * certBand1RateConst`. -/
lemma prod3Rates_bounds {R0 M_dir n : ℕ} (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hRate1 : 3 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    (c₁ c₂ c₃ : PaperRefinedCell R0) :
    (∀ j < Nat.floor (certMass * (n : ℝ)),
      (∀ d : Fin 3 × PaperBand1DirIdx R0, 0 ≤ prod3Rates M_dir n j c₁ c₂ c₃ d) ∧
      (∑ d : Fin 3 × PaperBand1DirIdx R0, prod3Rates M_dir n j c₁ c₂ c₃ d ≤ 1)) ∧
    ((∑ j ∈ Finset.range (Nat.floor (certMass * (n : ℝ))),
        ∑ d : Fin 3 × PaperBand1DirIdx R0, prod3Rates M_dir n j c₁ c₂ c₃ d) ≤
      6 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  have hEachLe : ∀ j < Nat.floor (certMass * (n : ℝ)),
      ∑ d : Fin 3 × PaperBand1DirIdx R0, prod3Rates M_dir n j c₁ c₂ c₃ d ≤
        3 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) := fun j hj => by
    calc ∑ d : Fin 3 × PaperBand1DirIdx R0, prod3Rates M_dir n j c₁ c₂ c₃ d
        ≤ ∑ _d : Fin 3 × PaperBand1DirIdx R0, (certBand1RateConst / (n : ℝ)) := by
          refine Finset.sum_le_sum fun ⟨i, d⟩ _ => ?_
          fin_cases i <;> exact band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le d _
      _ = (Fintype.card (Fin 3 × PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 3 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) := by
          rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; push_cast; ring
  constructor
  · intro j hj
    refine ⟨fun ⟨i, d⟩ => by fin_cases i <;> exact band1BlockTargetRate_nonneg_sd _ _ _ _ _, ?_⟩
    refine le_trans (hEachLe j hj) ?_
    have hEq : 3 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) =
        (3 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst) / (n : ℝ) := by ring
    rw [hEq, div_le_one hnPos]; exact hRate1
  · have hNLe2n : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ certMass * (n : ℝ) :=
        Nat.floor_le (by unfold certMass; positivity)
      have h2 : certMass ≤ 2 := by unfold certMass; norm_num
      nlinarith
    calc ∑ j ∈ Finset.range (Nat.floor (certMass * (n : ℝ))),
            ∑ d : Fin 3 × PaperBand1DirIdx R0, prod3Rates M_dir n j c₁ c₂ c₃ d
        ≤ ∑ _j ∈ Finset.range (Nat.floor (certMass * (n : ℝ))),
            (3 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ))) :=
          Finset.sum_le_sum fun j hj => hEachLe j (Finset.mem_range.mp hj)
      _ = (Nat.floor (certMass * (n : ℝ)) : ℝ) *
            (3 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * (n : ℝ)) * (3 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hNLe2n (by have := certBand1RateConst_pos.le; positivity)
      _ = 6 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst := by
          field_simp [hnPos.ne']; ring

/-- Exact `prod2Rates` nonnegativity, per-step sum `≤ 1`, and cumulative sum `≤ 4 * D * certBand1RateConst`. -/
lemma prod2Rates_bounds {R0 M_dir n : ℕ} (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hRate1 : 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    (c₂ c₃ : PaperRefinedCell R0) :
    (∀ j < Nat.floor (certMass * (n : ℝ)),
      (∀ d : Fin 2 × PaperBand1DirIdx R0, 0 ≤ prod2Rates M_dir n j c₂ c₃ d) ∧
      (∑ d : Fin 2 × PaperBand1DirIdx R0, prod2Rates M_dir n j c₂ c₃ d ≤ 1)) ∧
    ((∑ j ∈ Finset.range (Nat.floor (certMass * (n : ℝ))),
        ∑ d : Fin 2 × PaperBand1DirIdx R0, prod2Rates M_dir n j c₂ c₃ d) ≤
      4 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  have hEachLe : ∀ j < Nat.floor (certMass * (n : ℝ)),
      ∑ d : Fin 2 × PaperBand1DirIdx R0, prod2Rates M_dir n j c₂ c₃ d ≤
        2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) := fun j hj => by
    calc ∑ d : Fin 2 × PaperBand1DirIdx R0, prod2Rates M_dir n j c₂ c₃ d
        ≤ ∑ _d : Fin 2 × PaperBand1DirIdx R0, (certBand1RateConst / (n : ℝ)) := by
          refine Finset.sum_le_sum fun ⟨i, d⟩ _ => ?_
          fin_cases i <;> exact band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le d _
      _ = (Fintype.card (Fin 2 × PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) := by
          rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; push_cast; ring
  constructor
  · intro j hj
    refine ⟨fun ⟨i, d⟩ => by fin_cases i <;> exact band1BlockTargetRate_nonneg_sd _ _ _ _ _, ?_⟩
    refine le_trans (hEachLe j hj) ?_
    have hEq : 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) =
        (2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst) / (n : ℝ) := by ring
    rw [hEq, div_le_one hnPos]; exact hRate1
  · have hNLe2n : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ certMass * (n : ℝ) :=
        Nat.floor_le (by unfold certMass; positivity)
      have h2 : certMass ≤ 2 := by unfold certMass; norm_num
      nlinarith
    calc ∑ j ∈ Finset.range (Nat.floor (certMass * (n : ℝ))),
            ∑ d : Fin 2 × PaperBand1DirIdx R0, prod2Rates M_dir n j c₂ c₃ d
        ≤ ∑ _j ∈ Finset.range (Nat.floor (certMass * (n : ℝ))),
            (2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ))) :=
          Finset.sum_le_sum fun j hj => hEachLe j (Finset.mem_range.mp hj)
      _ = (Nat.floor (certMass * (n : ℝ)) : ℝ) *
            (2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * (n : ℝ)) * (2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hNLe2n (by have := certBand1RateConst_pos.le; positivity)
      _ = 4 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst := by
          field_simp [hnPos.ne']; ring

/-- One-step `α_tot * ln n ≤ egloRSDeltaMax` and `qSl(j, c) / qSl(j + 1, c) ≤ 2` on `certScheduleBaseActual`. -/
lemma eglo_qSl_step_le_and_ratio_le_two {n M_dir RB2 : ℕ} (hn3 : 3 ≤ n)
    (hDel3 : 3 * egloRSDeltaMax certScheduleBaseActual.C0 certScheduleBaseActual.eta1 n ≤ 1)
    (j : ℕ) (hj : j ≤ Nat.floor (certMass * (n : ℝ)))
    (c : PaperRefinedCell certScheduleBaseActual.R0) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let qSl := fun t => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t c
    (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c -
     concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c) * Real.log (n : ℝ) ≤
      egloRSDeltaMax p.C0 p.eta1 n ∧
    qSl j / qSl (j + 1) ≤ 2 := by
  intro p hn qSl
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnGe1
  have hΔ := concreteAlphaTotGen_step_le hn3 p.R0 M_dir RB2 (C0 := p.C0) (uMax := p.uMax) (eta1 := p.eta1) hj c
  have hLipN : certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ certAlphaDiscStepLip :=
    div_le_self (by unfold certAlphaDiscStepLip; norm_num) (by linarith only [hnGe1])
  have hΔLe : (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
      (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c -
    concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
      (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c) * Real.log (n : ℝ) ≤
      egloRSDeltaMax p.C0 p.eta1 n := by
    refine le_trans hΔ ?_
    unfold egloRSDeltaMax; dsimp only [p]; rw [certScheduleBaseActual_uMax]
    exact mul_le_mul_of_nonneg_right (by linarith only [hLipN]) (div_nonneg hLogNN hnPos.le)
  have hD0 : 0 ≤ egloRSDeltaMax p.C0 p.eta1 n := by
    unfold egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip
    have := p.C0_pos.le; have := p.eta1_pos.le; positivity
  have hΔLe1 : (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
      (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c -
    concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
      (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c) * Real.log (n : ℝ) ≤ 1 := by
    linarith only [hΔLe, hDel3, hD0]
  have hRatRaw := (concreteQSlHatGen_step_ratio_le hn3 p.R0 M_dir RB2 p.C0_pos.le
    (by dsimp only [p]; rw [certScheduleBaseActual_uMax]; norm_num) p.eta1_pos.le j c hΔLe1).2.2.2.2.2
  dsimp only at hRatRaw
  exact ⟨hΔLe, by linarith only [hRatRaw, hΔLe, hDel3]⟩

/-- Uniform boundary-term bound used to discharge `hBdySmall` in `eglo_openWt2_le_of_not_egloQ`,
    `eglo_openWt1_le_of_not_egloQ`, `egloWhRho_step_abs_le`, and `egloWhRhoHat_step_abs_le`,
    and also to bound `∑ ij, egloT2 ≤ M_T2` for `S_k / Ŝ_k`. -/
lemma eglo_bdyBracket_le {n : ℕ} (hn3 : 3 ≤ n)
    (hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ))
    (hMLe2Pow : (egloMicroGridM certScheduleBaseActual n : ℝ) ≤ 2 * (n : ℝ) ^ (certScheduleBaseActual.eta1 / 3))
    (hMLeN : egloMicroGridM certScheduleBaseActual n ≤ n)
    (hRB2Lo : (n : ℝ) ^ certScheduleBaseActual.eta1 / 2 ≤ ((Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℕ) : ℝ)) :
    let p := certScheduleBaseActual
    let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
    let m := egloMicroGridM p n
    let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
    2 * (24 * egloRScale n m) +
      egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) *
        (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2)) ≤
      (48 + 64 * (K_bdy : ℝ)) * egloRScale n m := by
  intro p RB2 m K_bdy
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hm : 0 < m := egloMicroGridM_pos p n
  have hTerm1 : (m : ℝ) * (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ))) ≤
      32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
    have hMulNat : m * (n / m + 1) ≤ 2 * n := by
      have h1 : m * (n / m) ≤ n := Nat.mul_div_le n m
      have h2 : m * (n / m + 1) = m * (n / m) + m := by rw [mul_add, mul_one]
      have hmn : m ≤ n := hMLeN
      omega
    have hMulR : (m : ℝ) * ((n / m + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hMulNat
    have hLog1 : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith only [hLogGe2]
    calc (m : ℝ) * (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)))
        = 8 * (n : ℝ) * ((m : ℝ) * ((n / m + 1 : ℕ) : ℝ)) * (1 + Real.log (n : ℝ)) := by ring
      _ ≤ 8 * (n : ℝ) * (2 * (n : ℝ)) * (2 * Real.log (n : ℝ)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hMulR (by positivity)) hLog1 (by positivity) (by positivity)
      _ = 32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by ring
  have hTerm2 : (m : ℝ) * (4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) ≤ 32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
    have hPowPos : 0 < (n : ℝ) ^ p.eta1 := Real.rpow_pos_of_pos hnPos _
    have hRB2Pos : 0 < (RB2 : ℝ) := lt_of_lt_of_le (by positivity) hRB2Lo
    have hDiv : (n : ℝ) / (RB2 : ℝ) ≤ 2 * (n : ℝ) ^ (1 - p.eta1) := by
      have hEq : 2 * (n : ℝ) ^ (1 - p.eta1) = (n : ℝ) / ((n : ℝ) ^ p.eta1 / 2) := by
        rw [Real.rpow_sub hnPos, Real.rpow_one]; field_simp [hPowPos.ne']
      rw [hEq]; exact div_le_div_of_nonneg_left hnPos.le (by positivity) hRB2Lo
    have hSq : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ 4 * (n : ℝ) ^ (2 - 2 * p.eta1) := by
      have h1 := pow_le_pow_left₀ (div_nonneg hnPos.le hRB2Pos.le) hDiv 2
      have hEq : (2 * (n : ℝ) ^ (1 - p.eta1)) ^ 2 = 4 * (n : ℝ) ^ (2 - 2 * p.eta1) := by
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
          ← Real.rpow_natCast ((n : ℝ) ^ (1 - p.eta1)) 2, ← Real.rpow_mul hnPos.le]
        congr 2; push_cast; ring
      rwa [hEq] at h1
    have hPowLe : (n : ℝ) ^ (p.eta1 / 3) * (n : ℝ) ^ (2 - 2 * p.eta1) ≤ (n : ℝ) ^ 2 := by
      rw [← Real.rpow_add hnPos, ← Real.rpow_natCast (n : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hnGe1 (by push_cast; linarith only [p.eta1_pos])
    have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hLogGe2]
    calc (m : ℝ) * (4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2)
        ≤ (2 * (n : ℝ) ^ (p.eta1 / 3)) * (4 * (4 * (n : ℝ) ^ (2 - 2 * p.eta1))) :=
          mul_le_mul hMLe2Pow (mul_le_mul_of_nonneg_left hSq (by norm_num)) (by positivity) (by positivity)
      _ = 32 * ((n : ℝ) ^ (p.eta1 / 3) * (n : ℝ) ^ (2 - 2 * p.eta1)) := by ring
      _ ≤ 32 * ((n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hPowLe (by norm_num)
      _ = 32 * ((n : ℝ) ^ 2) * 1 := (mul_one _).symm
      _ ≤ 32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hLogGe1 (by positivity)
  have hInner : (m : ℝ) * (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) ≤
      64 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
    rw [mul_add]; linarith only [hTerm1, hTerm2]
  have hSc0 : 0 ≤ egloScaleB n m := (egloScaleB_pos n m).le
  have hMul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInner (Nat.cast_nonneg (α := ℝ) K_bdy)) hSc0
  have hEq : egloScaleB n m * ((K_bdy : ℝ) * (64 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) =
      64 * (K_bdy : ℝ) * egloRScale n m := by unfold egloRScale; ring
  have hEq2 : egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) *
        (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2)) =
      egloScaleB n m * ((K_bdy : ℝ) * ((m : ℝ) *
        (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2))) := by ring
  linarith only [hMul, hEq, hEq2]

/-- Uniform bound `∑ ij, egloT2 ≤ (48 + 64 * K_bdy) * n² * ln n` (used as `M_T2` in `S_k / Ŝ_k`). -/
lemma eglo_sum_T2_le_const_sq_log {n M_dir : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir)
    (hRB2Pos : 1 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
    (hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ))
    (hMLe2Pow : (egloMicroGridM certScheduleBaseActual n : ℝ) ≤ 2 * (n : ℝ) ^ (certScheduleBaseActual.eta1 / 3))
    (hMLeN : egloMicroGridM certScheduleBaseActual n ≤ n)
    (hRB2Lo : (n : ℝ) ^ certScheduleBaseActual.eta1 / 2 ≤ ((Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℕ) : ℝ))
    (hScaleRatio : egloScaleB n (egloMicroGridM certScheduleBaseActual n) ≤
      2 * (((n / egloMicroGridM certScheduleBaseActual n) ^ 2 : ℕ) : ℝ))
    (c₁ c₂ : PaperRefinedCell certScheduleBaseActual.R0)
    (B₃ : MicroSubCell certScheduleBaseActual.R0 (egloMicroGridM certScheduleBaseActual n)) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
    (∑ ij : Fin m × Fin m, egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ≤
      (48 + 64 * (K_bdy : ℝ)) * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
  intro p hn RB2 m hm K_bdy
  have hScPos : 0 < egloScaleB n m := egloScaleB_pos n m
  have hS := egloScaleB_sum_egloT2_le (by omega : 2 ≤ n) hM hRB2Pos hm hScaleRatio c₁ c₂ B₃
  have hBT := egloBTrip_le_24_egloRScale M_dir hn3 hRB2Pos hm c₁ c₂ B₃
  have hBr := eglo_bdyBracket_le hn3 hLogGe2 hMLe2Pow hMLeN hRB2Lo
  have hComb : egloScaleB n m * (∑ ij : Fin m × Fin m, egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ≤
      egloScaleB n m * ((48 + 64 * (K_bdy : ℝ)) * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) := by
    have hEq : (48 + 64 * (K_bdy : ℝ)) * egloRScale n m =
        egloScaleB n m * ((48 + 64 * (K_bdy : ℝ)) * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) := by
      unfold egloRScale; ring
    linarith only [hS, hBT, hBr, hEq]
  exact le_of_mul_le_mul_left hComb hScPos

/-- Discharges `hBdySmall` from `egloCQ * n^{-0.15 η₁} * (48 + 64 * K_bdy) ≤ 64`. -/
lemma eglo_hBdySmall_of_bound (q : certScheduleBaseActual.DEMParams) {n j : ℕ} (hn3 : 3 ≤ n)
    (hj : j ≤ Nat.floor (certMass * (n : ℝ)))
    (hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ))
    (hMLe2Pow : (egloMicroGridM certScheduleBaseActual n : ℝ) ≤ 2 * (n : ℝ) ^ (certScheduleBaseActual.eta1 / 3))
    (hMLeN : egloMicroGridM certScheduleBaseActual n ≤ n)
    (hRB2Lo : (n : ℝ) ^ certScheduleBaseActual.eta1 / 2 ≤ ((Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℕ) : ℝ))
    (hCal :
      let p := certScheduleBaseActual
      let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
      egloCQ p q n * ((n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1)) * (48 + 64 * (K_bdy : ℝ)) ≤ 64) :
    let p := certScheduleBaseActual
    let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
    let m := egloMicroGridM p n
    let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
    egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) *
      (2 * (24 * egloRScale n m) +
        egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) *
          (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2))) ≤
      64 * egloRScale n m := by
  intro p RB2 m K_bdy
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hBr := eglo_bdyBracket_le hn3 hLogGe2 hMLe2Pow hMLeN hRB2Lo
  have hEHi := (egloEClock_bounds p (by omega : 1 < n) le_rfl hj).2.1
  have hEPow : (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ (n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1) := by
    calc (egloEClock p n j) ^ ((6 : ℝ) / 5)
        ≤ ((n : ℝ) ^ (-(p.eta1 / 8))) ^ ((6 : ℝ) / 5) :=
          Real.rpow_le_rpow (egloEClock_pos p n j).le hEHi (by norm_num)
      _ = (n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1) := by
          rw [← Real.rpow_mul hnPos.le]; congr 1; ring
  have hcQPos : 0 < egloCQ p q n := egloCQ_pos p q (by omega)
  have hRPos : 0 < egloRScale n m := egloRScale_pos (by omega) m
  calc egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * _
      ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * ((48 + 64 * (K_bdy : ℝ)) * egloRScale n m) :=
        mul_le_mul_of_nonneg_left hBr (mul_nonneg hcQPos.le (Real.rpow_nonneg (egloEClock_pos p n j).le _))
    _ = (egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * (48 + 64 * (K_bdy : ℝ))) * egloRScale n m := by ring
    _ ≤ (egloCQ p q n * ((n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1)) * (48 + 64 * (K_bdy : ℝ))) * egloRScale n m :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEPow hcQPos.le) (by positivity)) hRPos.le
    _ ≤ 64 * egloRScale n m := mul_le_mul_of_nonneg_right hCal hRPos.le

/-- Exact lower & upper clock-power identities on `[0, N]`:
    `(egloEClock p n j)^{6/5} ≥ n^{-0.30 η₁}` and `egloEClock p n j ≤ n^{0.05 η₁} * (egloEClock p n j)^{6/5}`
    and `(egloEClock p n j)^2 ≤ n^{-0.10 η₁} * (egloEClock p n j)^{6/5}`. -/
lemma egloEClock_rpow_sixfifths_bounds {n j : ℕ} (hn3 : 3 ≤ n)
    (hj : j ≤ Nat.floor (certMass * (n : ℝ))) :
    let p := certScheduleBaseActual
    (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) ≤ (egloEClock p n j) ^ ((6 : ℝ) / 5) ∧
    egloEClock p n j ≤ (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5) ∧
    (egloEClock p n j) ^ 2 ≤ (n : ℝ) ^ (-(10 / 100 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
  intro p
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hB := egloEClock_bounds p (by omega : 1 < n) le_rfl hj
  have hEPos : 0 < egloEClock p n j := egloEClock_pos p n j
  have hLo : (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) ≤ (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
    calc (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1)
        = ((n : ℝ) ^ (-(p.eta1 / 4))) ^ ((6 : ℝ) / 5) := by
          rw [← Real.rpow_mul hnPos.le]; congr 1; ring
      _ ≤ (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hnPos.le _) hB.1 (by norm_num)
  have hMid : egloEClock p n j ≤ (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
    have hInv : (egloEClock p n j) ^ (-(1 / 5 : ℝ)) ≤ (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) := by
      have hNeg := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hnPos _) hB.1 (by norm_num : (-(1 / 5 : ℝ)) ≤ 0)
      have hEq : ((n : ℝ) ^ (-(p.eta1 / 4))) ^ (-(1 / 5 : ℝ)) = (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) := by
        rw [← Real.rpow_mul hnPos.le]; congr 1; ring
      rwa [hEq] at hNeg
    calc egloEClock p n j
        = (egloEClock p n j) ^ (-(1 / 5 : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
          rw [← Real.rpow_add hEPos]; norm_num
      _ ≤ (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right hInv (Real.rpow_nonneg hEPos.le _)
  have hSq : (egloEClock p n j) ^ 2 ≤ (n : ℝ) ^ (-(10 / 100 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
    have hFour : (egloEClock p n j) ^ ((4 : ℝ) / 5) ≤ (n : ℝ) ^ (-(10 / 100 : ℝ) * p.eta1) := by
      calc (egloEClock p n j) ^ ((4 : ℝ) / 5)
          ≤ ((n : ℝ) ^ (-(p.eta1 / 8))) ^ ((4 : ℝ) / 5) :=
            Real.rpow_le_rpow hEPos.le hB.2.1 (by norm_num)
        _ = (n : ℝ) ^ (-(10 / 100 : ℝ) * p.eta1) := by
            rw [← Real.rpow_mul hnPos.le]; congr 1; ring
    calc (egloEClock p n j) ^ 2
        = (egloEClock p n j) ^ ((4 : ℝ) / 5) * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
          rw [← Real.rpow_add hEPos, ← Real.rpow_natCast]; congr 1; norm_num
      _ ≤ (n : ℝ) ^ (-(10 / 100 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right hFour (Real.rpow_nonneg hEPos.le _)
  exact ⟨hLo, hMid, hSq⟩

/-- `1 ≤ egloCR n` for all `n ≥ 3`. -/
lemma egloCR_ge_one {n : ℕ} (hn3 : 3 ≤ n) : (1 : ℝ) ≤ egloCR n := by
  unfold egloCR; exact one_le_pow₀ (egloL_ge_one hn3)

/-- `1 ≤ egloCS p q n` for all `n ≥ 3`. -/
lemma egloCS_ge_one (p : ScheduleBase) (q : p.DEMParams) {n : ℕ} (hn3 : 3 ≤ n) :
    (1 : ℝ) ≤ egloCS p q n :=
  le_trans (egloCR_ge_one hn3) (egloCR_le_egloCS p q (by omega)).1

/-- Explicit `B_norm` and `A_step` definitions for Sub-tails 4 & 5 (`R_k` and `R̂_k`). -/
noncomputable def egloRSBnormR (M_dir n : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let m := egloMicroGridM p n
  let B_aff := egloRSBaff p.R0 M_dir p.C0 p.eta1 n
  let Δ_max := egloRSDeltaMax p.C0 p.eta1 n
  let varB := egloRSvarB p.R0 n
  616 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * B_aff + (72 * Δ_max + 24 * varB) * (64 * egloRScale n m)

noncomputable def egloRSAstepR (n : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let m := egloMicroGridM p n
  let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
  let R1_max : ℝ := certBand1RateConst / (n : ℝ)
  let H_sl_max : ℝ := egloRSHslMax p.C0 p.eta1 n
  let P_thin_max : ℝ := egloRSPthinMax p.C0 p.eta1 n
  let Δ_max := egloRSDeltaMax p.C0 p.eta1 n
  let varB := egloRSvarB p.R0 n
  (42 * (D_r * R1_max + H_sl_max + P_thin_max) + 72 * Δ_max + 24 * varB) * (64 * egloRScale n m)

/-! ### 2. Tail Bound Definitions & Convergence for Sub-Tails 4–5 (`R_k` and `R̂_k`) -/

/-- Explicit vanishing tail bound for Sub-tail 4 (`ruleGloEgloR`). -/
noncomputable def egloRSRTailBound (p : ScheduleBase) (M_dir n : ℕ) : ℝ :=
  let K3 : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3
  let card3 : ℝ := (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
  (2 * K3 * card3) * ((n : ℝ) ^ 2) * Real.exp (-((n : ℝ) ^ ((20 / 100 : ℝ) * p.eta1))) +
  (12 * K3 * card3) * ((n : ℝ) ^ 3) * Real.exp (-((Real.log (n : ℝ)) ^ 2))

lemma egloRSRTailBound_nonneg (p : ScheduleBase) (M_dir n : ℕ) :
    0 ≤ egloRSRTailBound p M_dir n := by
  unfold egloRSRTailBound; positivity

theorem tendsto_egloRSRTailBound_zero (p : ScheduleBase) (M_dir : ℕ) :
    Tendsto (egloRSRTailBound p M_dir) atTop (nhds 0) := by
  have h1 := tendsto_poly_mul_exp_neg_rpow_zero
    (2 * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) *
      (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) 2
    (show (0 : ℝ) < (20 / 100 : ℝ) * p.eta1 by have := p.eta1_pos; positivity)
  have h2 := tendsto_poly_mul_exp_neg_sq_log_zero
    (12 * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) *
      (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) 3
  unfold egloRSRTailBound; dsimp only
  simpa only [add_zero] using h1.add h2

/-- Explicit vanishing tail bound for Sub-tail 5 (`ruleGloEgloRHat`). -/
noncomputable def egloRSRHatTailBound (p : ScheduleBase) (M_dir D₀ n : ℕ) : ℝ :=
  let K3 : ℝ := 2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)
  let card3 : ℝ := (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
  (2 * K3 * card3) * ((n : ℝ) ^ 2) * Real.exp (-((n : ℝ) ^ ((20 / 100 : ℝ) * p.eta1))) +
  (12 * K3 * card3) * ((n : ℝ) ^ 3) * Real.exp (-((Real.log (n : ℝ)) ^ 2))

lemma egloRSRHatTailBound_nonneg (p : ScheduleBase) (M_dir D₀ n : ℕ) :
    0 ≤ egloRSRHatTailBound p M_dir D₀ n := by
  unfold egloRSRHatTailBound; positivity

theorem tendsto_egloRSRHatTailBound_zero (p : ScheduleBase) (M_dir D₀ : ℕ) :
    Tendsto (egloRSRHatTailBound p M_dir D₀) atTop (nhds 0) := by
  have h1 := tendsto_poly_mul_exp_neg_rpow_zero
    (2 * (2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)) *
      (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) 2
    (show (0 : ℝ) < (20 / 100 : ℝ) * p.eta1 by have := p.eta1_pos; positivity)
  have h2 := tendsto_poly_mul_exp_neg_sq_log_zero
    (12 * (2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)) *
      (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) 3
  unfold egloRSRHatTailBound; dsimp only
  simpa only [add_zero] using h1.add h2

/-! ### 3. Shared Asymptotic Calibration for Sub-Tails 4–5 (`exists_N_egloRS_R_calibrations`) -/

set_option maxHeartbeats 1200000 in
/-- **MASTER ASYMPTOTIC CALIBRATION FOR SUB-TAILS 4 & 5 (`R_k` and `R̂_k`)**:
    Proves all large-`n` numerical inequalities (`hRate1`, `hBdyCal`, `hInitRHat`, `hBiasR`,
    `hRatioR`, `hDriftR`, `hDriftRHat`) needed by `concretePaperSpecFull_egloR_tail_discharged`
    and `concretePaperSpecFull_egloRHat_tail_discharged`. -/
theorem exists_N_egloRS_R_calibrations
    {M_dir D₀ : ℕ} (hM : 0 < M_dir) (hD₀ : 0 < D₀)
    (q : certScheduleBaseActual.DEMParams)
    {c_cell C_stk : ℝ} (hcCellPos : 0 < c_cell) (hCstk : 0 ≤ C_stk) (A_stk : ℕ) :
    let p := certScheduleBaseActual
    let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
    let card1D : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
    let card2D : ℝ := card1D ^ 2
    let card3 : ℝ := (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
    let R_tot_3 : ℝ := 6 * D_r * certBand1RateConst
    let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
    let C_col : ℝ := ((16 + 2 * Fintype.card (PaperBand1DirIdx p.R0)) * (4 * max 1 p.R0 * D₀ + 1) : ℕ)
    let C_blk : ℝ := ((D₀ ^ 2 * (57 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)) : ℕ) : ℝ)
    ∃ N_R : ℕ, 3 ≤ N_R ∧ ∀ n ≥ N_R,
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let m := egloMicroGridM p n
      let qSl_min : ℝ := Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))
      let qDen_min : ℝ := qSl_min ^ 3
      let M_abs_R : ℝ := 10 * ((n : ℝ) ^ 6)
      let p_bad_R : ℝ := 6 * Real.exp (-((Real.log (n : ℝ)) ^ 2))
      let B_norm_R : ℝ := egloRSBnormR M_dir n
      let A_step_R : ℝ := egloRSAstepR n
      let lam_R : ℝ := (1 / (8 * (1 + 2 * R_tot_3) * card3)) *
        egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m
      let R_F : ℝ := (n : ℝ) ^ ((20 / 100 : ℝ) * p.eta1)
      -- Prerequisite base bounds (satisfied for `n ≥ N_cal`):
      (1 ≤ RB2 ∧ (n : ℝ) ^ p.eta1 / 2 ≤ (RB2 : ℝ) ∧ (RB2 : ℝ) ≤ (n : ℝ) ^ p.eta1 ∧
       (2 : ℝ) ≤ Real.log (n : ℝ) ∧
       (n : ℝ) ^ (p.eta1 / 3) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) ∧ m ≤ n ∧
       egloScaleB n m ≤ 4 * ((n : ℝ) ^ 2) ∧ egloScaleB n m ≤ 2 * (((n / m) ^ 2 : ℕ) : ℝ)) →
      -- (1) Rate sum per step ≤ 1 & `hBdyCal`:
      (3 * D_r * certBand1RateConst ≤ (n : ℝ)) ∧
      (egloCQ p q n * ((n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1)) * (48 + 64 * (K_bdy : ℝ)) ≤ 64) ∧
      -- (2) `R̂_k` initial discrepancy ≤ `(1/4) * c_R * e(0)^{6/5} * egloRScale`:
      (2 * C_col * (n : ℝ) * ((2 * (n / RB2) + 1 : ℕ) : ℝ) * egloScaleB n m +
       (C_col + C_blk * (3 : ℝ)) * ((n / m + 1 : ℕ) : ℝ) *
         (8 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) +
       2 * (m : ℝ) ^ 2 * (C_blk * (3 : ℝ) * ((n / m + 1 : ℕ) : ℝ)) *
         (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) ≤
       (1 / 4 : ℝ) * egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m) ∧
      -- (3) Truncation bias ≤ `(1/8) * c_R * e(0)^{6/5} * egloRScale`:
      ((1 + 2 * R_tot_3) * (card3 * ((N : ℝ) * (M_abs_R / qDen_min) * p_bad_R)) ≤
       (1 / 8 : ℝ) * egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m) ∧
      -- (4) Freedman variance-ratio bound:
      (R_F * (2 * (max 1 (N : ℝ) * (B_norm_R * A_step_R) + (2 * B_norm_R) * lam_R / 3)) ≤ lam_R ^ 2) ∧
      -- (5) Assembled 1-step drift cap (covers both `R_k` and `R̂_k` simultaneously!):
      (∀ j ≤ N,
        let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
        let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
        let p_col_max : ℝ := ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) *
            ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
          ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff) *
            ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))
        let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
        let M_cone : ℝ := (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)
        let R1_max : ℝ := certBand1RateConst / (n : ℝ)
        let H_sl_max : ℝ := egloRSHslMax p.C0 p.eta1 n
        let P_thin_max : ℝ := egloRSPthinMax p.C0 p.eta1 n
        let Δ_max : ℝ := egloRSDeltaMax p.C0 p.eta1 n
        let δ_Y_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j
        let ε_X_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j
        let osc_T3 : ℝ := (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)
        let osc_W : ℝ := 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))
        let D1 : ℕ := Fintype.card (PaperBand1DirIdx p.R0) + 1
        let D3 : ℕ := 3 * Fintype.card (PaperBand1DirIdx p.R0) + 3
        let pairCap1 : ℝ := 2 / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
        let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
        let errE : ℝ := egloRSerrE p.R0 n
        let varB : ℝ := egloRSvarB p.R0 n
        let e_single : ℝ := H_sl_max * P_thin_max + 2 * ((D1 : ℝ) ^ 3) * pairCap1 +
          (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δ_max ^ 2 + 2 * Δ_max * (D_r * R1_max)
        let B0 : ℝ := 64 * egloRScale n m
        let E_u : ℝ := (6 * card1D * e_single + card1D * errE) * B0
        (512 * egloRScale n m) *
          (card3 * (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap) +
           (3 / 2 : ℝ) * certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (3 * Δ_max) ^ 2 +
           18 * Δ_max * (D_r * R1_max)) +
        B0 * (3 * (card1D * errE) + 3 * varB ^ 2 + varB ^ 3) +
        3 * (E_u + (2 * (card1D * errE) + varB ^ 2) * (3 * B0) +
          (2 * varB + varB ^ 2) * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)) +
        3 * δ_Y_j * (2 * card2D * ε_X_j * (129 + max 1 ((D₀ : ℝ) ^ 2) + osc_W) + 2 * osc_T3 + 4 * osc_W) * egloRScale n m +
        72 * Δ_max * δ_Y_j * B0 ≤
          ((1 / 2 : ℝ) * p.c0) * egloCR n * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloRScale n m) := by
  intro p D_r card1D card2D card3 R_tot_3 K_bdy C_col C_blk
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hEtaSmall := certScheduleBaseActual_eta1_le_small
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hTol1 : 0 < 1 - certGloCoreRelTol := by linarith only [certGloCoreRelTol_le_quarter]
  have hCard3Pos : 0 < card3 := by
    dsimp only [card3]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hRtot0 : 0 ≤ R_tot_3 := by dsimp only [R_tot_3]; have := certBand1RateConst_pos.le; positivity
  let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
  have hcEffPos : 0 < c_qRef_eff := mul_pos hTol1 hcCellPos
  -- Threshold (1): `hRate1` and `hBdyCal`:
  let N_r1 : ℕ := max 3 (Nat.ceil (3 * D_r * certBand1RateConst) + 1)
  let C_cS : ℝ := (Nat.ceil (4 * q.Cstate / p.c0) : ℝ)
  have hCcS0 : 0 ≤ C_cS := Nat.cast_nonneg _
  obtain ⟨N_bdy, _, hNbdy⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_cS * (48 + 64 * (K_bdy : ℝ)) / 64) (δ := (15 / 100 : ℝ) * p.eta1) (by positivity) 25
  -- Threshold (2): `hInitRHat` (`n^{-0.70 η₁}` kills all 3 boundary terms):
  let C_init : ℝ := 10 * C_col + 144 * (C_col + 3 * C_blk) + 576 * C_blk
  obtain ⟨N_init, _, hNinit⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 4 * C_init) (δ := (70 / 100 : ℝ) * p.eta1) (by positivity) 0
  -- Threshold (3): `hBiasR` (`120 * (1 + 2 R_tot) * card3 * n^{10} * exp(-(ln n)^2) ≤ 1/8`):
  let C_bias : ℝ := 8 * (1 + 2 * R_tot_3) * card3 * 120
  obtain ⟨N_bias, _, hNbias⟩ := exists_N_poly_mul_exp_neg_sq_log_le_one C_bias 10
  -- Threshold (4): `hRatioR` (Freedman ratio at `R_F = n^{0.20 η₁}`):
  let C_aff : ℝ := egloRSBaffConst p.R0 M_dir p.C0 p.eta1
  have hCaffPos : 0 < C_aff := egloRSBaffConst_pos p.R0 M_dir hC0Pos.le hEtaPos.le
  let C_Δ : ℝ := 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip
  have hCΔPos : 0 < C_Δ := by dsimp only [C_Δ]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
  let C_varB : ℝ := egloRSvarBConst p.R0
  have hCvarB0 : 0 ≤ C_varB := by
    dsimp only [C_varB]; unfold egloRSvarBConst egloRSerrEConst
    have := certBand1RateConst_pos.le; have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity
  let C_Hsl : ℝ := 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + 1
  let C_Pth : ℝ := 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax
  let C_BR : ℝ := 616 * C_aff + 256 * (72 * C_Δ + 24 * C_varB)
  have hCBRPos : 0 < C_BR := by dsimp only [C_BR]; positivity
  let C_AR : ℝ := 64 * (42 * (D_r * certBand1RateConst + C_Hsl + C_Pth) + 72 * C_Δ + 24 * C_varB)
  have hCARPos : 0 < C_AR := by
    dsimp only [C_AR, C_Hsl, C_Pth]; unfold certAlphaDiscDerivMax
    have := certBand1RateConst_pos.le; positivity
  let c_lam : ℝ := 1 / (8 * (1 + 2 * R_tot_3) * card3)
  have hClamPos : 0 < c_lam := by dsimp only [c_lam]; positivity
  let C_rat : ℝ := 8 * (2 * C_BR * C_AR + (2 / 3 : ℝ) * C_BR * c_lam) / (c_lam ^ 2)
  obtain ⟨N_rat, _, hNrat⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_rat) (δ := (1 / 2 : ℝ)) (by norm_num) 24
  -- Threshold (5): `hDriftR` & `hDriftRHat`:
  let C_errE : ℝ := egloRSerrEConst p.R0
  have hCerrE0 : 0 ≤ C_errE := by
    dsimp only [C_errE]; unfold egloRSerrEConst; have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity
  let C_pc1 : ℝ := (4 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell
  let C_pc2 : ℝ := (6 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff
  let C_pc3 : ℝ := 4 / c_qRef_eff
  let C_lin : ℝ := certBand1RateConst + C_Hsl + C_Pth
  let C_pc : ℝ := C_pc1 + C_pc2 + C_pc3 + 4 * C_lin ^ 2
  let C_pc1s : ℝ := 2 / c_qRef_eff + 4 * C_lin ^ 2
  let D1 : ℕ := Fintype.card (PaperBand1DirIdx p.R0) + 1
  let D3 : ℕ := 3 * Fintype.card (PaperBand1DirIdx p.R0) + 3
  let C_es : ℝ := C_Hsl * C_Pth + 2 * ((D1 : ℝ) ^ 3) * C_pc1s + certAlphaDiscStepLip / 2 + C_Δ ^ 2 + 2 * C_Δ * (D_r * certBand1RateConst)
  let C_Eu : ℝ := (6 * card1D * C_es + card1D * C_errE) * 64
  let C_d1 : ℝ := 512 * (card3 * (3 * C_Hsl * C_Pth + 2 * ((D3 : ℝ) ^ 3) * C_pc) +
      (3 / 2 : ℝ) * certAlphaDiscStepLip + 9 * C_Δ ^ 2 + 18 * C_Δ * (D_r * certBand1RateConst)) +
    64 * (3 * card1D * C_errE + 3 * C_varB ^ 2 + C_varB ^ 3) +
    3 * (C_Eu + (2 * card1D * C_errE + C_varB ^ 2) * 192 +
      (2 * C_varB + C_varB ^ 2) * (C_Eu + (6 * D_r * certBand1RateConst + 6 * C_stk) * 64))
  obtain ⟨N_d1, _, hNd1⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_d1 / ((1 / 4 : ℝ) * p.c0)) (δ := (70 / 100 : ℝ) * p.eta1) (by positivity) (A_stk + 3)
  let C_d2 : ℝ := 3 * C_stk * (2 * card2D * C_stk * (133 + max 1 ((D₀ : ℝ) ^ 2)) + 14) + 72 * 64 * C_Δ * C_stk
  obtain ⟨N_d2, _, hNd2⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_d2 / ((1 / 4 : ℝ) * p.c0)) (δ := (15 / 1000 : ℝ) * p.eta1) (by positivity) (2 * A_stk + 1)
  let N_R : ℕ := max (max (max N_r1 N_bdy) (max N_init N_bias)) (max (max N_rat N_d1) (max N_d2 10))
  refine ⟨N_R, le_trans (le_max_left 3 _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro n hnGe N RB2 m qSl_min qDen_min M_abs_R p_bad_R B_norm_R A_step_R lam_R R_F hPre
  rcases hPre with ⟨hRB2Pos, hRB2Lo, hRB2Hi, hLogGe2, hMGePow, hMLe2Pow, hMLeN, hScaleLe4, hScaleRatio⟩
  have hnL : max (max N_r1 N_bdy) (max N_init N_bias) ≤ n := le_trans (le_max_left _ _) hnGe
  have hnR : max (max N_rat N_d1) (max N_d2 10) ≤ n := le_trans (le_max_right _ _) hnGe
  have hnR1 : N_r1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnL)
  have hnBdy : N_bdy ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnL)
  have hnInit : N_init ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnL)
  have hnBias : N_bias ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnL)
  have hnRat : N_rat ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR)
  have hnD1 : N_d1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR)
  have hnD2 : N_d2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnR)
  have hn10 : 10 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnR)
  have hn3 : 3 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hm : 0 < m := egloMicroGridM_pos p n
  have hScPos : 0 < egloScaleB n m := egloScaleB_pos n m
  have hRScPos : 0 < egloRScale n m := egloRScale_pos (by omega) m
  have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have h2 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith only [h1, h2, hnPos]
  have hCRGe1 : (1 : ℝ) ≤ egloCR n := egloCR_ge_one hn3
  have hCREq : egloCR n = (Real.log (n : ℝ)) ^ 20 := by
    unfold egloCR
    have hEq : (egloL n) ^ 40 = ((egloL n) ^ 2) ^ 20 := by ring
    rw [hEq, egloL_sq_eq_log hn1]
  have hCQEq : egloCQ p q n = C_cS * (Real.log (n : ℝ)) ^ 25 := by
    unfold egloCQ egloCS; dsimp only [C_cS]
    have h10 : (egloL n) ^ 10 = ((egloL n) ^ 2) ^ 5 := by ring
    rw [h10, egloL_sq_eq_log hn1, hCREq]; ring
  have hE0Bounds := egloEClock_rpow_sixfifths_bounds hn3 (Nat.zero_le _)
  -- (1a) `hRate1`:
  have hRate1 : 3 * D_r * certBand1RateConst ≤ (n : ℝ) := by
    have hGe : Nat.ceil (3 * D_r * certBand1RateConst) ≤ n := by
      have := le_trans (le_max_right 3 _) hnR1; omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hGe)
  -- (1b) `hBdyCal`:
  have hBdyCal : egloCQ p q n * ((n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1)) * (48 + 64 * (K_bdy : ℝ)) ≤ 64 := by
    rw [hCQEq]
    have hPowPos : 0 < (n : ℝ) ^ ((15 / 100 : ℝ) * p.eta1) := Real.rpow_pos_of_pos hnPos _
    have hNegEq : (n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1) = ((n : ℝ) ^ ((15 / 100 : ℝ) * p.eta1))⁻¹ := by
      rw [← Real.rpow_neg hnPos.le]; congr 1; ring
    rw [hNegEq]
    have hB := hNbdy n hnBdy
    have hEq : C_cS * Real.log (n : ℝ) ^ 25 * ((n : ℝ) ^ ((15 / 100 : ℝ) * p.eta1))⁻¹ * (48 + 64 * (K_bdy : ℝ)) =
        64 * ((C_cS * (48 + 64 * (K_bdy : ℝ)) / 64 * Real.log (n : ℝ) ^ 25) / (n : ℝ) ^ ((15 / 100 : ℝ) * p.eta1)) := by
      field_simp [hPowPos.ne']
    rw [hEq]
    have hDiv : (C_cS * (48 + 64 * (K_bdy : ℝ)) / 64 * Real.log (n : ℝ) ^ 25) / (n : ℝ) ^ ((15 / 100 : ℝ) * p.eta1) ≤ 1 :=
      (div_le_one hPowPos).mpr hB
    linarith only [hDiv]
  -- (2) `hInitRHat`:
  have hInitRHat :
      2 * C_col * (n : ℝ) * ((2 * (n / RB2) + 1 : ℕ) : ℝ) * egloScaleB n m +
      (C_col + C_blk * (3 : ℝ)) * ((n / m + 1 : ℕ) : ℝ) *
        (8 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) +
      2 * (m : ℝ) ^ 2 * (C_blk * (3 : ℝ) * ((n / m + 1 : ℕ) : ℝ)) *
        (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) ≤
      (1 / 4 : ℝ) * egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m := by
    have hRB2PosR : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2Pos
    have hDivRB2 : (n : ℝ) / (RB2 : ℝ) ≤ 2 * (n : ℝ) ^ (1 - p.eta1) := by
      have hPowPos : 0 < (n : ℝ) ^ p.eta1 := Real.rpow_pos_of_pos hnPos _
      have hEq : 2 * (n : ℝ) ^ (1 - p.eta1) = (n : ℝ) / ((n : ℝ) ^ p.eta1 / 2) := by
        rw [Real.rpow_sub hnPos, Real.rpow_one]; field_simp [hPowPos.ne']
      rw [hEq]; exact div_le_div_of_nonneg_left hnPos.le (by positivity) hRB2Lo
    have h1Le : (1 : ℝ) ≤ (n : ℝ) ^ (1 - p.eta1) := Real.one_le_rpow hnGe1 (by linarith only [hEtaSmall.1])
    have hT1 : 2 * C_col * (n : ℝ) * ((2 * (n / RB2) + 1 : ℕ) : ℝ) * egloScaleB n m ≤
        10 * C_col * (n : ℝ) ^ (-p.eta1) * egloRScale n m := by
      have hBr : ((2 * (n / RB2) + 1 : ℕ) : ℝ) ≤ 5 * (n : ℝ) ^ (1 - p.eta1) := by
        push_cast
        have hD : ((n / RB2 : ℕ) : ℝ) ≤ (n : ℝ) / (RB2 : ℝ) := Nat.cast_div_le
        linarith only [hD, hDivRB2, h1Le]
      have hPowEq : (n : ℝ) * (n : ℝ) ^ (1 - p.eta1) = (n : ℝ) ^ (-p.eta1) * ((n : ℝ) ^ 2) := by
        rw [show (n : ℝ) * (n : ℝ) ^ (1 - p.eta1) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 - p.eta1) by rw [Real.rpow_one],
          ← Real.rpow_add hnPos, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnPos]
        push_cast; congr 1; ring
      calc 2 * C_col * (n : ℝ) * ((2 * (n / RB2) + 1 : ℕ) : ℝ) * egloScaleB n m
          ≤ 2 * C_col * (n : ℝ) * (5 * (n : ℝ) ^ (1 - p.eta1)) * egloScaleB n m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBr (by dsimp only [C_col]; positivity)) hScPos.le
        _ = 10 * C_col * ((n : ℝ) * (n : ℝ) ^ (1 - p.eta1)) * egloScaleB n m := by ring
        _ = 10 * C_col * (n : ℝ) ^ (-p.eta1) * ((n : ℝ) ^ 2 * 1 * egloScaleB n m) := by rw [hPowEq]; ring
        _ ≤ 10 * C_col * (n : ℝ) ^ (-p.eta1) * egloRScale n m := by
            unfold egloRScale
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogGe1 (sq_nonneg _)) hScPos.le)
              (by dsimp only [C_col]; positivity)
    -- Bound `(n / m + 1) ≤ egloScaleB n m / (n / (2 * m))`:
    have hNMGe : (n : ℝ) / (2 * (n : ℝ) ^ (p.eta1 / 3)) ≤ ((n / m + 1 : ℕ) : ℝ) := by
      have hmPosR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have h1 : (n : ℝ) / (m : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) := by
        have hLt : n < (n / m + 1) * m := by
          have := Nat.div_add_mod n m; have := Nat.mod_lt n hm
          have hEq : (n / m + 1) * m = m * (n / m) + m := by ring
          omega
        exact (div_le_iff₀ hmPosR).mpr (by exact_mod_cast hLt.le)
      have h2 : (n : ℝ) / (2 * (n : ℝ) ^ (p.eta1 / 3)) ≤ (n : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_left hnPos.le hmPosR hMLe2Pow
      exact le_trans h2 h1
    have hNMLe : ((n / m + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (m : ℝ) := by
      have hmPosR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have h1 : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := Nat.cast_div_le
      have h2 : (1 : ℝ) ≤ (n : ℝ) / (m : ℝ) := (one_le_div hmPosR).mpr (by exact_mod_cast hMLeN)
      push_cast; rw [mul_div_assoc]; linarith only [h1, h2]
    have hInvNM : ((n / m + 1 : ℕ) : ℝ) ≤ (2 * (n : ℝ) ^ (p.eta1 / 3) / (n : ℝ)) * egloScaleB n m := by
      have hScEq : egloScaleB n m = ((n / m + 1 : ℕ) : ℝ) * ((n / m + 1 : ℕ) : ℝ) := by
        unfold egloScaleB; push_cast; rw [sq]
      rw [hScEq]
      have h1 : (1 : ℝ) ≤ (2 * (n : ℝ) ^ (p.eta1 / 3) / (n : ℝ)) * ((n / m + 1 : ℕ) : ℝ) := by
        have hP : 0 < 2 * (n : ℝ) ^ (p.eta1 / 3) := by positivity
        calc (1 : ℝ) = (2 * (n : ℝ) ^ (p.eta1 / 3) / (n : ℝ)) * ((n : ℝ) / (2 * (n : ℝ) ^ (p.eta1 / 3))) := by
              field_simp [hnPos.ne', hP.ne']
          _ ≤ (2 * (n : ℝ) ^ (p.eta1 / 3) / (n : ℝ)) * ((n / m + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hNMGe (by positivity)
      calc ((n / m + 1 : ℕ) : ℝ) = 1 * ((n / m + 1 : ℕ) : ℝ) := (one_mul _).symm
        _ ≤ ((2 * (n : ℝ) ^ (p.eta1 / 3) / (n : ℝ)) * ((n / m + 1 : ℕ) : ℝ)) * ((n / m + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ = (2 * (n : ℝ) ^ (p.eta1 / 3) / (n : ℝ)) * (((n / m + 1 : ℕ) : ℝ) * ((n / m + 1 : ℕ) : ℝ)) := by ring
    have hSqRB2 : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ 4 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
      have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2Pos
      have h1 : (n : ℝ) / (RB2 : ℝ) ≤ (n : ℝ) := div_le_self hnPos.le hRB2Ge1
      have h2 := pow_le_pow_left₀ (div_nonneg hnPos.le hRB2PosR.le) h1 2
      nlinarith only [h2, hLogGe2, sq_nonneg (n : ℝ)]
    have hPowSmall : (n : ℝ) ^ (p.eta1 / 3) / (n : ℝ) ≤ (n : ℝ) ^ (-p.eta1) := by
      rw [show (n : ℝ) ^ (p.eta1 / 3) / (n : ℝ) = (n : ℝ) ^ (p.eta1 / 3 - 1) by
          rw [Real.rpow_sub hnPos, Real.rpow_one]]
      exact Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hEtaSmall.1])
    have hT2 : (C_col + C_blk * (3 : ℝ)) * ((n / m + 1 : ℕ) : ℝ) *
        (8 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) ≤
        144 * (C_col + 3 * C_blk) * (n : ℝ) ^ (-p.eta1) * egloRScale n m := by
      have hBr : 8 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤
          32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
        have h1 : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith only [hLogGe2]
        nlinarith only [h1, hSqRB2, sq_nonneg (n : ℝ)]
      have hNM2 : ((n / m + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (-p.eta1) * egloScaleB n m := by
        refine le_trans hInvNM (mul_le_mul_of_nonneg_right ?_ hScPos.le)
        have hEq : 2 * (n : ℝ) ^ (p.eta1 / 3) / (n : ℝ) = 2 * ((n : ℝ) ^ (p.eta1 / 3) / (n : ℝ)) := by ring
        rw [hEq]; linarith only [hPowSmall]
      calc (C_col + C_blk * (3 : ℝ)) * ((n / m + 1 : ℕ) : ℝ) * _
          ≤ (C_col + C_blk * (3 : ℝ)) * (2 * (n : ℝ) ^ (-p.eta1) * egloScaleB n m) *
              (32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNM2 (by dsimp only [C_col, C_blk]; positivity))
              hBr (by positivity) (by dsimp only [C_col, C_blk]; positivity)
        _ = 64 * (C_col + 3 * C_blk) * (n : ℝ) ^ (-p.eta1) * egloRScale n m := by unfold egloRScale; ring
        _ ≤ 144 * (C_col + 3 * C_blk) * (n : ℝ) ^ (-p.eta1) * egloRScale n m := by
            have hNN : 0 ≤ (C_col + 3 * C_blk) * (n : ℝ) ^ (-p.eta1) * egloRScale n m := by
              dsimp only [C_col, C_blk]; positivity
            linarith only [hNN,
              show 64 * (C_col + 3 * C_blk) * (n : ℝ) ^ (-p.eta1) * egloRScale n m =
                64 * ((C_col + 3 * C_blk) * (n : ℝ) ^ (-p.eta1) * egloRScale n m) by ring,
              show 144 * (C_col + 3 * C_blk) * (n : ℝ) ^ (-p.eta1) * egloRScale n m =
                144 * ((C_col + 3 * C_blk) * (n : ℝ) ^ (-p.eta1) * egloRScale n m) by ring]
    have hT3 : 2 * (m : ℝ) ^ 2 * (C_blk * (3 : ℝ) * ((n / m + 1 : ℕ) : ℝ)) *
        (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) ≤
        576 * C_blk * (n : ℝ) ^ (-p.eta1) * egloRScale n m := by
      have hmPosR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hScLo : (n : ℝ) ^ 2 / (4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) ≤ egloScaleB n m := by
        have hEq : egloScaleB n m = ((n / m + 1 : ℕ) : ℝ) ^ 2 := by unfold egloScaleB; push_cast; rfl
        rw [hEq]
        have h1 := pow_le_pow_left₀ (by positivity) hNMGe 2
        have hE2 : ((n : ℝ) / (2 * (n : ℝ) ^ (p.eta1 / 3))) ^ 2 = (n : ℝ) ^ 2 / (4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) := by
          rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
            ← Real.rpow_natCast ((n : ℝ) ^ (p.eta1 / 3)) 2, ← Real.rpow_mul hnPos.le]
          congr 3; push_cast; ring
        rwa [hE2] at h1
      have hM2NM : (m : ℝ) ^ 2 * ((n / m + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNMLe 2
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (m : ℝ))
        have hEq : (m : ℝ) ^ 2 * (2 * (n : ℝ) / (m : ℝ)) ^ 2 = 4 * (n : ℝ) ^ 2 := by
          field_simp [hmPosR.ne']; ring
        rwa [hEq] at h2
      have hM2NM1 : (m : ℝ) ^ 2 * ((n / m + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (1 + p.eta1 / 3) := by
        calc (m : ℝ) ^ 2 * ((n / m + 1 : ℕ) : ℝ)
            ≤ (m : ℝ) ^ 2 * (2 * (n : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left hNMLe (sq_nonneg _)
          _ = 2 * (n : ℝ) * (m : ℝ) := by field_simp [hmPosR.ne']
          _ ≤ 2 * (n : ℝ) * (2 * (n : ℝ) ^ (p.eta1 / 3)) := mul_le_mul_of_nonneg_left hMLe2Pow (by positivity)
          _ = 4 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (p.eta1 / 3)) := by rw [Real.rpow_one]; ring
          _ = 4 * (n : ℝ) ^ (1 + p.eta1 / 3) := by rw [← Real.rpow_add hnPos]
      have hPartA : 2 * (m : ℝ) ^ 2 * (C_blk * 3 * ((n / m + 1 : ℕ) : ℝ)) *
          (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ))) ≤
          384 * C_blk * (n : ℝ) ^ 3 * Real.log (n : ℝ) := by
        have h1 : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith only [hLogGe2]
        calc _ = 48 * C_blk * (n : ℝ) * ((m : ℝ) ^ 2 * ((n / m + 1 : ℕ) : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) := by ring
          _ ≤ 48 * C_blk * (n : ℝ) * (4 * (n : ℝ) ^ 2) * (2 * Real.log (n : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hM2NM (by dsimp only [C_blk]; positivity))
                h1 (by positivity) (by dsimp only [C_blk]; positivity)
          _ = 384 * C_blk * (n : ℝ) ^ 3 * Real.log (n : ℝ) := by ring
      have hPartB : 2 * (m : ℝ) ^ 2 * (C_blk * 3 * ((n / m + 1 : ℕ) : ℝ)) *
          (4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) ≤
          384 * C_blk * (n : ℝ) ^ (3 - (5 / 3 : ℝ) * p.eta1) * Real.log (n : ℝ) := by
        have hSqR : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ 4 * (n : ℝ) ^ (2 - 2 * p.eta1) := by
          have h1 := pow_le_pow_left₀ (div_nonneg hnPos.le hRB2PosR.le) hDivRB2 2
          have hE : (2 * (n : ℝ) ^ (1 - p.eta1)) ^ 2 = 4 * (n : ℝ) ^ (2 - 2 * p.eta1) := by
            rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
              ← Real.rpow_natCast ((n : ℝ) ^ (1 - p.eta1)) 2, ← Real.rpow_mul hnPos.le]
            congr 2; push_cast; ring
          rwa [hE] at h1
        have hPowEq : (n : ℝ) ^ (1 + p.eta1 / 3) * (n : ℝ) ^ (2 - 2 * p.eta1) =
            (n : ℝ) ^ (3 - (5 / 3 : ℝ) * p.eta1) := by
          rw [← Real.rpow_add hnPos]; congr 1; ring
        calc _ = 24 * C_blk * ((m : ℝ) ^ 2 * ((n / m + 1 : ℕ) : ℝ)) * ((n : ℝ) / (RB2 : ℝ)) ^ 2 := by ring
          _ ≤ 24 * C_blk * (4 * (n : ℝ) ^ (1 + p.eta1 / 3)) * (4 * (n : ℝ) ^ (2 - 2 * p.eta1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hM2NM1 (by dsimp only [C_blk]; positivity))
                hSqR (by positivity) (by dsimp only [C_blk]; positivity)
          _ = 384 * C_blk * (n : ℝ) ^ (3 - (5 / 3 : ℝ) * p.eta1) * 1 := by rw [← hPowEq]; ring
          _ ≤ 384 * C_blk * (n : ℝ) ^ (3 - (5 / 3 : ℝ) * p.eta1) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_left hLogGe1 (by dsimp only [C_blk]; positivity)
      have hPartB' : 384 * C_blk * (n : ℝ) ^ (3 - (5 / 3 : ℝ) * p.eta1) * Real.log (n : ℝ) ≤
          384 * C_blk * (n : ℝ) ^ 3 * Real.log (n : ℝ) := by
        have hP : (n : ℝ) ^ (3 - (5 / 3 : ℝ) * p.eta1) ≤ (n : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast (n : ℝ) 3]
          exact Real.rpow_le_rpow_of_exponent_le hnGe1 (by push_cast; linarith only [hEtaPos])
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by dsimp only [C_blk]; positivity)) hLogPos.le
      have hN3ToR : (n : ℝ) ^ 3 * Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-p.eta1) * egloRScale n m := by
        have hExpLe : 4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) * (n : ℝ) ^ 3 ≤
            (1 / 2 : ℝ) * (n : ℝ) ^ (-p.eta1) * ((n : ℝ) ^ 4) := by
          have hL : (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) * (n : ℝ) ^ 3 = (n : ℝ) ^ (3 + (2 / 3 : ℝ) * p.eta1) := by
            rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hnPos]; push_cast; congr 1; ring
          have hR : (n : ℝ) ^ (-p.eta1) * (n : ℝ) ^ 4 = (n : ℝ) ^ (4 - p.eta1) := by
            rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_add hnPos]; push_cast; congr 1; ring
          have h8 : (8 : ℝ) ≤ (n : ℝ) ^ (1 - (5 / 3 : ℝ) * p.eta1) := by
            have h10R : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
            have hP := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 10) h10R (by linarith only [hEtaSmall.1] : (0 : ℝ) ≤ 1 - (5 / 3 : ℝ) * p.eta1)
            have hHalf : (10 : ℝ) ^ (1 - (5 / 3 : ℝ) * p.eta1) ≥ (10 : ℝ) ^ ((19 / 20 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hEtaSmall.1])
            -- Even simpler: `8 ≤ 9 = 10 / (10/9)`, and `10^{19/20} ≥ 8` since `8^20 < 10^19`!
            have h8Pow : (8 : ℝ) ^ (20 : ℕ) ≤ ((10 : ℝ) ^ ((19 / 20 : ℝ))) ^ (20 : ℕ) := by
              rw [← Real.rpow_natCast ((10 : ℝ) ^ ((19 / 20 : ℝ))) 20, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
              have hE : (19 / 20 : ℝ) * (20 : ℕ) = (19 : ℕ) := by push_cast; ring
              rw [hE, Real.rpow_natCast]; norm_num
            have h8Le10 : (8 : ℝ) ≤ (10 : ℝ) ^ ((19 / 20 : ℝ)) :=
              le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h8Pow
            linarith only [h8Le10, hHalf, hP]
          have hMul := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hnPos.le (3 + (2 / 3 : ℝ) * p.eta1))
          have hAdd : (n : ℝ) ^ (1 - (5 / 3 : ℝ) * p.eta1) * (n : ℝ) ^ (3 + (2 / 3 : ℝ) * p.eta1) =
              (n : ℝ) ^ (4 - p.eta1) := by
            rw [← Real.rpow_add hnPos]; congr 1; ring
          rw [mul_assoc 4, mul_assoc (1 / 2 : ℝ), hL, hR]; linarith only [hMul, hAdd]
        have hDenPos : 0 < 4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := by positivity
        have hDiv : (n : ℝ) ^ 3 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-p.eta1) * ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 / (4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)))) := by
          have hEq : (1 / 2 : ℝ) * (n : ℝ) ^ (-p.eta1) * ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 / (4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)))) =
              ((1 / 2 : ℝ) * (n : ℝ) ^ (-p.eta1) * (n : ℝ) ^ 4) / (4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) := by
            field_simp [hDenPos.ne']
          rw [hEq, le_div_iff₀ hDenPos]; linarith only [hExpLe]
        calc (n : ℝ) ^ 3 * Real.log (n : ℝ)
            ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (-p.eta1) * ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 / (4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1))))) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_right hDiv hLogPos.le
          _ ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (-p.eta1) * ((n : ℝ) ^ 2 * egloScaleB n m)) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hScLo (sq_nonneg _)) (by positivity)) hLogPos.le
          _ = (1 / 2 : ℝ) * (n : ℝ) ^ (-p.eta1) * egloRScale n m := by unfold egloRScale; ring
      have hSumAB : 2 * (m : ℝ) ^ 2 * (C_blk * 3 * ((n / m + 1 : ℕ) : ℝ)) *
          (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) ≤
          768 * C_blk * ((n : ℝ) ^ 3 * Real.log (n : ℝ)) := by
        rw [mul_add]; linarith only [hPartA, hPartB, hPartB']
      calc _ ≤ 768 * C_blk * ((1 / 2 : ℝ) * (n : ℝ) ^ (-p.eta1) * egloRScale n m) :=
            le_trans hSumAB (mul_le_mul_of_nonneg_left hN3ToR (by dsimp only [C_blk]; positivity))
        _ = 384 * C_blk * (n : ℝ) ^ (-p.eta1) * egloRScale n m := by ring
        _ ≤ 576 * C_blk * (n : ℝ) ^ (-p.eta1) * egloRScale n m := by
            have hNN : 0 ≤ C_blk * (n : ℝ) ^ (-p.eta1) * egloRScale n m := by dsimp only [C_blk]; positivity
            linarith only [hNN,
              show 384 * C_blk * (n : ℝ) ^ (-p.eta1) * egloRScale n m = 384 * (C_blk * (n : ℝ) ^ (-p.eta1) * egloRScale n m) by ring,
              show 576 * C_blk * (n : ℝ) ^ (-p.eta1) * egloRScale n m = 576 * (C_blk * (n : ℝ) ^ (-p.eta1) * egloRScale n m) by ring]
    have hInitC : C_init * (n : ℝ) ^ (-p.eta1) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) := by
      have hI := hNinit n hnInit; rw [pow_zero, mul_one] at hI
      have hMul := mul_le_mul_of_nonneg_right hI (Real.rpow_nonneg hnPos.le (-p.eta1))
      have hPowEq : (n : ℝ) ^ ((70 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ (-p.eta1) = (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) := by
        rw [← Real.rpow_add hnPos]; congr 1; ring
      rw [hPowEq] at hMul; linarith only [hMul]
    have hCRLo : (1 / 4 : ℝ) * (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) * egloRScale n m ≤
        (1 / 4 : ℝ) * egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m := by
      have h1 : (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) ≤ egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) := by
        calc (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1)
            = 1 * (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) := (one_mul _).symm
          _ ≤ egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) :=
              mul_le_mul hCRGe1 hE0Bounds.1 (Real.rpow_nonneg hnPos.le _) (by linarith only [hCRGe1])
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)) hRScPos.le
      linarith only [h2,
        show (1 / 4 : ℝ) * (egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5)) * egloRScale n m =
          (1 / 4 : ℝ) * egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m by ring]
    have hComb := add_le_add (add_le_add hT1 hT2) hT3
    have hSumEq : 10 * C_col * (n : ℝ) ^ (-p.eta1) * egloRScale n m +
        144 * (C_col + 3 * C_blk) * (n : ℝ) ^ (-p.eta1) * egloRScale n m +
        576 * C_blk * (n : ℝ) ^ (-p.eta1) * egloRScale n m =
        (C_init * (n : ℝ) ^ (-p.eta1)) * egloRScale n m := by dsimp only [C_init]; ring
    exact le_trans hComb (le_trans (by rw [hSumEq]; exact mul_le_mul_of_nonneg_right hInitC hRScPos.le) hCRLo)
  -- (3) `hBiasR`:
  have hBiasR : (1 + 2 * R_tot_3) * (card3 * ((N : ℝ) * (M_abs_R / qDen_min) * p_bad_R)) ≤
      (1 / 8 : ℝ) * egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m := by
    have hInvQ : 1 / qSl_min ≤ (n : ℝ) := by
      dsimp only [qSl_min]
      rw [one_div, ← Real.exp_neg, neg_neg, mul_comm _ (Real.log (n : ℝ)), ← Real.rpow_def_of_pos hnPos]
      have h2 : (n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hEpsPos])
      simpa only [Real.rpow_one] using h2
    have hInvQ3 : 1 / qDen_min ≤ (n : ℝ) ^ 3 := by
      dsimp only [qDen_min]
      rw [one_div, ← inv_pow, ← one_div]
      exact pow_le_pow_left₀ (by dsimp only [qSl_min]; positivity) hInvQ 3
    have hLHS : (1 + 2 * R_tot_3) * (card3 * ((N : ℝ) * (M_abs_R / qDen_min) * p_bad_R)) ≤
        (1 / 8 : ℝ) * (C_bias * ((n : ℝ) ^ 10) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) := by
      have hDiv : M_abs_R / qDen_min ≤ 10 * ((n : ℝ) ^ 9) := by
        rw [div_eq_mul_one_div]
        calc M_abs_R * (1 / qDen_min) ≤ (10 * ((n : ℝ) ^ 6)) * ((n : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left hInvQ3 (by dsimp only [M_abs_R]; positivity)
          _ = 10 * ((n : ℝ) ^ 9) := by ring
      have hNDiv : (N : ℝ) * (M_abs_R / qDen_min) * p_bad_R ≤
          120 * ((n : ℝ) ^ 10) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
        have hNN : 0 ≤ M_abs_R / qDen_min := by dsimp only [M_abs_R, qDen_min, qSl_min]; positivity
        calc (N : ℝ) * (M_abs_R / qDen_min) * p_bad_R
            ≤ (2 * (n : ℝ)) * (10 * ((n : ℝ) ^ 9)) * (6 * Real.exp (-((Real.log (n : ℝ)) ^ 2))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hNLe2n hDiv hNN (by positivity)) (by dsimp only [p_bad_R]; positivity)
          _ = 120 * ((n : ℝ) ^ 10) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by ring
      have hM1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNDiv hCard3Pos.le) (show (0 : ℝ) ≤ 1 + 2 * R_tot_3 by linarith only [hRtot0])
      refine le_trans hM1 (le_of_eq ?_); dsimp only [C_bias]; ring
    have hB := hNbias n hnBias
    have hRScGe1 : (1 : ℝ) ≤ egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m := by
      have hScGe1 : (1 : ℝ) ≤ egloScaleB n m := by
        unfold egloScaleB; exact_mod_cast Nat.one_le_pow 2 (n / m + 1) (Nat.succ_pos _)
      have hPowGe1 : (1 : ℝ) ≤ (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) * ((n : ℝ) ^ 2) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnPos]
        exact Real.one_le_rpow hnGe1 (by push_cast; linarith only [hEtaSmall.1])
      have hE0Pos := egloEClock_pos p n 0
      have hCRPos : 0 < egloCR n := lt_of_lt_of_le zero_lt_one hCRGe1
      calc (1 : ℝ) ≤ 1 * ((n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) * ((n : ℝ) ^ 2)) * 1 * 1 := by linarith only [hPowGe1]
        _ ≤ egloCR n * ((egloEClock p n 0) ^ ((6 : ℝ) / 5) * ((n : ℝ) ^ 2)) * Real.log (n : ℝ) * egloScaleB n m := by
            refine mul_le_mul (mul_le_mul (mul_le_mul hCRGe1
              (mul_le_mul_of_nonneg_right hE0Bounds.1 (sq_nonneg _)) (by positivity) hCRPos.le)
              hLogGe1 zero_le_one (by positivity)) hScGe1 zero_le_one (by positivity)
        _ = egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m := by unfold egloRScale; ring
    linarith only [hLHS, hB, hRScGe1]
  -- (4) `hRatioR`:
  have hRatioR : R_F * (2 * (max 1 (N : ℝ) * (B_norm_R * A_step_R) + (2 * B_norm_R) * lam_R / 3)) ≤ lam_R ^ 2 := by
    have hBRLe : B_norm_R ≤ C_BR * ((n : ℝ) ^ 3) * ((Real.log (n : ℝ)) ^ 3) := by
      dsimp only [B_norm_R]; unfold egloRSBnormR egloRSBaff egloRSDeltaMax
      have hV := egloRSvarB_le_const_div_n (R0 := p.R0) hn1
      have hT1 : 616 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * (C_aff * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) =
          (616 * C_aff) * ((n : ℝ) ^ 3) * ((Real.log (n : ℝ)) ^ 3) := by ring
      have hT2 : (72 * (C_Δ * (Real.log (n : ℝ) / (n : ℝ))) + 24 * egloRSvarB p.R0 n) * (64 * egloRScale n m) ≤
          (256 * (72 * C_Δ + 24 * C_varB)) * ((n : ℝ) ^ 3) * ((Real.log (n : ℝ)) ^ 3) := by
        have hVarLog : egloRSvarB p.R0 n ≤ C_varB * (Real.log (n : ℝ) / (n : ℝ)) := by
          calc egloRSvarB p.R0 n ≤ C_varB / (n : ℝ) := hV
            _ = C_varB * (1 / (n : ℝ)) := by ring
            _ ≤ C_varB * (Real.log (n : ℝ) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLogGe1 hnPos.le) hCvarB0
        have hSc4 : 64 * egloRScale n m ≤ 256 * ((n : ℝ) ^ 4) * Real.log (n : ℝ) := by
          unfold egloRScale
          have h1 := mul_le_mul_of_nonneg_left hScaleLe4 (by positivity : (0 : ℝ) ≤ 64 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))
          linarith only [h1,
            show 64 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (4 * (n : ℝ) ^ 2) = 256 * (n : ℝ) ^ 4 * Real.log (n : ℝ) by ring,
            show 64 * ((n : ℝ) ^ 2 * Real.log (n : ℝ) * egloScaleB n m) = 64 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * egloScaleB n m by ring]
        have hBr : 72 * (C_Δ * (Real.log (n : ℝ) / (n : ℝ))) + 24 * egloRSvarB p.R0 n ≤
            (72 * C_Δ + 24 * C_varB) * (Real.log (n : ℝ) / (n : ℝ)) := by linarith only [hVarLog]
        have hLog23 : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by
          calc (Real.log (n : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hLogGe1 (sq_nonneg _)
            _ = (Real.log (n : ℝ)) ^ 3 := (pow_succ _ 2).symm
        calc (72 * (C_Δ * (Real.log (n : ℝ) / (n : ℝ))) + 24 * egloRSvarB p.R0 n) * (64 * egloRScale n m)
            ≤ ((72 * C_Δ + 24 * C_varB) * (Real.log (n : ℝ) / (n : ℝ))) * (256 * ((n : ℝ) ^ 4) * Real.log (n : ℝ)) :=
              mul_le_mul hBr hSc4 (by positivity) (by positivity)
          _ = (256 * (72 * C_Δ + 24 * C_varB)) * ((n : ℝ) ^ 3) * ((Real.log (n : ℝ)) ^ 2) := by
              field_simp [hnPos.ne']
          _ ≤ (256 * (72 * C_Δ + 24 * C_varB)) * ((n : ℝ) ^ 3) * ((Real.log (n : ℝ)) ^ 3) :=
              mul_le_mul_of_nonneg_left hLog23 (by positivity)
      dsimp only [C_BR, C_aff, C_Δ] at hT1 hT2 ⊢; linarith only [hT1, hT2]
    have hARLe : A_step_R ≤ C_AR * (Real.log (n : ℝ) / (n : ℝ)) * egloRScale n m := by
      dsimp only [A_step_R]; unfold egloRSAstepR egloRSHslMax egloRSPthinMax egloRSDeltaMax
      have hR1Log : certBand1RateConst / (n : ℝ) ≤ certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)) := by
        calc certBand1RateConst / (n : ℝ) = certBand1RateConst * (1 / (n : ℝ)) := by ring
          _ ≤ certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLogGe1 hnPos.le) certBand1RateConst_pos.le
      have hVarLog : egloRSvarB p.R0 n ≤ C_varB * (Real.log (n : ℝ) / (n : ℝ)) := by
        calc egloRSvarB p.R0 n ≤ C_varB / (n : ℝ) := egloRSvarB_le_const_div_n hn1
          _ = C_varB * (1 / (n : ℝ)) := by ring
          _ ≤ C_varB * (Real.log (n : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLogGe1 hnPos.le) hCvarB0
      have hD1 := mul_le_mul_of_nonneg_left hR1Log (Nat.cast_nonneg (α := ℝ) (Fintype.card (PaperBand1DirIdx p.R0)))
      have hBr : 42 * (D_r * (certBand1RateConst / (n : ℝ)) +
          (20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) +
          (20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) +
          72 * ((20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip) * (Real.log (n : ℝ) / (n : ℝ))) +
          24 * egloRSvarB p.R0 n ≤
          (42 * (D_r * certBand1RateConst + C_Hsl + C_Pth) + 72 * C_Δ + 24 * C_varB) * (Real.log (n : ℝ) / (n : ℝ)) := by
        dsimp only [C_Hsl, C_Pth, C_Δ]; linarith only [hD1, hVarLog]
      have hM := mul_le_mul_of_nonneg_right hBr (by positivity : (0 : ℝ) ≤ 64 * egloRScale n m)
      refine le_trans hM (le_of_eq ?_); dsimp only [C_AR]; ring
    have hMaxN : max 1 (N : ℝ) ≤ 2 * (n : ℝ) := max_le (by linarith only [hnGe1]) hNLe2n
    have hScLo : (n : ℝ) ^ 2 / (4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) ≤ egloScaleB n m := by
      have hmPosR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hNMGe : (n : ℝ) / (2 * (n : ℝ) ^ (p.eta1 / 3)) ≤ ((n / m + 1 : ℕ) : ℝ) := by
        have h1 : (n : ℝ) / (m : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) := by
          have hLt : n < (n / m + 1) * m := by
            have := Nat.div_add_mod n m; have := Nat.mod_lt n hm
            have hEq : (n / m + 1) * m = m * (n / m) + m := by ring
            omega
          exact (div_le_iff₀ hmPosR).mpr (by exact_mod_cast hLt.le)
        exact le_trans (div_le_div_of_nonneg_left hnPos.le hmPosR hMLe2Pow) h1
      have hEq : egloScaleB n m = ((n / m + 1 : ℕ) : ℝ) ^ 2 := by unfold egloScaleB; push_cast; rfl
      rw [hEq]
      have h1 := pow_le_pow_left₀ (by positivity) hNMGe 2
      have hE2 : ((n : ℝ) / (2 * (n : ℝ) ^ (p.eta1 / 3))) ^ 2 = (n : ℝ) ^ 2 / (4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) := by
        rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
          ← Real.rpow_natCast ((n : ℝ) ^ (p.eta1 / 3)) 2, ← Real.rpow_mul hnPos.le]
        congr 3; push_cast; ring
      rwa [hE2] at h1
    have hRScLo : (n : ℝ) ^ (4 - (2 / 3 : ℝ) * p.eta1) * Real.log (n : ℝ) ≤ 4 * egloRScale n m := by
      unfold egloRScale
      have hDenPos : 0 < 4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := by positivity
      have hM1 := mul_le_mul_of_nonneg_left hScLo (by positivity : (0 : ℝ) ≤ 4 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))
      have hEq : 4 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * ((n : ℝ) ^ 2 / (4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1))) =
          (n : ℝ) ^ (4 - (2 / 3 : ℝ) * p.eta1) * Real.log (n : ℝ) := by
        rw [Real.rpow_sub hnPos, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hDenPos.ne']
      linarith only [hM1, hEq,
        show 4 * ((n : ℝ) ^ 2 * Real.log (n : ℝ) * egloScaleB n m) = 4 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * egloScaleB n m by ring]
    have hLamLo : c_lam * (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) * egloRScale n m ≤ lam_R := by
      dsimp only [lam_R, c_lam]
      have h1 : (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) ≤ egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) := by
        calc (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) = 1 * _ := (one_mul _).symm
          _ ≤ egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) :=
              mul_le_mul hCRGe1 hE0Bounds.1 (Real.rpow_nonneg hnPos.le _) (by linarith only [hCRGe1])
      have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hClamPos.le) hRScPos.le
      linarith only [hM,
        show (1 / (8 * (1 + 2 * R_tot_3) * card3)) * (egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5)) * egloRScale n m =
          (1 / (8 * (1 + 2 * R_tot_3) * card3)) * egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m by ring]
    have hLamPos : 0 < lam_R := lt_of_lt_of_le (by positivity) hLamLo
    have hLamHi : lam_R ≤ c_lam * ((Real.log (n : ℝ)) ^ 20) * egloRScale n m := by
      dsimp only [lam_R, c_lam]; rw [hCREq]
      have hE1 : (egloEClock p n 0) ^ ((6 : ℝ) / 5) ≤ 1 :=
        Real.rpow_le_one (egloEClock_pos p n 0).le (egloEClock_bounds p (by omega : 1 < n) le_rfl (Nat.zero_le _)).2.2 (by norm_num)
      have h1 : c_lam * Real.log (n : ℝ) ^ 20 * (egloEClock p n 0) ^ ((6 : ℝ) / 5) ≤ c_lam * Real.log (n : ℝ) ^ 20 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hE1 (by positivity : (0 : ℝ) ≤ c_lam * Real.log (n : ℝ) ^ 20)
      exact mul_le_mul_of_nonneg_right h1 hRScPos.le
    have hBnorm0 : 0 ≤ B_norm_R := by
      dsimp only [B_norm_R]; unfold egloRSBnormR egloRSBaff egloRSDeltaMax egloRSvarB egloRSerrE egloRSstepB egloRSe1
      unfold certAlphaDiscDerivMax certAlphaDiscStepLip
      have := egloRSBaffConst_pos p.R0 M_dir hC0Pos.le hEtaPos.le; have := certBand1RateConst_pos.le
      have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity
    have hAstep0 : 0 ≤ A_step_R := by
      dsimp only [A_step_R]; unfold egloRSAstepR egloRSHslMax egloRSPthinMax egloRSDeltaMax egloRSvarB egloRSerrE egloRSstepB egloRSe1
      unfold certAlphaDiscDerivMax certAlphaDiscStepLip
      have := certBand1RateConst_pos.le; have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity
    -- Bound LHS `R_F * 2 * (...)` as `≤ (C * (ln n)^24 * n^{3 + 0.20 η}) * egloRScale`:
    have hTerm1 : max 1 (N : ℝ) * (B_norm_R * A_step_R) ≤
        (2 * C_BR * C_AR) * ((n : ℝ) ^ 3) * ((Real.log (n : ℝ)) ^ 4) * egloRScale n m := by
      calc max 1 (N : ℝ) * (B_norm_R * A_step_R)
          ≤ (2 * (n : ℝ)) * ((C_BR * ((n : ℝ) ^ 3) * ((Real.log (n : ℝ)) ^ 3)) *
              (C_AR * (Real.log (n : ℝ) / (n : ℝ)) * egloRScale n m)) :=
            mul_le_mul hMaxN (mul_le_mul hBRLe hARLe hAstep0 (by positivity)) (mul_nonneg hBnorm0 hAstep0) (by positivity)
        _ = (2 * C_BR * C_AR) * ((n : ℝ) ^ 3) * ((Real.log (n : ℝ)) ^ 4) * egloRScale n m := by
            field_simp [hnPos.ne']
    have hTerm2 : (2 * B_norm_R) * lam_R / 3 ≤
        ((2 / 3 : ℝ) * C_BR * c_lam) * ((n : ℝ) ^ 3) * ((Real.log (n : ℝ)) ^ 23) * egloRScale n m := by
      calc (2 * B_norm_R) * lam_R / 3
          ≤ (2 * (C_BR * ((n : ℝ) ^ 3) * ((Real.log (n : ℝ)) ^ 3))) *
              (c_lam * ((Real.log (n : ℝ)) ^ 20) * egloRScale n m) / 3 :=
            div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hBRLe (by norm_num)) hLamHi hLamPos.le (by positivity)) (by norm_num)
        _ = ((2 / 3 : ℝ) * C_BR * c_lam) * ((n : ℝ) ^ 3) * ((Real.log (n : ℝ)) ^ 23) * egloRScale n m := by ring
    have hLog4_24 : (Real.log (n : ℝ)) ^ 4 ≤ (Real.log (n : ℝ)) ^ 24 :=
      pow_le_pow_right₀ hLogGe1 (by omega)
    have hLog23_24 : (Real.log (n : ℝ)) ^ 23 ≤ (Real.log (n : ℝ)) ^ 24 :=
      pow_le_pow_right₀ hLogGe1 (by omega)
    have hSumT : 2 * (max 1 (N : ℝ) * (B_norm_R * A_step_R) + (2 * B_norm_R) * lam_R / 3) ≤
        2 * (2 * C_BR * C_AR + (2 / 3 : ℝ) * C_BR * c_lam) *
          ((n : ℝ) ^ 3) * ((Real.log (n : ℝ)) ^ 24) * egloRScale n m := by
      have h1 : (2 * C_BR * C_AR) * ((n : ℝ) ^ 3) * ((Real.log (n : ℝ)) ^ 4) * egloRScale n m ≤
          (2 * C_BR * C_AR) * ((n : ℝ) ^ 3) * ((Real.log (n : ℝ)) ^ 24) * egloRScale n m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLog4_24 (by positivity)) hRScPos.le
      have h2 : ((2 / 3 : ℝ) * C_BR * c_lam) * ((n : ℝ) ^ 3) * ((Real.log (n : ℝ)) ^ 23) * egloRScale n m ≤
          ((2 / 3 : ℝ) * C_BR * c_lam) * ((n : ℝ) ^ 3) * ((Real.log (n : ℝ)) ^ 24) * egloRScale n m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLog23_24 (by positivity)) hRScPos.le
      linarith only [hTerm1, hTerm2, h1, h2]
    have hLamSqLo : (c_lam ^ 2 / 4) * (n : ℝ) ^ (4 - (127 / 100 : ℝ) * p.eta1) * Real.log (n : ℝ) * egloRScale n m ≤ lam_R ^ 2 := by
      have hP1 : (c_lam * (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) * egloRScale n m) ^ 2 ≤ lam_R ^ 2 :=
        pow_le_pow_left₀ (by positivity) hLamLo 2
      have hPowSq : ((n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1)) ^ 2 = (n : ℝ) ^ (-(60 / 100 : ℝ) * p.eta1) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1)) 2, ← Real.rpow_mul hnPos.le]
        push_cast; congr 1; ring
      have hMulPow : (n : ℝ) ^ (-(60 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ (4 - (2 / 3 : ℝ) * p.eta1) ≥
          (n : ℝ) ^ (4 - (127 / 100 : ℝ) * p.eta1) := by
        rw [← Real.rpow_add hnPos]
        exact Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hEtaPos])
      calc (c_lam ^ 2 / 4) * (n : ℝ) ^ (4 - (127 / 100 : ℝ) * p.eta1) * Real.log (n : ℝ) * egloRScale n m
          ≤ (c_lam ^ 2 / 4) * ((n : ℝ) ^ (-(60 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ (4 - (2 / 3 : ℝ) * p.eta1)) *
              Real.log (n : ℝ) * egloRScale n m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMulPow (by positivity)) hLogPos.le) hRScPos.le
        _ = (c_lam ^ 2 / 4) * (n : ℝ) ^ (-(60 / 100 : ℝ) * p.eta1) *
              ((n : ℝ) ^ (4 - (2 / 3 : ℝ) * p.eta1) * Real.log (n : ℝ)) * egloRScale n m := by ring
        _ ≤ (c_lam ^ 2 / 4) * (n : ℝ) ^ (-(60 / 100 : ℝ) * p.eta1) * (4 * egloRScale n m) * egloRScale n m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRScLo (by positivity)) hRScPos.le
        _ = (c_lam * (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) * egloRScale n m) ^ 2 := by rw [mul_pow, mul_pow, hPowSq]; ring
        _ ≤ lam_R ^ 2 := hP1
    have hRatN := hNrat n hnRat
    have hRatExp : 2 * (2 * C_BR * C_AR + (2 / 3 : ℝ) * C_BR * c_lam) * ((Real.log (n : ℝ)) ^ 24) ≤
        (c_lam ^ 2 / 4) * (n : ℝ) ^ (1 - (147 / 100 : ℝ) * p.eta1) := by
      have hHalf : (n : ℝ) ^ ((1 / 2 : ℝ)) ≤ (n : ℝ) ^ (1 - (147 / 100 : ℝ) * p.eta1) :=
        Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hEtaSmall.1])
      have hMul := mul_le_mul_of_nonneg_left (le_trans hRatN hHalf) (by positivity : (0 : ℝ) ≤ c_lam ^ 2 / 4)
      have hEq : (c_lam ^ 2 / 4) * (C_rat * Real.log (n : ℝ) ^ 24) =
          2 * (2 * C_BR * C_AR + (2 / 3 : ℝ) * C_BR * c_lam) * Real.log (n : ℝ) ^ 24 := by
        dsimp only [C_rat]; field_simp [hClamPos.ne']; ring
      linarith only [hMul, hEq]
    have hPowComb : (n : ℝ) ^ ((20 / 100 : ℝ) * p.eta1) * ((n : ℝ) ^ 3) * (n : ℝ) ^ (1 - (147 / 100 : ℝ) * p.eta1) =
        (n : ℝ) ^ (4 - (127 / 100 : ℝ) * p.eta1) := by
      rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
      push_cast; congr 1; ring
    have hLHSLe : R_F * (2 * (max 1 (N : ℝ) * (B_norm_R * A_step_R) + (2 * B_norm_R) * lam_R / 3)) ≤
        (c_lam ^ 2 / 4) * (n : ℝ) ^ (4 - (127 / 100 : ℝ) * p.eta1) * Real.log (n : ℝ) * egloRScale n m := by
      have hRF0 : 0 ≤ R_F := by dsimp only [R_F]; positivity
      have h1 := mul_le_mul_of_nonneg_left hSumT hRF0
      have h2 := mul_le_mul_of_nonneg_right hRatExp
        (show 0 ≤ R_F * ((n : ℝ) ^ 3) * egloRScale n m by dsimp only [R_F]; positivity)
      have hEqL : R_F * (2 * (2 * C_BR * C_AR + (2 / 3 : ℝ) * C_BR * c_lam) *
            ((n : ℝ) ^ 3) * ((Real.log (n : ℝ)) ^ 24) * egloRScale n m) =
          (2 * (2 * C_BR * C_AR + (2 / 3 : ℝ) * C_BR * c_lam) * ((Real.log (n : ℝ)) ^ 24)) *
            (R_F * ((n : ℝ) ^ 3) * egloRScale n m) := by ring
      have hEqR : ((c_lam ^ 2 / 4) * (n : ℝ) ^ (1 - (147 / 100 : ℝ) * p.eta1)) *
            (R_F * ((n : ℝ) ^ 3) * egloRScale n m) =
          (c_lam ^ 2 / 4) * (n : ℝ) ^ (4 - (127 / 100 : ℝ) * p.eta1) * 1 * egloRScale n m := by
        dsimp only [R_F]; rw [← hPowComb]; ring
      have hLogMul : (c_lam ^ 2 / 4) * (n : ℝ) ^ (4 - (127 / 100 : ℝ) * p.eta1) * 1 * egloRScale n m ≤
          (c_lam ^ 2 / 4) * (n : ℝ) ^ (4 - (127 / 100 : ℝ) * p.eta1) * Real.log (n : ℝ) * egloRScale n m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogGe1 (by positivity)) hRScPos.le
      linarith only [h1, h2, hEqL, hEqR, hLogMul]
    exact le_trans hLHSLe hLamSqLo
  -- (5) `hDrift`:
  have hDrift : ∀ j ≤ N,
      let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
      let p_col_max : ℝ := ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) *
          ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
        ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff) *
          ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))
      let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
      let M_cone : ℝ := (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)
      let R1_max : ℝ := certBand1RateConst / (n : ℝ)
      let H_sl_max : ℝ := egloRSHslMax p.C0 p.eta1 n
      let P_thin_max : ℝ := egloRSPthinMax p.C0 p.eta1 n
      let Δ_max : ℝ := egloRSDeltaMax p.C0 p.eta1 n
      let δ_Y_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j
      let ε_X_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j
      let osc_T3 : ℝ := (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)
      let osc_W : ℝ := 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))
      let pairCap1 : ℝ := 2 / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
      let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
      let errE : ℝ := egloRSerrE p.R0 n
      let varB : ℝ := egloRSvarB p.R0 n
      let e_single : ℝ := H_sl_max * P_thin_max + 2 * ((D1 : ℝ) ^ 3) * pairCap1 +
        (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δ_max ^ 2 + 2 * Δ_max * (D_r * R1_max)
      let B0 : ℝ := 64 * egloRScale n m
      let E_u : ℝ := (6 * card1D * e_single + card1D * errE) * B0
      (512 * egloRScale n m) *
        (card3 * (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap) +
         (3 / 2 : ℝ) * certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (3 * Δ_max) ^ 2 +
         18 * Δ_max * (D_r * R1_max)) +
      B0 * (3 * (card1D * errE) + 3 * varB ^ 2 + varB ^ 3) +
      3 * (E_u + (2 * (card1D * errE) + varB ^ 2) * (3 * B0) +
        (2 * varB + varB ^ 2) * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)) +
      3 * δ_Y_j * (2 * card2D * ε_X_j * (129 + max 1 ((D₀ : ℝ) ^ 2) + osc_W) + 2 * osc_T3 + 4 * osc_W) * egloRScale n m +
      72 * Δ_max * δ_Y_j * B0 ≤
        ((1 / 2 : ℝ) * p.c0) * egloCR n * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloRScale n m := by
    intro j hj Q_min p_col_max M_4cyc M_cone R1_max H_sl_max P_thin_max Δ_max δ_Y_j ε_X_j osc_T3 osc_W
      pairCap1 pairCap errE varB e_single B0 E_u
    have hEjB := egloEClock_rpow_sixfifths_bounds hn3 hj
    have hEjLe1 : egloEClock p n j ≤ 1 := (egloEClock_bounds p (by omega : 1 < n) le_rfl hj).2.2
    have hEjPos : 0 < egloEClock p n j := egloEClock_pos p n j
    have hPowEtaPos : 0 < (n : ℝ) ^ p.eta1 := Real.rpow_pos_of_pos hnPos _
    have hPowEtaLeN : (n : ℝ) ^ p.eta1 ≤ (n : ℝ) := by
      have hEtaLe1 : p.eta1 ≤ (1 : ℝ) := le_trans hEtaSmall.1 (by norm_num)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnGe1 hEtaLe1
    set u_s : ℝ := (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (n : ℝ) ^ p.eta1)
    have huPos : 0 < u_s := by dsimp only [u_s]; positivity
    have hInvN2 : 1 / ((n : ℝ) ^ 2) ≤ u_s := by
      dsimp only [u_s]
      have hLogSqGe1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ hLogGe1
      have hDen : (n : ℝ) * (n : ℝ) ^ p.eta1 ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hPowEtaLeN hnPos.le
      exact div_le_div₀ (by positivity) hLogSqGe1 (mul_pos hnPos hPowEtaPos) hDen
    have hLogN2 : Real.log (n : ℝ) / ((n : ℝ) ^ 2) ≤ u_s := by
      dsimp only [u_s]
      have hLogLeSq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
        calc Real.log (n : ℝ) = Real.log (n : ℝ) * 1 := (mul_one _).symm
          _ ≤ Real.log (n : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hLogGe1 hLogPos.le
          _ = (Real.log (n : ℝ)) ^ 2 := (sq _).symm
      have hDen : (n : ℝ) * (n : ℝ) ^ p.eta1 ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hPowEtaLeN hnPos.le
      exact div_le_div₀ (by positivity) hLogLeSq (mul_pos hnPos hPowEtaPos) hDen
    have hLogSqN2 : ((Real.log (n : ℝ)) / (n : ℝ)) ^ 2 ≤ u_s := by
      rw [div_pow]; dsimp only [u_s]
      have hDen : (n : ℝ) * (n : ℝ) ^ p.eta1 ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hPowEtaLeN hnPos.le
      exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hnPos hPowEtaPos) hDen
    have hInvNEta : 1 / ((n : ℝ) * (n : ℝ) ^ p.eta1) ≤ u_s := by
      dsimp only [u_s]; exact div_le_div_of_nonneg_right (one_le_pow₀ hLogGe1) (by positivity)
    have hQminInv : 1 / Q_min ≤ (1 / c_qRef_eff) * u_s := by
      dsimp only [Q_min, u_s]
      have hPowGe : (n : ℝ) * (n : ℝ) ^ p.eta1 ≤ (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := by
        rw [show (n : ℝ) * (n : ℝ) ^ p.eta1 = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ p.eta1 by rw [Real.rpow_one],
          ← Real.rpow_add hnPos]
        exact Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hEtaSmall.2, hEpsPos])
      calc 1 / (c_qRef_eff * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
          = (1 / c_qRef_eff) * (1 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := by ring
        _ ≤ (1 / c_qRef_eff) * (1 / ((n : ℝ) * (n : ℝ) ^ p.eta1)) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (mul_pos hnPos hPowEtaPos) hPowGe) (by positivity)
        _ ≤ (1 / c_qRef_eff) * u_s := mul_le_mul_of_nonneg_left hInvNEta (by positivity)
    have hLinSq : (R1_max + H_sl_max + P_thin_max) ^ 2 ≤ C_lin ^ 2 * u_s := by
      have hR1 : R1_max ≤ certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)) := by
        dsimp only [R1_max]
        calc certBand1RateConst / (n : ℝ) = certBand1RateConst * (1 / (n : ℝ)) := by ring
          _ ≤ certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLogGe1 hnPos.le) certBand1RateConst_pos.le
      have hSum : R1_max + H_sl_max + P_thin_max ≤ C_lin * (Real.log (n : ℝ) / (n : ℝ)) := by
        dsimp only [C_lin, C_Hsl, C_Pth, H_sl_max, P_thin_max]; unfold egloRSHslMax egloRSPthinMax
        linarith only [hR1]
      have hNN : 0 ≤ R1_max + H_sl_max + P_thin_max := by
        dsimp only [R1_max, H_sl_max, P_thin_max]; unfold egloRSHslMax egloRSPthinMax certAlphaDiscDerivMax
        have := certBand1RateConst_pos.le; positivity
      have hSq := pow_le_pow_left₀ hNN hSum 2
      rw [mul_pow] at hSq
      exact le_trans hSq (mul_le_mul_of_nonneg_left hLogSqN2 (sq_nonneg _))
    have hPairCap1Le : pairCap1 ≤ C_pc1s * u_s := by
      dsimp only [pairCap1, C_pc1s]
      have h2Q : 2 / Q_min ≤ (2 / c_qRef_eff) * u_s := by
        have h1 := mul_le_mul_of_nonneg_left hQminInv (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [h1, show 2 * (1 / Q_min) = 2 / Q_min by ring,
          show 2 * (1 / c_qRef_eff * u_s) = 2 / c_qRef_eff * u_s by ring]
      linarith only [h2Q, hLinSq]
    have hPairCapLe : pairCap ≤ C_pc * u_s := by
      have hRB2PosR : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2Pos
      have hPcol1 : ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) *
          ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) ≤ C_pc1 * u_s := by
        have hRatio : (n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2)) ≤ 2 * u_s := by
          have h1 : (n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2)) = 1 / ((n : ℝ) * (RB2 : ℝ)) := by
            field_simp [hnPos.ne', hRB2PosR.ne']
          rw [h1]
          have h2 : 1 / ((n : ℝ) * (RB2 : ℝ)) ≤ 1 / ((n : ℝ) * ((n : ℝ) ^ p.eta1 / 2)) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hRB2Lo hnPos.le)
          have h3 : 1 / ((n : ℝ) * ((n : ℝ) ^ p.eta1 / 2)) = 2 * (1 / ((n : ℝ) * (n : ℝ) ^ p.eta1)) := by
            field_simp [hnPos.ne', hPowEtaPos.ne']
          linarith only [h2, h3, hInvNEta]
        have hM := mul_le_mul_of_nonneg_left hRatio (by positivity : (0 : ℝ) ≤ (2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell)
        refine le_trans hM (le_of_eq ?_); dsimp only [C_pc1]; ring
      have hPcol2 : ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff) *
          ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) ≤ C_pc2 * u_s := by
        have hExt : (extMomentOrder n : ℝ) ≤ 3 * (Real.log (n : ℝ)) ^ 2 := by
          have h1 : (extMomentOrder n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 + 2 := by
            unfold extMomentOrder; push_cast
            have hC := Nat.ceil_lt_add_one (sq_nonneg (Real.log (n : ℝ)))
            linarith only [hC]
          have h2 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ hLogGe1
          linarith only [h1, h2]
        have hPowGe : (n : ℝ) * (n : ℝ) ^ p.eta1 ≤ (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := by
          rw [show (n : ℝ) * (n : ℝ) ^ p.eta1 = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ p.eta1 by rw [Real.rpow_one],
            ← Real.rpow_add hnPos]
          exact Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hEtaSmall.2, hEpsPos])
        have hDiv : (extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤ 3 * u_s := by
          dsimp only [u_s]
          have h1 := div_le_div₀ (by positivity) hExt (mul_pos hnPos hPowEtaPos) hPowGe
          linarith only [h1, show 3 * Real.log (n : ℝ) ^ 2 / ((n : ℝ) * (n : ℝ) ^ p.eta1) =
              3 * (Real.log (n : ℝ) ^ 2 / ((n : ℝ) * (n : ℝ) ^ p.eta1)) by ring]
        have hM := mul_le_mul_of_nonneg_left hDiv (by positivity : (0 : ℝ) ≤ (2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff)
        refine le_trans hM (le_of_eq ?_); dsimp only [C_pc2]; ring
      have hM4Term : (2 + M_4cyc + M_cone) / Q_min ≤ C_pc3 * u_s := by
        have hM4Ge1 : (1 : ℝ) ≤ M_4cyc := Real.one_le_rpow hnGe1 (by positivity)
        have hMcLeM4 : M_cone ≤ M_4cyc := Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hEpsPos])
        have hNum : 2 + M_4cyc + M_cone ≤ 4 * M_4cyc := by linarith only [hM4Ge1, hMcLeM4]
        have hPowEq : (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) =
            M_4cyc * ((n : ℝ) ^ (1 + (939 / 1000 : ℝ) * certEps0)) := by
          dsimp only [M_4cyc]; rw [← Real.rpow_add hnPos]; congr 1; ring
        have hPow939 : (n : ℝ) * (n : ℝ) ^ p.eta1 ≤ (n : ℝ) ^ (1 + (939 / 1000 : ℝ) * certEps0) := by
          rw [show (n : ℝ) * (n : ℝ) ^ p.eta1 = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ p.eta1 by rw [Real.rpow_one],
            ← Real.rpow_add hnPos]
          exact Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hEtaSmall.2, hEpsPos])
        have hM4Pos : 0 < M_4cyc := Real.rpow_pos_of_pos hnPos _
        have hQPos : 0 < Q_min := by dsimp only [Q_min]; positivity
        calc (2 + M_4cyc + M_cone) / Q_min
            ≤ (4 * M_4cyc) / (c_qRef_eff * (M_4cyc * (n : ℝ) ^ (1 + (939 / 1000 : ℝ) * certEps0))) := by
              rw [← hPowEq]; exact div_le_div_of_nonneg_right hNum hQPos.le
          _ = (4 / c_qRef_eff) * (1 / (n : ℝ) ^ (1 + (939 / 1000 : ℝ) * certEps0)) := by
              field_simp [hcEffPos.ne', hM4Pos.ne']
          _ ≤ C_pc3 * (1 / ((n : ℝ) * (n : ℝ) ^ p.eta1)) :=
              mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (mul_pos hnPos hPowEtaPos) hPow939) (by positivity)
          _ ≤ C_pc3 * u_s := mul_le_mul_of_nonneg_left hInvNEta (by positivity)
      dsimp only [pairCap, p_col_max, C_pc]; linarith only [hPcol1, hPcol2, hM4Term, hLinSq]
    have hErrELe : errE ≤ C_errE * u_s := by
      dsimp only [errE]
      calc egloRSerrE p.R0 n ≤ C_errE / ((n : ℝ) ^ 2) := egloRSerrE_le_const_div_sq hn1
        _ = C_errE * (1 / ((n : ℝ) ^ 2)) := by ring
        _ ≤ C_errE * u_s := mul_le_mul_of_nonneg_left hInvN2 hCerrE0
    have hVarBLe : varB ≤ C_varB / (n : ℝ) := egloRSvarB_le_const_div_n hn1
    have hVarBNN : 0 ≤ varB := by
      dsimp only [varB]; unfold egloRSvarB egloRSerrE egloRSstepB egloRSe1
      have := certBand1RateConst_pos.le; have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity
    have hVarB2Le : varB ^ 2 ≤ C_varB ^ 2 * u_s := by
      have h1 := pow_le_pow_left₀ hVarBNN hVarBLe 2
      rw [div_pow] at h1
      calc varB ^ 2 ≤ C_varB ^ 2 * (1 / ((n : ℝ) ^ 2)) := by linarith only [h1, show C_varB ^ 2 / (n : ℝ) ^ 2 = C_varB ^ 2 * (1 / (n : ℝ) ^ 2) by ring]
        _ ≤ C_varB ^ 2 * u_s := mul_le_mul_of_nonneg_left hInvN2 (sq_nonneg _)
    have hVarB3Le : varB ^ 3 ≤ C_varB ^ 3 * u_s := by
      have h1 := pow_le_pow_left₀ hVarBNN hVarBLe 3
      rw [div_pow] at h1
      have hInv3 : 1 / ((n : ℝ) ^ 3) ≤ 1 / ((n : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (sq_pos_of_pos hnPos) (by rw [pow_succ]; nlinarith only [hnGe1, sq_nonneg (n : ℝ)])
      calc varB ^ 3 ≤ C_varB ^ 3 * (1 / ((n : ℝ) ^ 3)) := by linarith only [h1, show C_varB ^ 3 / (n : ℝ) ^ 3 = C_varB ^ 3 * (1 / (n : ℝ) ^ 3) by ring]
        _ ≤ C_varB ^ 3 * u_s := mul_le_mul_of_nonneg_left (le_trans hInv3 hInvN2) (pow_nonneg hCvarB0 3)
    have hHP : H_sl_max * P_thin_max ≤ C_Hsl * C_Pth * u_s := by
      have hEq : H_sl_max * P_thin_max = (C_Hsl * C_Pth) * ((Real.log (n : ℝ) / (n : ℝ)) ^ 2) := by
        dsimp only [H_sl_max, P_thin_max, C_Hsl, C_Pth]; unfold egloRSHslMax egloRSPthinMax; ring
      rw [hEq]; exact mul_le_mul_of_nonneg_left hLogSqN2 (by dsimp only [C_Hsl, C_Pth]; unfold certAlphaDiscDerivMax; positivity)
    have hDel2 : Δ_max ^ 2 ≤ C_Δ ^ 2 * u_s := by
      have hEq : Δ_max ^ 2 = C_Δ ^ 2 * ((Real.log (n : ℝ) / (n : ℝ)) ^ 2) := by
        dsimp only [Δ_max, C_Δ]; unfold egloRSDeltaMax; ring
      rw [hEq]; exact mul_le_mul_of_nonneg_left hLogSqN2 (sq_nonneg _)
    have hDelR1 : Δ_max * (D_r * R1_max) ≤ C_Δ * (D_r * certBand1RateConst) * u_s := by
      have hEq : Δ_max * (D_r * R1_max) = (C_Δ * (D_r * certBand1RateConst)) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := by
        dsimp only [Δ_max, C_Δ, R1_max]; unfold egloRSDeltaMax; field_simp [hnPos.ne']
      rw [hEq]; exact mul_le_mul_of_nonneg_left hLogN2 (by have := certBand1RateConst_pos.le; positivity)
    have hEsLe : e_single ≤ C_es * u_s := by
      dsimp only [e_single, C_es]
      have h2 := mul_le_mul_of_nonneg_left hPairCap1Le (by positivity : (0 : ℝ) ≤ 2 * ((D1 : ℝ) ^ 3))
      have h3 := mul_le_mul_of_nonneg_left hLogN2 (by unfold certAlphaDiscStepLip; norm_num : (0 : ℝ) ≤ certAlphaDiscStepLip / 2)
      linarith only [hHP, h2, h3, hDel2, hDelR1]
    have hEuLe : E_u ≤ C_Eu * u_s * egloRScale n m := by
      dsimp only [E_u, B0, C_Eu]
      have h1 : 6 * card1D * e_single + card1D * errE ≤ (6 * card1D * C_es + card1D * C_errE) * u_s := by
        have hC10 : 0 ≤ card1D := Nat.cast_nonneg _
        have hA := mul_le_mul_of_nonneg_left hEsLe (show (0 : ℝ) ≤ 6 * card1D by positivity)
        have hB := mul_le_mul_of_nonneg_left hErrELe hC10
        linarith only [hA, hB]
      have hM := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 64 * egloRScale n m)
      linarith only [hM, show (6 * card1D * C_es + card1D * C_errE) * u_s * (64 * egloRScale n m) =
        (6 * card1D * C_es + card1D * C_errE) * 64 * u_s * egloRScale n m by ring]
    -- Combine Parts 1–3 (`≤ C_d1 * (ln n)^{A_stk + 1} * u_s * egloRScale n m`):
    have hPart123 :
        (512 * egloRScale n m) *
          (card3 * (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap) +
           (3 / 2 : ℝ) * certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (3 * Δ_max) ^ 2 +
           18 * Δ_max * (D_r * R1_max)) +
        B0 * (3 * (card1D * errE) + 3 * varB ^ 2 + varB ^ 3) +
        3 * (E_u + (2 * (card1D * errE) + varB ^ 2) * (3 * B0) +
          (2 * varB + varB ^ 2) * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)) ≤
        ((1 / 4 : ℝ) * p.c0) * egloCR n * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloRScale n m := by
      have hLogAp1Ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (A_stk + 1) := one_le_pow₀ hLogGe1
      have hP1 : (512 * egloRScale n m) *
          (card3 * (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap) +
           (3 / 2 : ℝ) * certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (3 * Δ_max) ^ 2 +
           18 * Δ_max * (D_r * R1_max)) ≤
          (512 * (card3 * (3 * C_Hsl * C_Pth + 2 * ((D3 : ℝ) ^ 3) * C_pc) +
            (3 / 2 : ℝ) * certAlphaDiscStepLip + 9 * C_Δ ^ 2 + 18 * C_Δ * (D_r * certBand1RateConst))) *
            ((Real.log (n : ℝ)) ^ (A_stk + 1) * u_s) * egloRScale n m := by
        have hIn : card3 * (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap) +
            (3 / 2 : ℝ) * certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (3 * Δ_max) ^ 2 +
            18 * Δ_max * (D_r * R1_max) ≤
            (card3 * (3 * C_Hsl * C_Pth + 2 * ((D3 : ℝ) ^ 3) * C_pc) +
              (3 / 2 : ℝ) * certAlphaDiscStepLip + 9 * C_Δ ^ 2 + 18 * C_Δ * (D_r * certBand1RateConst)) * u_s := by
          have hA := mul_le_mul_of_nonneg_left hPairCapLe (by positivity : (0 : ℝ) ≤ 2 * ((D3 : ℝ) ^ 3))
          have hB := mul_le_mul_of_nonneg_left (show 3 * (H_sl_max * P_thin_max) + 2 * ((D3 : ℝ) ^ 3) * pairCap ≤
            (3 * C_Hsl * C_Pth + 2 * ((D3 : ℝ) ^ 3) * C_pc) * u_s by linarith only [hHP, hA]) hCard3Pos.le
          have hC := mul_le_mul_of_nonneg_left hLogN2 (by unfold certAlphaDiscStepLip; norm_num : (0 : ℝ) ≤ (3 / 2 : ℝ) * certAlphaDiscStepLip)
          have hD : (3 * Δ_max) ^ 2 ≤ 9 * C_Δ ^ 2 * u_s := by linarith only [hDel2, show (3 * Δ_max) ^ 2 = 9 * Δ_max ^ 2 by ring]
          linarith only [hB, hC, hD, hDelR1]
        have hC0' : 0 ≤ card3 * (3 * C_Hsl * C_Pth + 2 * ((D3 : ℝ) ^ 3) * C_pc) +
            (3 / 2 : ℝ) * certAlphaDiscStepLip + 9 * C_Δ ^ 2 + 18 * C_Δ * (D_r * certBand1RateConst) := by
          dsimp only [C_Hsl, C_Pth, C_pc, C_pc1, C_pc2, C_pc3]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip
          have := certBand1RateConst_pos.le; positivity
        have hIn2 := le_trans hIn (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLogAp1Ge1 hC0') huPos.le)
        have hM := mul_le_mul_of_nonneg_left hIn2 (by positivity : (0 : ℝ) ≤ 512 * egloRScale n m)
        linarith only [hM, show 512 * egloRScale n m * ((card3 * (3 * C_Hsl * C_Pth + 2 * ((D3 : ℝ) ^ 3) * C_pc) +
            (3 / 2 : ℝ) * certAlphaDiscStepLip + 9 * C_Δ ^ 2 + 18 * C_Δ * (D_r * certBand1RateConst)) *
            Real.log (n : ℝ) ^ (A_stk + 1) * u_s) =
            (512 * (card3 * (3 * C_Hsl * C_Pth + 2 * ((D3 : ℝ) ^ 3) * C_pc) +
            (3 / 2 : ℝ) * certAlphaDiscStepLip + 9 * C_Δ ^ 2 + 18 * C_Δ * (D_r * certBand1RateConst))) *
            (Real.log (n : ℝ) ^ (A_stk + 1) * u_s) * egloRScale n m by ring]
      have hP2 : B0 * (3 * (card1D * errE) + 3 * varB ^ 2 + varB ^ 3) ≤
          (64 * (3 * card1D * C_errE + 3 * C_varB ^ 2 + C_varB ^ 3)) *
            ((Real.log (n : ℝ)) ^ (A_stk + 1) * u_s) * egloRScale n m := by
        have hIn : 3 * (card1D * errE) + 3 * varB ^ 2 + varB ^ 3 ≤
            (3 * card1D * C_errE + 3 * C_varB ^ 2 + C_varB ^ 3) * u_s := by
          have h1 := mul_le_mul_of_nonneg_left hErrELe (by dsimp only [card1D]; positivity : (0 : ℝ) ≤ 3 * card1D)
          linarith only [h1, hVarB2Le, hVarB3Le]
        have hC0' : 0 ≤ 3 * card1D * C_errE + 3 * C_varB ^ 2 + C_varB ^ 3 := by dsimp only [card1D]; positivity
        have hIn2 := le_trans hIn (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLogAp1Ge1 hC0') huPos.le)
        have hM := mul_le_mul_of_nonneg_left hIn2 (by dsimp only [B0]; positivity : (0 : ℝ) ≤ B0)
        dsimp only [B0] at hM ⊢
        linarith only [hM, show 64 * egloRScale n m * ((3 * card1D * C_errE + 3 * C_varB ^ 2 + C_varB ^ 3) *
            Real.log (n : ℝ) ^ (A_stk + 1) * u_s) =
            64 * (3 * card1D * C_errE + 3 * C_varB ^ 2 + C_varB ^ 3) * (Real.log (n : ℝ) ^ (A_stk + 1) * u_s) * egloRScale n m by ring]
      have hP3 : 3 * (E_u + (2 * (card1D * errE) + varB ^ 2) * (3 * B0) +
          (2 * varB + varB ^ 2) * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)) ≤
          (3 * (C_Eu + (2 * card1D * C_errE + C_varB ^ 2) * 192 +
            (2 * C_varB + C_varB ^ 2) * (C_Eu + (6 * D_r * certBand1RateConst + 6 * C_stk) * 64))) *
            ((Real.log (n : ℝ)) ^ (A_stk + 1) * u_s) * egloRScale n m := by
        have hEu0 : 0 ≤ C_Eu := by
          dsimp only [C_Eu, C_es, C_Hsl, C_Pth, C_pc1s, card1D]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip
          have := certBand1RateConst_pos.le; positivity
        have hEuUp : E_u ≤ C_Eu * ((Real.log (n : ℝ)) ^ (A_stk + 1) * u_s) * egloRScale n m := by
          refine le_trans hEuLe ?_
          have h1 : C_Eu * u_s ≤ C_Eu * ((Real.log (n : ℝ)) ^ (A_stk + 1) * u_s) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hLogAp1Ge1 huPos.le) hEu0
          exact mul_le_mul_of_nonneg_right h1 hRScPos.le
        have hMid : (2 * (card1D * errE) + varB ^ 2) * (3 * B0) ≤
            ((2 * card1D * C_errE + C_varB ^ 2) * 192) * ((Real.log (n : ℝ)) ^ (A_stk + 1) * u_s) * egloRScale n m := by
          have h1 : 2 * (card1D * errE) + varB ^ 2 ≤ (2 * card1D * C_errE + C_varB ^ 2) * u_s := by
            have hA := mul_le_mul_of_nonneg_left hErrELe (by dsimp only [card1D]; positivity : (0 : ℝ) ≤ 2 * card1D)
            linarith only [hA, hVarB2Le]
          have hC0' : 0 ≤ 2 * card1D * C_errE + C_varB ^ 2 := by dsimp only [card1D]; positivity
          have h2 := le_trans h1 (by
            simpa only [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogAp1Ge1 hC0') huPos.le)
          have hM := mul_le_mul_of_nonneg_right h2 (by dsimp only [B0]; positivity : (0 : ℝ) ≤ 3 * B0)
          dsimp only [B0] at hM ⊢
          linarith only [hM, show (2 * card1D * C_errE + C_varB ^ 2) * Real.log (n : ℝ) ^ (A_stk + 1) * u_s * (3 * (64 * egloRScale n m)) =
            (2 * card1D * C_errE + C_varB ^ 2) * 192 * (Real.log (n : ℝ) ^ (A_stk + 1) * u_s) * egloRScale n m by ring]
        have hVarSum : 2 * varB + varB ^ 2 ≤ (2 * C_varB + C_varB ^ 2) / (n : ℝ) := by
          have h2v : varB ^ 2 ≤ C_varB ^ 2 / (n : ℝ) := by
            have h1 := pow_le_pow_left₀ hVarBNN hVarBLe 2
            rw [div_pow] at h1
            exact le_trans h1 (div_le_div_of_nonneg_left (sq_nonneg _) hnPos (by rw [sq]; nlinarith only [hnGe1]))
          rw [add_div]; linarith only [hVarBLe, h2v, show 2 * C_varB / (n : ℝ) = 2 * (C_varB / (n : ℝ)) by ring]
        have hVarSum1 : 2 * varB + varB ^ 2 ≤ 2 * C_varB + C_varB ^ 2 :=
          le_trans hVarSum (div_le_self (by positivity) hnGe1)
        have hTermEu : (2 * varB + varB ^ 2) * E_u ≤
            ((2 * C_varB + C_varB ^ 2) * C_Eu) * ((Real.log (n : ℝ)) ^ (A_stk + 1) * u_s) * egloRScale n m := by
          have hEuNN : 0 ≤ E_u := by
            dsimp only [E_u, B0, e_single, pairCap1, Q_min, errE, H_sl_max, P_thin_max, Δ_max, R1_max]
            unfold egloRSHslMax egloRSPthinMax egloRSDeltaMax egloRSerrE egloRSstepB egloRSe1
            unfold certAlphaDiscDerivMax certAlphaDiscStepLip
            have := certBand1RateConst_pos.le; have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity
          have h1 := mul_le_mul hVarSum1 hEuUp hEuNN (by positivity)
          linarith only [h1, show (2 * C_varB + C_varB ^ 2) * (C_Eu * (Real.log (n : ℝ) ^ (A_stk + 1) * u_s) * egloRScale n m) =
            (2 * C_varB + C_varB ^ 2) * C_Eu * (Real.log (n : ℝ) ^ (A_stk + 1) * u_s) * egloRScale n m by ring]
        have hTermLin : (2 * varB + varB ^ 2) * ((6 * (D_r * R1_max) + 6 * δ_Y_j) * B0) ≤
            ((2 * C_varB + C_varB ^ 2) * ((6 * D_r * certBand1RateConst + 6 * C_stk) * 64)) *
              ((Real.log (n : ℝ)) ^ (A_stk + 1) * u_s) * egloRScale n m := by
          have hR1LogA : D_r * R1_max ≤ D_r * certBand1RateConst * ((Real.log (n : ℝ)) ^ (A_stk + 1) / (n : ℝ)) := by
            dsimp only [R1_max]
            calc D_r * (certBand1RateConst / (n : ℝ)) = D_r * certBand1RateConst * (1 / (n : ℝ)) := by ring
              _ ≤ D_r * certBand1RateConst * ((Real.log (n : ℝ)) ^ (A_stk + 1) / (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLogAp1Ge1 hnPos.le)
                    (by have := certBand1RateConst_pos.le; positivity)
          have hδLogA : δ_Y_j ≤ C_stk * ((Real.log (n : ℝ)) ^ (A_stk + 1) / (n : ℝ)) := by
            dsimp only [δ_Y_j]
            have h1 : C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j ≤
                C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hEjLe1 (by positivity)
            refine le_trans h1 (le_of_eq ?_)
            rw [pow_succ]; ring
          have hSum6 : 6 * (D_r * R1_max) + 6 * δ_Y_j ≤
              (6 * D_r * certBand1RateConst + 6 * C_stk) * ((Real.log (n : ℝ)) ^ (A_stk + 1) / (n : ℝ)) := by
            linarith only [hR1LogA, hδLogA]
          have hNN6 : 0 ≤ (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0 := by
            dsimp only [R1_max, δ_Y_j, B0]; have := certBand1RateConst_pos.le; positivity
          calc (2 * varB + varB ^ 2) * ((6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)
              ≤ ((2 * C_varB + C_varB ^ 2) / (n : ℝ)) *
                  (((6 * D_r * certBand1RateConst + 6 * C_stk) * ((Real.log (n : ℝ)) ^ (A_stk + 1) / (n : ℝ))) * (64 * egloRScale n m)) :=
                mul_le_mul hVarSum (mul_le_mul_of_nonneg_right hSum6 (by dsimp only [B0]; positivity)) hNN6 (by positivity)
            _ = ((2 * C_varB + C_varB ^ 2) * ((6 * D_r * certBand1RateConst + 6 * C_stk) * 64)) *
                  ((Real.log (n : ℝ)) ^ (A_stk + 1) * (1 / ((n : ℝ) ^ 2))) * egloRScale n m := by
                field_simp [hnPos.ne']
            _ ≤ ((2 * C_varB + C_varB ^ 2) * ((6 * D_r * certBand1RateConst + 6 * C_stk) * 64)) *
                  ((Real.log (n : ℝ)) ^ (A_stk + 1) * u_s) * egloRScale n m :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hInvN2 (by positivity))
                  (by have := certBand1RateConst_pos.le; positivity)) hRScPos.le
        have hDist : (2 * varB + varB ^ 2) * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0) =
            (2 * varB + varB ^ 2) * E_u + (2 * varB + varB ^ 2) * ((6 * (D_r * R1_max) + 6 * δ_Y_j) * B0) := by ring
        linarith only [hEuUp, hMid, hTermEu, hTermLin, hDist,
          show (3 * (C_Eu + (2 * card1D * C_errE + C_varB ^ 2) * 192 +
            (2 * C_varB + C_varB ^ 2) * (C_Eu + (6 * D_r * certBand1RateConst + 6 * C_stk) * 64))) *
            ((Real.log (n : ℝ)) ^ (A_stk + 1) * u_s) * egloRScale n m =
            3 * (C_Eu * ((Real.log (n : ℝ)) ^ (A_stk + 1) * u_s) * egloRScale n m +
              ((2 * card1D * C_errE + C_varB ^ 2) * 192) * ((Real.log (n : ℝ)) ^ (A_stk + 1) * u_s) * egloRScale n m +
              ((2 * C_varB + C_varB ^ 2) * C_Eu) * ((Real.log (n : ℝ)) ^ (A_stk + 1) * u_s) * egloRScale n m +
              ((2 * C_varB + C_varB ^ 2) * ((6 * D_r * certBand1RateConst + 6 * C_stk) * 64)) *
                ((Real.log (n : ℝ)) ^ (A_stk + 1) * u_s) * egloRScale n m) by ring]
      have hSum123 :
          (512 * egloRScale n m) *
            (card3 * (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap) +
             (3 / 2 : ℝ) * certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (3 * Δ_max) ^ 2 +
             18 * Δ_max * (D_r * R1_max)) +
          B0 * (3 * (card1D * errE) + 3 * varB ^ 2 + varB ^ 3) +
          3 * (E_u + (2 * (card1D * errE) + varB ^ 2) * (3 * B0) +
            (2 * varB + varB ^ 2) * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)) ≤
          C_d1 * ((Real.log (n : ℝ)) ^ (A_stk + 1) * u_s) * egloRScale n m := by
        have hC := add_le_add (add_le_add hP1 hP2) hP3
        refine le_trans hC (le_of_eq ?_); dsimp only [C_d1]; ring
      have hD1N := hNd1 n hnD1
      have hPowSplit : (n : ℝ) ^ p.eta1 = (n : ℝ) ^ ((70 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ ((30 / 100 : ℝ) * p.eta1) := by
        rw [← Real.rpow_add hnPos]; congr 1; ring
      have hD1Ratio : C_d1 * ((Real.log (n : ℝ)) ^ (A_stk + 1) * u_s) ≤
          ((1 / 4 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
        have hPow70Pos : 0 < (n : ℝ) ^ ((70 / 100 : ℝ) * p.eta1) := Real.rpow_pos_of_pos hnPos _
        have hPow30Pos : 0 < (n : ℝ) ^ ((30 / 100 : ℝ) * p.eta1) := Real.rpow_pos_of_pos hnPos _
        have hNeg30 : ((n : ℝ) ^ ((30 / 100 : ℝ) * p.eta1))⁻¹ = (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) := by
          rw [← Real.rpow_neg hnPos.le]; congr 1; ring
        have hC1 : C_d1 * (Real.log (n : ℝ)) ^ (A_stk + 3) ≤ ((1 / 4 : ℝ) * p.c0) * (n : ℝ) ^ ((70 / 100 : ℝ) * p.eta1) := by
          have hM := mul_le_mul_of_nonneg_left hD1N (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * p.c0)
          have hEq : (1 / 4 : ℝ) * p.c0 * (C_d1 / ((1 / 4 : ℝ) * p.c0) * Real.log (n : ℝ) ^ (A_stk + 3)) =
              C_d1 * Real.log (n : ℝ) ^ (A_stk + 3) := by field_simp [hc0Pos.ne']
          linarith only [hM, hEq]
        have hLogLe3 : (Real.log (n : ℝ)) ^ (A_stk + 2) ≤ (Real.log (n : ℝ)) ^ (A_stk + 3) := by
          calc (Real.log (n : ℝ)) ^ (A_stk + 2) = (Real.log (n : ℝ)) ^ (A_stk + 2) * 1 := (mul_one _).symm
            _ ≤ (Real.log (n : ℝ)) ^ (A_stk + 2) * Real.log (n : ℝ) :=
                mul_le_mul_of_nonneg_left hLogGe1 (pow_nonneg hLogPos.le _)
            _ = (Real.log (n : ℝ)) ^ (A_stk + 3) := (pow_succ _ (A_stk + 2)).symm
        have hC1' : C_d1 * (Real.log (n : ℝ)) ^ (A_stk + 2) ≤ ((1 / 4 : ℝ) * p.c0) * (n : ℝ) ^ ((70 / 100 : ℝ) * p.eta1) := by
          have hCd10 : 0 ≤ C_d1 := by
            dsimp only [C_d1, C_Hsl, C_Pth, C_pc, C_pc1, C_pc2, C_pc3, C_Eu, C_es, C_pc1s, card1D]
            unfold certAlphaDiscDerivMax certAlphaDiscStepLip
            have := certBand1RateConst_pos.le; positivity
          exact le_trans (mul_le_mul_of_nonneg_left hLogLe3 hCd10) hC1
        calc C_d1 * ((Real.log (n : ℝ)) ^ (A_stk + 1) * u_s)
            = (C_d1 * (Real.log (n : ℝ)) ^ (A_stk + 2)) / ((n : ℝ) ^ ((70 / 100 : ℝ) * p.eta1)) *
                (Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) := by
              dsimp only [u_s]; rw [hPowSplit, ← hNeg30]
              have hLogPow : (Real.log (n : ℝ)) ^ (A_stk + 2) =
                  (Real.log (n : ℝ)) ^ (A_stk + 1) * Real.log (n : ℝ) := pow_succ _ (A_stk + 1)
              rw [hLogPow]
              first
              | (field_simp [hnPos.ne', hPow70Pos.ne', hPow30Pos.ne']; done)
              | (field_simp [hnPos.ne', hPow70Pos.ne', hPow30Pos.ne']; ring)
          _ ≤ ((1 / 4 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((div_le_iff₀ hPow70Pos).mpr hC1') (by positivity))
                (Real.rpow_nonneg hnPos.le _)
          _ ≤ ((1 / 4 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
              mul_le_mul_of_nonneg_left hEjB.1 (by positivity)
      have hMulCR : ((1 / 4 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤
          ((1 / 4 : ℝ) * p.c0) * egloCR n * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
        have h1 : (1 / 4 : ℝ) * p.c0 ≤ (1 / 4 : ℝ) * p.c0 * egloCR n := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hCRGe1 (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * p.c0)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (Real.rpow_nonneg hEjPos.le _)
      exact le_trans hSum123 (mul_le_mul_of_nonneg_right (le_trans hD1Ratio hMulCR) hRScPos.le)
    -- Combine Parts 4–5 (`δ_Y_j` terms):
    have hPart45 :
        3 * δ_Y_j * (2 * card2D * ε_X_j * (129 + max 1 ((D₀ : ℝ) ^ 2) + osc_W) + 2 * osc_T3 + 4 * osc_W) * egloRScale n m +
        72 * Δ_max * δ_Y_j * B0 ≤
        ((1 / 4 : ℝ) * p.c0) * egloCR n * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloRScale n m := by
      have hOscWLe3 : osc_W ≤ 3 := by
        dsimp only [osc_W]
        have h1 : (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hnGe1 (by linarith only [hEtaPos])
        linarith only [h1]
      have hLogA_2A1 : (Real.log (n : ℝ)) ^ A_stk ≤ (Real.log (n : ℝ)) ^ (2 * A_stk + 1) :=
        pow_le_pow_right₀ hLogGe1 (by omega)
      have hLog2A_2A1 : (Real.log (n : ℝ)) ^ (2 * A_stk) ≤ (Real.log (n : ℝ)) ^ (2 * A_stk + 1) :=
        pow_le_pow_right₀ hLogGe1 (by omega)
      have hLogA1_2A1 : (Real.log (n : ℝ)) ^ (A_stk + 1) ≤ (Real.log (n : ℝ)) ^ (2 * A_stk + 1) :=
        pow_le_pow_right₀ hLogGe1 (by omega)
      have hT4a : 3 * δ_Y_j * (2 * card2D * ε_X_j * (129 + max 1 ((D₀ : ℝ) ^ 2) + osc_W)) ≤
          (3 * C_stk * (2 * card2D * C_stk * (133 + max 1 ((D₀ : ℝ) ^ 2)))) *
            ((Real.log (n : ℝ)) ^ (2 * A_stk + 1) * (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1)) *
            (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
        have hBr : 129 + max 1 ((D₀ : ℝ) ^ 2) + osc_W ≤ 133 + max 1 ((D₀ : ℝ) ^ 2) := by linarith only [hOscWLe3]
        have hPow : (n : ℝ) ^ (-(10 / 100 : ℝ) * p.eta1) ≤ (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1) :=
          Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hEtaPos])
        have hESq : (egloEClock p n j) ^ 2 ≤ (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          le_trans hEjB.2.2 (mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hEjPos.le _))
        have hEq : 3 * δ_Y_j * (2 * card2D * ε_X_j * (129 + max 1 ((D₀ : ℝ) ^ 2) + osc_W)) =
            (3 * C_stk * (2 * card2D * C_stk * (129 + max 1 ((D₀ : ℝ) ^ 2) + osc_W))) *
              ((Real.log (n : ℝ)) ^ (2 * A_stk) * (egloEClock p n j) ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) := by
          dsimp only [δ_Y_j, ε_X_j]; rw [two_mul A_stk, pow_add]; ring
        rw [hEq]
        have hM1 : (3 * C_stk * (2 * card2D * C_stk * (129 + max 1 ((D₀ : ℝ) ^ 2) + osc_W))) ≤
            (3 * C_stk * (2 * card2D * C_stk * (133 + max 1 ((D₀ : ℝ) ^ 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBr (by dsimp only [card2D, card1D]; positivity)) (by positivity)
        have hM2 : (Real.log (n : ℝ)) ^ (2 * A_stk) * (egloEClock p n j) ^ 2 ≤
            (Real.log (n : ℝ)) ^ (2 * A_stk + 1) * ((n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) :=
          mul_le_mul hLog2A_2A1 hESq (sq_nonneg _) (pow_nonneg hLogPos.le _)
        have hM3 := mul_le_mul_of_nonneg_right (mul_le_mul hM1 hM2 (by positivity) (by dsimp only [card2D, card1D]; positivity)) (by positivity : (0 : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ))
        linarith only [hM3,
          show (3 * C_stk * (2 * card2D * C_stk * (133 + max 1 ((D₀ : ℝ) ^ 2)))) *
              ((Real.log (n : ℝ)) ^ (2 * A_stk + 1) * ((n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5))) *
              (Real.log (n : ℝ) / (n : ℝ)) =
            (3 * C_stk * (2 * card2D * C_stk * (133 + max 1 ((D₀ : ℝ) ^ 2)))) *
              ((Real.log (n : ℝ)) ^ (2 * A_stk + 1) * (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1)) *
              (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) by ring]
      have hT4b : 3 * δ_Y_j * (2 * osc_T3 + 4 * osc_W) ≤
          (3 * C_stk * 14) * ((Real.log (n : ℝ)) ^ (2 * A_stk + 1) * (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1)) *
            (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
        have hEOsc : egloEClock p n j * (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) ≤
            (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
          have h1 := mul_le_mul_of_nonneg_right hEjB.2.1 (Real.rpow_nonneg hnPos.le (-(0.065 : ℝ) * p.eta1))
          have hPowEq : (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) =
              (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1) := by
            rw [← Real.rpow_add hnPos]; congr 1; ring
          linarith only [h1, show (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5) *
              (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) =
            ((n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) by ring,
            show ((n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) =
              (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5) by rw [hPowEq]]
        have hEq : 3 * δ_Y_j * (2 * osc_T3 + 4 * osc_W) =
            (3 * C_stk * 14) * ((Real.log (n : ℝ)) ^ A_stk * (egloEClock p n j * (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) *
              (Real.log (n : ℝ) / (n : ℝ)) := by
          dsimp only [δ_Y_j, osc_T3, osc_W]; ring
        rw [hEq]
        have hM := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul hLogA_2A1 hEOsc (by positivity) (pow_nonneg hLogPos.le _)) (by positivity : (0 : ℝ) ≤ 3 * C_stk * 14))
          (by positivity : (0 : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ))
        linarith only [hM, show (3 * C_stk * 14) *
            ((Real.log (n : ℝ)) ^ (2 * A_stk + 1) * ((n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5))) *
            (Real.log (n : ℝ) / (n : ℝ)) =
            (3 * C_stk * 14) * ((Real.log (n : ℝ)) ^ (2 * A_stk + 1) * (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1)) *
              (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) by ring]
      have hT5 : 72 * Δ_max * δ_Y_j * B0 ≤
          (72 * 64 * C_Δ * C_stk) * ((Real.log (n : ℝ)) ^ (2 * A_stk + 1) * (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1)) *
            (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloRScale n m := by
        have hPowN : (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) / (n : ℝ) ≤ (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1) := by
          rw [show (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) / (n : ℝ) = (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1 - 1) by
            rw [Real.rpow_sub hnPos, Real.rpow_one]]
          exact Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hEtaSmall.1])
        have hEDiv : egloEClock p n j / (n : ℝ) ≤ (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
          calc egloEClock p n j / (n : ℝ)
              ≤ ((n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) / (n : ℝ) :=
                div_le_div_of_nonneg_right hEjB.2.1 hnPos.le
            _ = ((n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by ring
            _ ≤ (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
                mul_le_mul_of_nonneg_right hPowN (Real.rpow_nonneg hEjPos.le _)
        have hEq : 72 * Δ_max * δ_Y_j * B0 =
            (72 * 64 * C_Δ * C_stk) * ((Real.log (n : ℝ)) ^ (A_stk + 1) * (egloEClock p n j / (n : ℝ))) *
              (Real.log (n : ℝ) / (n : ℝ)) * egloRScale n m := by
          dsimp only [Δ_max, δ_Y_j, B0, C_Δ]; unfold egloRSDeltaMax; rw [pow_succ]; ring
        rw [hEq]
        have hM := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul hLogA1_2A1 hEDiv (by positivity) (pow_nonneg hLogPos.le _)) (by positivity : (0 : ℝ) ≤ 72 * 64 * C_Δ * C_stk))
            (by positivity : (0 : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ)))
          hRScPos.le
        linarith only [hM, show (72 * 64 * C_Δ * C_stk) *
            ((Real.log (n : ℝ)) ^ (2 * A_stk + 1) * ((n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5))) *
            (Real.log (n : ℝ) / (n : ℝ)) * egloRScale n m =
            (72 * 64 * C_Δ * C_stk) * ((Real.log (n : ℝ)) ^ (2 * A_stk + 1) * (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1)) *
              (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloRScale n m by ring]
      have hD2N := hNd2 n hnD2
      have hD2Cap : C_d2 * ((Real.log (n : ℝ)) ^ (2 * A_stk + 1) * (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1)) ≤ (1 / 4 : ℝ) * p.c0 := by
        have hPowPos : 0 < (n : ℝ) ^ ((15 / 1000 : ℝ) * p.eta1) := Real.rpow_pos_of_pos hnPos _
        have hNeg : (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1) = ((n : ℝ) ^ ((15 / 1000 : ℝ) * p.eta1))⁻¹ := by
          rw [← Real.rpow_neg hnPos.le]; congr 1; ring
        rw [hNeg]
        have hM := mul_le_mul_of_nonneg_left hD2N (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * p.c0)
        have hEq : (1 / 4 : ℝ) * p.c0 * (C_d2 / ((1 / 4 : ℝ) * p.c0) * Real.log (n : ℝ) ^ (2 * A_stk + 1)) =
            C_d2 * Real.log (n : ℝ) ^ (2 * A_stk + 1) := by field_simp [hc0Pos.ne']
        have hC2 : C_d2 * Real.log (n : ℝ) ^ (2 * A_stk + 1) ≤ (1 / 4 : ℝ) * p.c0 * (n : ℝ) ^ ((15 / 1000 : ℝ) * p.eta1) := by
          linarith only [hM, hEq]
        have hDiv := (div_le_iff₀ hPowPos).mpr hC2
        linarith only [hDiv, show C_d2 * (Real.log (n : ℝ) ^ (2 * A_stk + 1) * ((n : ℝ) ^ ((15 / 1000 : ℝ) * p.eta1))⁻¹) =
            C_d2 * Real.log (n : ℝ) ^ (2 * A_stk + 1) / (n : ℝ) ^ ((15 / 1000 : ℝ) * p.eta1) by field_simp [hPowPos.ne']]
      have hT4 : 3 * δ_Y_j * (2 * card2D * ε_X_j * (129 + max 1 ((D₀ : ℝ) ^ 2) + osc_W) + 2 * osc_T3 + 4 * osc_W) * egloRScale n m ≤
          (3 * C_stk * (2 * card2D * C_stk * (133 + max 1 ((D₀ : ℝ) ^ 2)) + 14)) *
            ((Real.log (n : ℝ)) ^ (2 * A_stk + 1) * (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1)) *
            (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloRScale n m := by
        have h1 : 3 * δ_Y_j * (2 * card2D * ε_X_j * (129 + max 1 ((D₀ : ℝ) ^ 2) + osc_W) + 2 * osc_T3 + 4 * osc_W) =
            3 * δ_Y_j * (2 * card2D * ε_X_j * (129 + max 1 ((D₀ : ℝ) ^ 2) + osc_W)) + 3 * δ_Y_j * (2 * osc_T3 + 4 * osc_W) := by ring
        rw [h1]
        have hAdd := add_le_add hT4a hT4b
        have hM := mul_le_mul_of_nonneg_right hAdd hRScPos.le
        linarith only [hM, show ((3 * C_stk * (2 * card2D * C_stk * (133 + max 1 ((D₀ : ℝ) ^ 2)))) *
              ((Real.log (n : ℝ)) ^ (2 * A_stk + 1) * (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1)) *
              (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) +
            (3 * C_stk * 14) * ((Real.log (n : ℝ)) ^ (2 * A_stk + 1) * (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1)) *
              (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) * egloRScale n m =
            (3 * C_stk * (2 * card2D * C_stk * (133 + max 1 ((D₀ : ℝ) ^ 2)) + 14)) *
              ((Real.log (n : ℝ)) ^ (2 * A_stk + 1) * (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1)) *
              (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloRScale n m by ring]
      have hComb45 :
          3 * δ_Y_j * (2 * card2D * ε_X_j * (129 + max 1 ((D₀ : ℝ) ^ 2) + osc_W) + 2 * osc_T3 + 4 * osc_W) * egloRScale n m +
          72 * Δ_max * δ_Y_j * B0 ≤
          (C_d2 * ((Real.log (n : ℝ)) ^ (2 * A_stk + 1) * (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1))) *
            (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloRScale n m := by
        have hA := add_le_add hT4 hT5
        refine le_trans hA (le_of_eq ?_); dsimp only [C_d2]; ring
      have hMulCR : (1 / 4 : ℝ) * p.c0 ≤ (1 / 4 : ℝ) * p.c0 * egloCR n := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hCRGe1 (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * p.c0)
      exact le_trans hComb45 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_trans hD2Cap hMulCR) (by positivity))
          (Real.rpow_nonneg hEjPos.le _)) hRScPos.le)
    linarith only [hPart123, hPart45,
      show ((1 / 2 : ℝ) * p.c0) * egloCR n * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloRScale n m =
        ((1 / 4 : ℝ) * p.c0) * egloCR n * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloRScale n m +
        ((1 / 4 : ℝ) * p.c0) * egloCR n * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloRScale n m by ring]
  exact ⟨hRate1, hBdyCal, hInitRHat, hBiasR, hRatioR, hDrift⟩

/-! ### 4. Sub-Tail 4 (`ruleGloEgloR`) & Sub-Tail 5 (`ruleGloEgloRHat`) Discharges -/

set_option maxHeartbeats 1200000 in
/-- **SUB-TAIL 4 DISCHARGED (`ruleGloEgloR`, `χ = 1`)**:
    Complete first-failure tail bound `≤ egloRSRTailBound p M_dir n → 0` on
    `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` at `certScheduleBaseActual`. -/
theorem concretePaperSpecFull_egloR_tail_discharged
    {n M_dir D₀ : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir) (hD₀ : 0 < D₀)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    {c_cell C_stk : ℝ} (hcCellPos : 0 < c_cell) (hCstk : 0 ≤ C_stk) (A_stk : ℕ)
    (rExtExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))))
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))))
    (hCovCore : ∀ k pref, ¬ rStop k pref →
      ¬ ruleGloCore (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k pref)
    (hCovExt : ∀ k pref, ¬ rStop k pref →
      ¬ ruleExtActual (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.eta1 rExtExtra k pref)
    (hCovQ : ∀ k pref, ¬ rStop k pref →
      ¬ ruleGloEgloQ certScheduleBaseActual (by omega : 0 < n) M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) (egloCQ certScheduleBaseActual q n) k pref)
    (hCovRS : ∀ k pref, ¬ rStop k pref →
      ¬ ruleGloEgloRSWithOsc certScheduleBaseActual (by omega : 0 < n) M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀
        (egloCR n) (egloCS certScheduleBaseActual q n) k pref)
    (hStk : EgloRSDepth1StkBound hn3 M_dir (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ C_stk A_stk rStop)
    -- Base calibration inputs (from `exists_N_egloRS_base_calibrations`):
    (hRB2Pos : 1 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
    (hRB2GeR0 : certScheduleBaseActual.R0 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
    (hRB2LeN : Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) ≤ n)
    (hRB2Lo : (n : ℝ) ^ certScheduleBaseActual.eta1 / 2 ≤ ((Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℕ) : ℝ))
    (hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ))
    (hMLe2Pow : (egloMicroGridM certScheduleBaseActual n : ℝ) ≤ 2 * (n : ℝ) ^ (certScheduleBaseActual.eta1 / 3))
    (hMLeN : egloMicroGridM certScheduleBaseActual n ≤ n)
    (hScaleLe4 : egloScaleB n (egloMicroGridM certScheduleBaseActual n) ≤ 4 * ((n : ℝ) ^ 2))
    (hScaleRatio : egloScaleB n (egloMicroGridM certScheduleBaseActual n) ≤
      2 * (((n / egloMicroGridM certScheduleBaseActual n) ^ 2 : ℕ) : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hQSlN : ∀ c : PaperRefinedCell certScheduleBaseActual.R0, paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
        Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
            (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
            certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k c)
    (hActN : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k,
        c_cell * ((n : ℝ) ^ 2) ≤ ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) *
          ∏ d : PaperBand1DirIdx certScheduleBaseActual.R0, band1BetaTotStepGen (gridTreeGet certStageGrid)
            (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d) ∧
        c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
            (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
            certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k c ∧
        2 ≤ concreteQRef (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k c)
    (hTgtLt1 : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).targetRate k l < 1)
    (hLineSum : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      let st := certStageOfStep n k
      let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
      (∑ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir st,
        unifiedStagePCell certScheduleBaseActual.R0 M_dir st c *
          (((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c ∩
            latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
           ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))) ≤
        (band1BarLambda M_dir st l.dir b + (2 / 1000 : ℝ) * certEpsDir) / (n : ℝ))
    (hGeomN : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ {d : ℤ × ℤ}, IsPrimitiveVec d → d ≠ (0, 0) → ∀ v : Fin n × Fin n,
      let lamC : PaperRefinedCell certScheduleBaseActual.R0 → ℝ := fun c =>
        (165000 : ℝ) * lambdaLine (Set.indicator (paperRefinedPoly certScheduleBaseActual.R0 M_dir c) (fun _ => (1 : ℝ)))
          d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
      (∀ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir (certStageOfStep n k), 0 ≤ lamC c) ∧
      (∑ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir (certStageOfStep n k), lamC c ≤ (165000 : ℝ) / (rInfVec d : ℝ)) ∧
      (∀ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir (certStageOfStep n k),
        isBand2SubstCell (by omega : 0 < n) certScheduleBaseActual.R0 M_dir (lineThroughPt d v) c →
        unifiedStagePCell certScheduleBaseActual.R0 M_dir (certStageOfStep n k) c *
          (((lineThroughPt d v ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) /
            ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ)) ≤ lamC c / (n : ℝ)))
    (hGrazN :
      48 / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((9 / 100000 : ℝ) * certEps0) ∧
      16 * (extMomentOrder n : ℝ) / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) ∧
      (2 * ((paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card : ℝ)) *
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℝ) *
        ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) ≤ 0.40)
    (hTolCalN : ∀ k < Nat.floor (certMass * (n : ℝ)),
      3 * egloCQ certScheduleBaseActual q n * (egloEClock certScheduleBaseActual n k) ^ ((6 : ℝ) / 5) ≤
        certGloCoreRelTol * ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)))
    (hδYLeLog : C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) *
      ((n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 8))) ≤ Real.log (n : ℝ) / (n : ℝ))
    (hEpsSqLe1 : ((Fintype.card (Band1StateSig certScheduleBaseActual.R0) : ℝ) ^ 2) *
      (C_stk * (Real.log (n : ℝ)) ^ A_stk * ((n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 8)))) ≤ 1)
    (hEps1Le1 : (Fintype.card (Band1StateSig certScheduleBaseActual.R0) : ℝ) *
      (C_stk * (Real.log (n : ℝ)) ^ A_stk * ((n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 8)))) ≤ 1)
    (hDel3 : 3 * egloRSDeltaMax certScheduleBaseActual.C0 certScheduleBaseActual.eta1 n ≤ 1)
    (hPthinLe1 : egloRSPthinMax certScheduleBaseActual.C0 certScheduleBaseActual.eta1 n ≤ 1)
    (hB1Sub : 16 * (extMomentOrder n : ℝ) /
      Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤ (n : ℝ))
    (hB2Sub : (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℝ) *
      (16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) +
        (extMomentOrder n : ℝ) / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))))) *
      (9 * certScheduleBaseActual.C0 * certScheduleBaseActual.eta1 * Real.log (n : ℝ)) ≤ (n : ℝ) * Real.log (n : ℝ))
    (hMvSub : ((Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) * (n / M_dir + 2) : ℕ) : ℝ) *
      (certBand1RateConst / (n : ℝ)) ≤ 2 * ((Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * certBand1RateConst))
    (hInvLogQ : 1 / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) +
      ((Real.log (n : ℝ)) ^ 2) / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤ (n : ℝ))
    (hScaleSumN : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      0 < polyArea certScheduleBaseActual.R0 M_dir c →
      let m := egloMicroGridM certScheduleBaseActual n
      let hm : 0 < m := egloMicroGridM_pos certScheduleBaseActual n
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
      (nonEmptySq.card : ℝ) * egloScaleB n m ≤
        3 * ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (hOsc3N : ∀ (c₁ c₂ : PaperRefinedCell certScheduleBaseActual.R0)
      (B₃ : MicroSubCell certScheduleBaseActual.R0 (egloMicroGridM certScheduleBaseActual n)),
      ∀ v ∈ microSubCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (egloMicroGridM_pos certScheduleBaseActual n) B₃,
        |(band3CollinearPairs (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) v
            (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₁)
            (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₂) : ℝ) -
          egloT3 (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
            (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
            (egloMicroGridM_pos certScheduleBaseActual n) c₁ c₂ B₃| ≤
          ((n : ℝ) ^ (-(0.065 : ℝ) * certScheduleBaseActual.eta1)) * ((n : ℝ) ^ (2 : ℕ)) * Real.log (n : ℝ))
    -- R-specific calibrations (from `exists_N_egloRS_R_calibrations`):
    (hRate1 : 3 * (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    (hBdyCal :
      let p := certScheduleBaseActual
      let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
      egloCQ p q n * ((n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1)) * (48 + 64 * (K_bdy : ℝ)) ≤ 64)
    (hBiasR :
      let p := certScheduleBaseActual
      let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
      let card3 : ℝ := (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
      let R_tot_3 : ℝ := 6 * D_r * certBand1RateConst
      let N := Nat.floor (certMass * (n : ℝ))
      let m := egloMicroGridM p n
      let qSl_min : ℝ := Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))
      (1 + 2 * R_tot_3) * (card3 * ((N : ℝ) * (10 * ((n : ℝ) ^ 6) / qSl_min ^ 3) * (6 * Real.exp (-((Real.log (n : ℝ)) ^ 2))))) ≤
        (1 / 8 : ℝ) * egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m)
    (hRatioR :
      let p := certScheduleBaseActual
      let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
      let card3 : ℝ := (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
      let R_tot_3 : ℝ := 6 * D_r * certBand1RateConst
      let N := Nat.floor (certMass * (n : ℝ))
      let m := egloMicroGridM p n
      let B_norm_R := egloRSBnormR M_dir n
      let A_step_R := egloRSAstepR n
      let lam_R := (1 / (8 * (1 + 2 * R_tot_3) * card3)) *
        egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m
      ((n : ℝ) ^ ((20 / 100 : ℝ) * p.eta1)) *
        (2 * (max 1 (N : ℝ) * (B_norm_R * A_step_R) + (2 * B_norm_R) * lam_R / 3)) ≤ lam_R ^ 2)
    (hDriftR : ∀ j ≤ Nat.floor (certMass * (n : ℝ)),
      let p := certScheduleBaseActual
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let m := egloMicroGridM p n
      let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
      let card1D : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
      let card2D : ℝ := card1D ^ 2
      let card3 : ℝ := (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
      let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
      let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
      let p_col_max : ℝ := ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) *
          ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
        ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff) *
          ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))
      let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
      let M_cone : ℝ := (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)
      let R1_max : ℝ := certBand1RateConst / (n : ℝ)
      let H_sl_max : ℝ := egloRSHslMax p.C0 p.eta1 n
      let P_thin_max : ℝ := egloRSPthinMax p.C0 p.eta1 n
      let Δ_max : ℝ := egloRSDeltaMax p.C0 p.eta1 n
      let δ_Y_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j
      let ε_X_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j
      let osc_T3 : ℝ := (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)
      let osc_W : ℝ := 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))
      let D1 : ℕ := Fintype.card (PaperBand1DirIdx p.R0) + 1
      let D3 : ℕ := 3 * Fintype.card (PaperBand1DirIdx p.R0) + 3
      let pairCap1 : ℝ := 2 / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
      let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
      let errE : ℝ := egloRSerrE p.R0 n
      let varB : ℝ := egloRSvarB p.R0 n
      let e_single : ℝ := H_sl_max * P_thin_max + 2 * ((D1 : ℝ) ^ 3) * pairCap1 +
        (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δ_max ^ 2 + 2 * Δ_max * (D_r * R1_max)
      let B0 : ℝ := 64 * egloRScale n m
      let E_u : ℝ := (6 * card1D * e_single + card1D * errE) * B0
      (512 * egloRScale n m) *
        (card3 * (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap) +
         (3 / 2 : ℝ) * certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (3 * Δ_max) ^ 2 +
         18 * Δ_max * (D_r * R1_max)) +
      B0 * (3 * (card1D * errE) + 3 * varB ^ 2 + varB ^ 3) +
      3 * (E_u + (2 * (card1D * errE) + varB ^ 2) * (3 * B0) +
        (2 * varB + varB ^ 2) * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)) +
      3 * δ_Y_j * (2 * card2D * ε_X_j * (129 + max 1 ((D₀ : ℝ) ^ 2) + osc_W) + 2 * osc_T3 + 4 * osc_W) * egloRScale n m +
      72 * Δ_max * δ_Y_j * B0 ≤
        ((1 / 2 : ℝ) * p.c0) * egloCR n * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloRScale n m) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let rR := ruleGloEgloR p hn M_dir RB2 (egloCR n)
    μ.probOf (fun ω => prefixStop rR ω ≤ N ∧ prefixStop rR ω ≤ prefixStop rStop ω) ≤
      egloRSRTailBound p M_dir n := by
  intro p hn N RB2 spec μ rR
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hC00 : 0 ≤ p.C0 := p.C0_pos.le
  have huMax0 : 0 ≤ p.uMax := by dsimp only [p]; rw [certScheduleBaseActual_uMax]; norm_num
  have hEta0 : 0 ≤ p.eta1 := p.eta1_pos.le
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
  let card3 : ℝ := (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
  let R_tot_3 : ℝ := 6 * D_r * certBand1RateConst
  let qSl : ℕ → PaperRefinedCell p.R0 → ℝ := fun t c =>
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t c
  let isLive : EgloTripIdx p.R0 M_dir m → Prop := fun idx => egloRIsLive p.R0 idx.1.1 idx.2.1.1 idx.2.2.1
  let T_exit : EgloTripIdx p.R0 M_dir m → ℕ := fun idx => egloExitR n p.R0 idx.1.1 idx.2.1.1 idx.2.2.1
  let X : EgloTripIdx p.R0 M_dir m → (Fin 3 × PaperBand1DirIdx p.R0 → Bool) →
      (k : Fin (N + 1)) → (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ :=
    fun idx σ k pref =>
      egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (pref (Fin.last k.1)) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
      egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 (pref (Fin.last k.1)) idx.1.1 idx.2.1.1 idx.2.2.1
        (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))
  let qDen : EgloTripIdx p.R0 M_dir m → ℕ → ℝ := fun idx t =>
    qSl t idx.1.1 * qSl t idx.2.1.1 * qSl t idx.2.2.1.cell
  let rRate : EgloTripIdx p.R0 M_dir m → ℕ → (Fin 3 × PaperBand1DirIdx p.R0) → ℝ :=
    fun idx j => prod3Rates M_dir n j idx.1.1 idx.2.1.1 idx.2.2.1.cell
  let qSl_min : ℝ := Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))
  let qDen_min : ℝ := qSl_min ^ 3
  let B_norm_R : ℝ := egloRSBnormR M_dir n
  let A_step_R : ℝ := egloRSAstepR n
  let M_abs_R : ℝ := 10 * ((n : ℝ) ^ 6)
  let lam_R : ℝ := (1 / (8 * (1 + 2 * R_tot_3) * card3)) *
    egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m
  let R_F : ℝ := (n : ℝ) ^ ((20 / 100 : ℝ) * p.eta1)
  let p_bad_R : ℝ := 6 * Real.exp (-((Real.log (n : ℝ)) ^ 2))
  have hBnormPos : 0 < B_norm_R := by
    dsimp only [B_norm_R]; unfold egloRSBnormR egloRSBaff egloRSDeltaMax egloRSvarB egloRSerrE egloRSstepB egloRSe1
    unfold certAlphaDiscDerivMax certAlphaDiscStepLip
    have := egloRSBaffConst_pos p.R0 M_dir hC00 hEta0; have := certBand1RateConst_pos
    have := egloRScCap_pos; have := certMaxStageRate_pos_rs; have := egloRScale_pos (by omega : 2 ≤ n) m
    positivity
  have hAstepPos : 0 < A_step_R := by
    dsimp only [A_step_R]; unfold egloRSAstepR egloRSHslMax egloRSPthinMax egloRSDeltaMax egloRSvarB egloRSerrE egloRSstepB egloRSe1
    unfold certAlphaDiscDerivMax certAlphaDiscStepLip
    have := certBand1RateConst_pos; have := egloRScCap_pos; have := certMaxStageRate_pos_rs
    have := egloRScale_pos (by omega : 2 ≤ n) m; positivity
  have hLamPos : 0 < lam_R := by
    dsimp only [lam_R, R_tot_3, card3]
    have := egloCR_pos (by omega : 2 ≤ n); have := egloEClock_pos p n 0
    have := egloRScale_pos (by omega : 2 ≤ n) m; have := certBand1RateConst_pos.le
    have : (0 : ℝ) < (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hMain := concretePaperSpecFull_prodMetzler_truncated_firstFailure_tail_var (M_dir := M_dir) (RB2 := RB2)
    p hn3 rStop isLive T_exit X qDen rRate
    (c_bar := egloCR n) (Scale := egloRScale n m) (c_drift := (1 / 2 : ℝ) * p.c0) (R_tot := R_tot_3)
    (qDen_min := qDen_min) (B_norm := B_norm_R) (A_step := A_step_R) (M_abs := M_abs_R)
    (lam := lam_R) (R_F := R_F) (p_bad := p_bad_R)
    (egloCR_pos (by omega : 2 ≤ n)) (egloRScale_pos (by omega : 2 ≤ n) m)
    (by have := p.c0_pos; positivity) (by have := p.c0_pos; linarith only [this])
    (fun idx t => mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _))
    (by dsimp only [qDen_min, qSl_min]; positivity) hBnormPos hAstepPos
    (by dsimp only [M_abs_R]; positivity) hLamPos (by dsimp only [p_bad_R]; positivity)
    hRatioR
    -- `hQDenLo`:
    (fun idx hLive j hj hjEx => by
      have h1 := hQSlN idx.1.1 hLive.1 (j + 1) (Nat.succ_le_of_lt hj) (le_trans hjEx (min_le_left _ _))
      have h2 := hQSlN idx.2.1.1 hLive.2.1 (j + 1) (Nat.succ_le_of_lt hj) (le_trans hjEx (le_trans (min_le_right _ _) (min_le_left _ _)))
      have h3 := hQSlN idx.2.2.1.cell hLive.2.2 (j + 1) (Nat.succ_le_of_lt hj) (le_trans hjEx (le_trans (min_le_right _ _) (min_le_right _ _)))
      have hq0 : 0 ≤ qSl_min := (Real.exp_pos _).le
      calc qDen_min = qSl_min * qSl_min * qSl_min := by dsimp only [qDen_min]; ring
        _ ≤ qDen idx (j + 1) := mul_le_mul (mul_le_mul h1 h2 hq0 (Real.exp_pos _).le) h3 hq0 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    -- `hRates`:
    (fun idx _ j hj => (prod3Rates_bounds hn hM hDiv80k hMSize hnSize hRate1 idx.1.1 idx.2.1.1 idx.2.2.1.cell).1 j hj)
    -- `hRateSum`:
    (fun idx _ => (prod3Rates_bounds hn hM hDiv80k hMSize hnSize hRate1 idx.1.1 idx.2.1.1 idx.2.2.1.cell).2)
    -- `hInitAndMart`:
    (fun idx _ ω hProb => by
      have hInit0 : ω 0 = initFullState n (PaperBand1LineIdx n p.R0) := by
        by_contra hNe
        have h0 : μ.prob ω = 0 := by
          change (if ω 0 = initFullState n (PaperBand1LineIdx n p.R0) then (1 : ℝ) else 0) * _ = 0
          simp only [hNe, ↓reduceIte, zero_mul]
        linarith only [hProb, h0]
      have hZero : (∑ σ : Fin 3 × PaperBand1DirIdx p.R0 → Bool, |X idx σ 0 (pathPrefix ω 0) / qDen idx 0|) = 0 := by
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hX0 : X idx σ 0 (pathPrefix ω 0) = 0 := by
          dsimp only [X]
          have hSt0 : pathPrefix ω 0 (Fin.last (0 : Fin (N + 1)).1) = initFullState n (PaperBand1LineIdx n p.R0) := by
            unfold pathPrefix; simpa using hInit0
          have hSig : σ = prod3SigEquiv p.R0 (fun d => σ (0, d), fun d => σ (1, d), fun d => σ (2, d)) := by
            funext ⟨i, d⟩; fin_cases i <;> rfl
          rw [hSt0]
          conv_lhs => arg 1; rw [hSig]
          rw [egloROpenWt_eq_egloROpen]
          exact egloROpen_sub_egloTR_init_eq_zero hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1
            idx.1.1 idx.2.1.1 idx.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))
        rw [hX0, zero_div, abs_zero]
      rw [hZero, zero_add]
      have hRtot0 : 0 ≤ R_tot_3 := by dsimp only [R_tot_3]; have := certBand1RateConst_pos.le; positivity
      have hC3Pos : 0 < card3 := by dsimp only [card3]; exact Nat.cast_pos.mpr Fintype.card_pos
      have hLamTerm : (1 + 2 * R_tot_3) * (card3 * lam_R) =
          (1 / 8 : ℝ) * egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m := by
        dsimp only [lam_R]
        have hDen : (1 + 2 * R_tot_3) ≠ 0 := by linarith only [hRtot0]
        field_simp [hDen, hC3Pos.ne']
      have hRHSNN : 0 ≤ egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m := by
        have := egloCR_pos (by omega : 2 ≤ n); have := egloEClock_pos p n 0; have := egloRScale_pos (by omega : 2 ≤ n) m
        positivity
      have hSplit : (1 + 2 * R_tot_3) * (card3 * (lam_R + (N : ℝ) * (M_abs_R / qDen_min) * p_bad_R)) =
          (1 + 2 * R_tot_3) * (card3 * lam_R) +
          (1 + 2 * R_tot_3) * (card3 * ((N : ℝ) * (M_abs_R / qDen_min) * p_bad_R)) := by ring
      rw [hSplit, hLamTerm]
      have hBiasR' : (1 + 2 * R_tot_3) * (card3 * ((N : ℝ) * (M_abs_R / qDen_min) * p_bad_R)) ≤
          (1 / 8 : ℝ) * egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m := hBiasR
      linarith only [hBiasR', hRHSNN])
    -- `hRawAbs`:
    (fun idx _ σ j hj ω => by
      set st := ω ⟨j, Nat.lt_succ_of_lt hj⟩
      set st' := ω ⟨j + 1, Nat.succ_lt_succ hj⟩
      have hR1 := abs_egloROpenWt_le hn p.R0 M_dir RB2 hm (fun _ => 1) (fun _ => by norm_num) st' idx.1.1 idx.2.1.1 idx.2.2.1 σ
      have hR0 := abs_egloROpenWt_le hn p.R0 M_dir RB2 hm (fun _ => 1) (fun _ => by norm_num) st idx.1.1 idx.2.1.1 idx.2.2.1 σ
      have hT1 := abs_egloTR_le hn3 p.R0 M_dir RB2 hm hC00 huMax0 hEta0 (j + 1) st' idx.1.1 idx.2.1.1 idx.2.2.1
        (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))
      have hT0 := abs_egloTR_le hn3 p.R0 M_dir RB2 hm hC00 huMax0 hEta0 j st idx.1.1 idx.2.1.1 idx.2.2.1
        (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))
      have hP1 : pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) = st' := by unfold pathPrefix; congr 1
      have hP0 : pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j) = st := by unfold pathPrefix; congr 1
      dsimp only [X, M_abs_R]; rw [hP1, hP0]
      have hTri1 := abs_sub
        (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st' idx.1.1 idx.2.1.1 idx.2.2.1 σ -
         egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 (j + 1) st' idx.1.1 idx.2.1.1 idx.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)))
        (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ -
         egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st idx.1.1 idx.2.1.1 idx.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)))
      have hTri2 := abs_sub
        (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st' idx.1.1 idx.2.1.1 idx.2.2.1 σ)
        (egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 (j + 1) st' idx.1.1 idx.2.1.1 idx.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)))
      have hTri3 := abs_sub
        (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ)
        (egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st idx.1.1 idx.2.1.1 idx.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)))
      linarith only [hR1, hR0, hT1, hT0, hTri1, hTri2, hTri3])
    -- `hCondBad`:
    (fun idx hLive σ j hj ω hjCut => by
      refine condExp_le_of_pos_fiber μ ℱ j _ p_bad_R (by dsimp only [p_bad_R]; positivity) ω fun ω₀ hHist hProb => ?_
      have hjCut0 : j < prefixStop (ruleOrCut rStop (T_exit idx)) ω₀ :=
        lt_prefixStop_of_hist_eq hj.le (ruleOrCut rStop (T_exit idx)) hHist hjCut
      rcases (lt_prefixStop_ruleOrCut_iff rStop (T_exit idx) ω₀ hj.le).mp hjCut0 with ⟨hjI, hjEx⟩
      have hEx1 : j ≤ paperRefinedCellExitTick n p.R0 idx.1.1 := le_trans hjEx.le (min_le_left _ _)
      have hEx2 : j ≤ paperRefinedCellExitTick n p.R0 idx.2.1.1 := le_trans hjEx.le (le_trans (min_le_right _ _) (min_le_left _ _))
      have hEx3 : j ≤ paperRefinedCellExitTick n p.R0 idx.2.2.1.cell := le_trans hjEx.le (le_trans (min_le_right _ _) (min_le_right _ _))
      have hG := egloRS_state_good_of_lt_stop hn3 hM hDiv80k hMSize q hcCellPos hCstk A_stk
        rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk hRB2Pos hRB2GeR0 hRB2LeN hLogGe2 hnSize
        hQSlN hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN hδYLeLog hEps1Le1 hDel3 hPthinLe1
        hB1Sub hB2Sub hMvSub hInvLogQ hScaleSumN j hj ω₀ hjI hProb
      rcases hG with ⟨hNotAb, _, hNonempty, _, _, _, _, _, _, _, hCellAffBad⟩
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hNotStop : ¬ rStop jF (pathPrefix ω₀ jF) := fun hF => by
        have hLe : prefixStop rStop ω₀ ≤ j := (firstFailure_le_iff _ jF).mpr ⟨jF, le_rfl, hF⟩; omega
      have hNotQ := hCovQ jF (pathPrefix ω₀ jF) hNotStop
      have hBdy := eglo_hBdySmall_of_bound q hn3 hj.le hLogGe2 hMLe2Pow hMLeN hRB2Lo hBdyCal
      set st := ω₀ ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hPtJ : pathPrefix ω₀ jF (Fin.last j) = st := by unfold pathPrefix; congr 1
      -- Replace `X idx σ j (pathPrefix ω' j)` by `X idx σ j (pathPrefix ω₀ j)` on the fiber!
      let P_bad : FullProcessState n (PaperBand1LineIdx n p.R0) → Prop := fun s' =>
        B_norm_R < |(1 / qDen idx (j + 1)) *
          ((egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) s' idx.1.1 idx.2.1.1 idx.2.2.1 σ -
            egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 (j + 1) s' idx.1.1 idx.2.1.1 idx.2.2.1
              (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))) -
           (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ -
            egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st idx.1.1 idx.2.1.1 idx.2.2.1
              (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))))|
      rw [condExp_congr_fiber μ ℱ j ω₀ (g := badIndicator (fun ω' => P_bad (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩))) (fun ω' hH' => by
        have hAg := agree_of_pathFiltration_eq hj.le hH' ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
        have hP1 : pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) = ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ := by unfold pathPrefix; congr 1
        have hP0 : pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j) = st := by unfold pathPrefix; simpa [st] using hAg
        have hValEq : X idx σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            X idx σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩) =
            (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)
              idx.1.1 idx.2.1.1 idx.2.2.1 σ -
             egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)
              idx.1.1 idx.2.1.1 idx.2.2.1
              (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))) -
            (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st
              idx.1.1 idx.2.1.1 idx.2.2.1 σ -
             egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st
              idx.1.1 idx.2.1.1 idx.2.2.1
              (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))) := by
          dsimp only [X]; rw [hP1, hP0]
        unfold badIndicator; refine if_congr (by dsimp only [P_bad]; rw [hValEq]) rfl rfl)]
      have hStep1 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.1.1
      have hStep2 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.2.1.1
      have hStep3 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.2.2.1.cell
      have hVar1 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.1.1).2 (fun d => σ (0, d))
      have hVar2 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.2.1.1).2 (fun d => σ (1, d))
      have hVar3 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.2.2.1.cell).2 (fun d => σ (2, d))
      have hcQ1 : egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT := hTolCalN j hj
        have hB : (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) ≤ 1 :=
          pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hB0 : 0 ≤ (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) := by
          unfold certEpsDir; positivity
        have hTol1 : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        have hTol0 : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_nonneg
        have hQNN : 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_nonneg (egloCQ_pos p q (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le _)
        nlinarith only [hT, hB, hB0, hTol1, hTol0, hQNN]
      have hOpenWt3 : egloT3 hn p.R0 M_dir RB2 hm idx.1.1 idx.2.1.1 idx.2.2.1 *
          ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1).card : ℝ) ≤
          2 * (64 * egloRScale n m) * qSl j idx.2.2.1.cell := by
        have h := eglo_openWt3_le_of_not_egloQ p hn3 M_dir RB2 hRB2Pos jF (pathPrefix ω₀ jF) hNotQ hcQ1 idx.1.1 idx.2.1.1 idx.2.2 hEx3
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hOpenWt2 : (∑ ij : Fin m × Fin m,
          egloT2 hn p.R0 M_dir RB2 hm idx.1.1 ⟨idx.2.1.1, ij.1, ij.2⟩ idx.2.2.1 *
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨idx.2.1.1, ij.1, ij.2⟩).card : ℝ)) ≤
          2 * (64 * egloRScale n m) * qSl j idx.2.1.1 := by
        have h := eglo_openWt2_le_of_not_egloQ p hn3 hM hRB2Pos (egloCQ_pos p q (by omega)).le hScaleRatio
          jF (pathPrefix ω₀ jF) hNotQ hBdy idx.1.1 idx.2.1.1 idx.2.1.2 hLive.2.1 hEx2 idx.2.2.1
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hOpenWt1 : (∑ ij : Fin m × Fin m,
          egloT1 hn p.R0 M_dir RB2 hm ⟨idx.1.1, ij.1, ij.2⟩ idx.2.1.1 idx.2.2.1 *
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨idx.1.1, ij.1, ij.2⟩).card : ℝ)) ≤
          2 * (64 * egloRScale n m) * qSl j idx.1.1 := by
        have h := eglo_openWt1_le_of_not_egloQ p hn3 hM hRB2Pos (egloCQ_pos p q (by omega)).le hScaleRatio
          jF (pathPrefix ω₀ jF) hNotQ hBdy idx.1.1 idx.2.1.1 idx.1.2 hLive.1 hEx1 idx.2.2.1
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hεSqJ : ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        refine le_trans ?_ hEpsSqLe1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
          (sq_nonneg _)
      have hBadBound := condExp_badIndicator_of_cellAff_le3 (M_dir := M_dir) (RB2 := RB2) hn hj p.C0 p.uMax p.eta1
        ω₀ hProb hNotAb hNonempty idx.1.1 idx.2.1.1 idx.2.2.1.cell
        (B_aff := egloRSBaff p.R0 M_dir p.C0 p.eta1 n) (p_cell := 2 * Real.exp (-((Real.log (n : ℝ)) ^ 2)))
        P_bad
        (fun s _ hAff1 hAff2 hAff3 => by
          dsimp only [P_bad]; push Not
          set st' := stepFromCoins spec.linePts st s.1 s.2.1 s.2.2
          have hSubO : st'.openSet ⊆ st.openSet := stepFromCoins_openSet_subset _ _ _ _ _
          have hTR := egloTR_norm_step_diff_le_wt hn3 hm hC00 huMax0 hEta0 idx.1.1 idx.2.1.1 idx.2.2.1
            st st' hSubO (W_cap := 64 * egloRScale n m) (B_aff := egloRSBaff p.R0 M_dir p.C0 p.eta1 n)
            (T_max := 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) (Δ_max := egloRSDeltaMax p.C0 p.eta1 n) (varB := egloRSvarB p.R0 n)
            (by positivity) hDel3 hAff1 hAff2 hAff3
            (egloBTrip_le_64_egloRScale M_dir hn3 hRB2Pos hm idx.1.1 idx.2.1.1 idx.2.2.1)
            hOpenWt3 hOpenWt2 hOpenWt1
            (egloT3_le_24_sq_log hn3 hRB2Pos hm idx.1.1 idx.2.1.1 idx.2.2.1)
            (fun ij => egloT2_le_24_sq_log hn3 hRB2Pos hm idx.1.1 ⟨idx.2.1.1, ij.1, ij.2⟩ idx.2.2.1)
            (fun ij => egloT1_le_24_sq_log hn3 hRB2Pos hm ⟨idx.1.1, ij.1, ij.2⟩ idx.2.1.1 idx.2.2.1)
            (fun c hc => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc
              rcases hc with rfl | rfl | rfl
              · exact hStep1.1
              · exact hStep2.1
              · exact hStep3.1)
            (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) hVar1 hVar2 hVar3
          have hqPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
          have hROpen := egloROpenWt_step_diff_le_of_affected hn hm (fun _ => 1) (fun _ => by norm_num) st st' hSubO
            idx.1.1 idx.2.1.1 idx.2.2.1
            (M_v := 32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.1.1 * qSl j idx.2.1.1)
            (M_w := 52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.1.1 * qSl j idx.2.2.1.cell)
            (M_p := 52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.2.1.1 * qSl j idx.2.2.1.cell)
            (by have := (hqPos j idx.1.1).le; have := (hqPos j idx.2.1.1).le; positivity)
            (by have := (hqPos j idx.1.1).le; have := (hqPos j idx.2.2.1.cell).le; positivity)
            (by have := (hqPos j idx.2.1.1).le; have := (hqPos j idx.2.2.1.cell).le; positivity)
            (fun v hv => eglo_Mv_R_le_of_hStk3 hn3 hRB2Pos st idx.1.1 idx.2.1.1 v (le_trans hεSqJ (by norm_num))
              (hStk.hStk3 j hj ω₀ hjI idx.1.1 idx.2.1.1 idx.1.2 idx.2.1.2 hLive.1 hLive.2.1 hEx1 hEx2 v (Finset.mem_inter.mp hv).1))
            (fun w hw => eglo_Mw_R_le_of_hStk2 hn3 hRB2Pos hm st idx.1.1 idx.2.2.1 w hScaleLe4 (le_trans hεSqJ (by norm_num))
              (hStk.hStk2 j hj ω₀ hjI idx.1.1 idx.2.2.1 idx.1.2 (liveMicroCellIdx_cell_mem idx.2.2) hLive.1 hLive.2.2 hEx1 hEx3 w (Finset.mem_inter.mp hw).1))
            (fun u hu => by
              rw [band3CollinearPairs_symm]
              exact eglo_Mw_R_le_of_hStk2 hn3 hRB2Pos hm st idx.2.1.1 idx.2.2.1 u hScaleLe4 (le_trans hεSqJ (by norm_num))
                (hStk.hStk2 j hj ω₀ hjI idx.2.1.1 idx.2.2.1 idx.2.1.2 (liveMicroCellIdx_cell_mem idx.2.2) hLive.2.1 hLive.2.2 hEx2 hEx3 u (Finset.mem_inter.mp hu).1))
            σ
          have hqDenPos : 0 < qDen idx (j + 1) := mul_pos (mul_pos (hqPos _ _) (hqPos _ _)) (hqPos _ _)
          have hROpenNorm : |(1 / qDen idx (j + 1)) *
              (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st' idx.1.1 idx.2.1.1 idx.2.2.1 σ -
               egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ)| ≤
              544 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n := by
            rw [abs_mul, abs_of_pos (one_div_pos.mpr hqDenPos)]
            refine le_trans (mul_le_mul_of_nonneg_left hROpen (one_div_nonneg.mpr hqDenPos.le)) ?_
            have hA3 : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.2.2.1.cell)).card : ℝ) *
                (32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.1.1 * qSl j idx.2.1.1)) ≤
                128 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n := by
              have hEq : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.2.2.1.cell)).card : ℝ) *
                  (32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.1.1 * qSl j idx.2.1.1)) =
                  32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) *
                    (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.2.2.1.cell)).card : ℝ) / qSl (j + 1) idx.2.2.1.cell) *
                    ((qSl j idx.1.1 / qSl (j + 1) idx.1.1) * (qSl j idx.2.1.1 / qSl (j + 1) idx.2.1.1)) := by
                dsimp only [qDen]; field_simp [(hqPos _ _).ne']
              rw [hEq]
              have hR12 : (qSl j idx.1.1 / qSl (j + 1) idx.1.1) * (qSl j idx.2.1.1 / qSl (j + 1) idx.2.1.1) ≤ 4 := by
                calc _ ≤ 2 * 2 := mul_le_mul hStep1.2 hStep2.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (by norm_num)
                  _ = 4 := by norm_num
              have hM := mul_le_mul hAff3 hR12 (mul_nonneg (div_nonneg (hqPos _ _).le (hqPos _ _).le) (div_nonneg (hqPos _ _).le (hqPos _ _).le)) (egloRSBaff_pos p.R0 M_dir hC00 hEta0 hn3).le
              have hM2 := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))
              linarith only [hM2, show 32 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (egloRSBaff p.R0 M_dir p.C0 p.eta1 n * 4) =
                128 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n by ring,
                show 32 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.2.2.1.cell)).card : ℝ) / qSl (j + 1) idx.2.2.1.cell *
                  ((qSl j idx.1.1 / qSl (j + 1) idx.1.1) * (qSl j idx.2.1.1 / qSl (j + 1) idx.2.1.1))) =
                32 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.2.2.1.cell)).card : ℝ) / qSl (j + 1) idx.2.2.1.cell) *
                  ((qSl j idx.1.1 / qSl (j + 1) idx.1.1) * (qSl j idx.2.1.1 / qSl (j + 1) idx.2.1.1)) by ring]
            have hA2 : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.2.1.1)).card : ℝ) *
                (52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.1.1 * qSl j idx.2.2.1.cell)) ≤
                208 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n := by
              have hEq : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.2.1.1)).card : ℝ) *
                  (52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.1.1 * qSl j idx.2.2.1.cell)) =
                  52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) *
                    (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.2.1.1)).card : ℝ) / qSl (j + 1) idx.2.1.1) *
                    ((qSl j idx.1.1 / qSl (j + 1) idx.1.1) * (qSl j idx.2.2.1.cell / qSl (j + 1) idx.2.2.1.cell)) := by
                dsimp only [qDen]; field_simp [(hqPos _ _).ne']
              rw [hEq]
              have hR13 : (qSl j idx.1.1 / qSl (j + 1) idx.1.1) * (qSl j idx.2.2.1.cell / qSl (j + 1) idx.2.2.1.cell) ≤ 4 := by
                calc _ ≤ 2 * 2 := mul_le_mul hStep1.2 hStep3.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (by norm_num)
                  _ = 4 := by norm_num
              have hM := mul_le_mul hAff2 hR13 (mul_nonneg (div_nonneg (hqPos _ _).le (hqPos _ _).le) (div_nonneg (hqPos _ _).le (hqPos _ _).le)) (egloRSBaff_pos p.R0 M_dir hC00 hEta0 hn3).le
              have hM2 := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))
              linarith only [hM2, show 52 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (egloRSBaff p.R0 M_dir p.C0 p.eta1 n * 4) =
                208 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n by ring,
                show 52 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.2.1.1)).card : ℝ) / qSl (j + 1) idx.2.1.1 *
                  ((qSl j idx.1.1 / qSl (j + 1) idx.1.1) * (qSl j idx.2.2.1.cell / qSl (j + 1) idx.2.2.1.cell))) =
                52 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.2.1.1)).card : ℝ) / qSl (j + 1) idx.2.1.1) *
                  ((qSl j idx.1.1 / qSl (j + 1) idx.1.1) * (qSl j idx.2.2.1.cell / qSl (j + 1) idx.2.2.1.cell)) by ring]
            have hA1 : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.1)).card : ℝ) *
                (52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.2.1.1 * qSl j idx.2.2.1.cell)) ≤
                208 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n := by
              have hEq : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.1)).card : ℝ) *
                  (52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.2.1.1 * qSl j idx.2.2.1.cell)) =
                  52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) *
                    (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.1)).card : ℝ) / qSl (j + 1) idx.1.1) *
                    ((qSl j idx.2.1.1 / qSl (j + 1) idx.2.1.1) * (qSl j idx.2.2.1.cell / qSl (j + 1) idx.2.2.1.cell)) := by
                dsimp only [qDen]; field_simp [(hqPos _ _).ne']
              rw [hEq]
              have hR23 : (qSl j idx.2.1.1 / qSl (j + 1) idx.2.1.1) * (qSl j idx.2.2.1.cell / qSl (j + 1) idx.2.2.1.cell) ≤ 4 := by
                calc _ ≤ 2 * 2 := mul_le_mul hStep2.2 hStep3.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (by norm_num)
                  _ = 4 := by norm_num
              have hM := mul_le_mul hAff1 hR23 (mul_nonneg (div_nonneg (hqPos _ _).le (hqPos _ _).le) (div_nonneg (hqPos _ _).le (hqPos _ _).le)) (egloRSBaff_pos p.R0 M_dir hC00 hEta0 hn3).le
              have hM2 := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))
              linarith only [hM2, show 52 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (egloRSBaff p.R0 M_dir p.C0 p.eta1 n * 4) =
                208 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n by ring,
                show 52 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.1)).card : ℝ) / qSl (j + 1) idx.1.1 *
                  ((qSl j idx.2.1.1 / qSl (j + 1) idx.2.1.1) * (qSl j idx.2.2.1.cell / qSl (j + 1) idx.2.2.1.cell))) =
                52 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.1)).card : ℝ) / qSl (j + 1) idx.1.1) *
                  ((qSl j idx.2.1.1 / qSl (j + 1) idx.2.1.1) * (qSl j idx.2.2.1.cell / qSl (j + 1) idx.2.2.1.cell)) by ring]
            rw [mul_add, mul_add]; linarith only [hA3, hA2, hA1]
          have hSplit : (1 / qDen idx (j + 1)) *
              ((egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st' idx.1.1 idx.2.1.1 idx.2.2.1 σ -
                egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 (j + 1) st' idx.1.1 idx.2.1.1 idx.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))) -
               (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ -
                egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st idx.1.1 idx.2.1.1 idx.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)))) =
              (1 / qDen idx (j + 1)) *
                (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st' idx.1.1 idx.2.1.1 idx.2.2.1 σ -
                 egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ) -
              (1 / qDen idx (j + 1)) *
                (egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 (j + 1) st' idx.1.1 idx.2.1.1 idx.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) -
                 egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st idx.1.1 idx.2.1.1 idx.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))) := by ring
          rw [hSplit]
          have hTri := abs_sub
            ((1 / qDen idx (j + 1)) * (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st' idx.1.1 idx.2.1.1 idx.2.2.1 σ -
              egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ))
            ((1 / qDen idx (j + 1)) * (egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 (j + 1) st' idx.1.1 idx.2.1.1 idx.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) -
              egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st idx.1.1 idx.2.1.1 idx.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))))
          dsimp only [B_norm_R]; unfold egloRSBnormR; linarith only [hTri, hROpenNorm, hTR])
        (hCellAffBad idx.1.1 idx.1.2 hLive.1 hEx1)
        (hCellAffBad idx.2.1.1 idx.2.1.2 hLive.2.1 hEx2)
        (hCellAffBad idx.2.2.1.cell (liveMicroCellIdx_cell_mem idx.2.2) hLive.2.2 hEx3)
      dsimp only [p_bad_R]; linarith only [hBadBound])
    -- `hCondAbs`:
    (fun idx hLive σ j hj ω hjCut => by
      refine condExp_le_of_pos_fiber μ ℱ j _ A_step_R hAstepPos.le ω fun ω₀ hHist hProb => ?_
      have hjCut0 : j < prefixStop (ruleOrCut rStop (T_exit idx)) ω₀ :=
        lt_prefixStop_of_hist_eq hj.le (ruleOrCut rStop (T_exit idx)) hHist hjCut
      rcases (lt_prefixStop_ruleOrCut_iff rStop (T_exit idx) ω₀ hj.le).mp hjCut0 with ⟨hjI, hjEx⟩
      have hEx1 : j ≤ paperRefinedCellExitTick n p.R0 idx.1.1 := le_trans hjEx.le (min_le_left _ _)
      have hEx2 : j ≤ paperRefinedCellExitTick n p.R0 idx.2.1.1 := le_trans hjEx.le (le_trans (min_le_right _ _) (min_le_left _ _))
      have hEx3 : j ≤ paperRefinedCellExitTick n p.R0 idx.2.2.1.cell := le_trans hjEx.le (le_trans (min_le_right _ _) (min_le_right _ _))
      have hG := egloRS_state_good_of_lt_stop hn3 hM hDiv80k hMSize q hcCellPos hCstk A_stk
        rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk hRB2Pos hRB2GeR0 hRB2LeN hLogGe2 hnSize
        hQSlN hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN hδYLeLog hEps1Le1 hDel3 hPthinLe1
        hB1Sub hB2Sub hMvSub hInvLogQ hScaleSumN j hj ω₀ hjI hProb
      rcases hG with ⟨hNotAb, _, hNonempty, _, _, _, _, _, hSlackAll, hSlAll, _⟩
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hNotStop : ¬ rStop jF (pathPrefix ω₀ jF) := fun hF => by
        have hLe : prefixStop rStop ω₀ ≤ j := (firstFailure_le_iff _ jF).mpr ⟨jF, le_rfl, hF⟩; omega
      have hNotQ := hCovQ jF (pathPrefix ω₀ jF) hNotStop
      have hBdy := eglo_hBdySmall_of_bound q hn3 hj.le hLogGe2 hMLe2Pow hMLeN hRB2Lo hBdyCal
      set st := ω₀ ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hPtJ : pathPrefix ω₀ jF (Fin.last j) = st := by unfold pathPrefix; congr 1
      have hStep1 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.1.1
      have hStep2 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.2.1.1
      have hStep3 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.2.2.1.cell
      have hVar1 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.1.1).2 (fun d => σ (0, d))
      have hVar2 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.2.1.1).2 (fun d => σ (1, d))
      have hVar3 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.2.2.1.cell).2 (fun d => σ (2, d))
      have hcQ1 : egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT := hTolCalN j hj
        have hB : (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) ≤ 1 :=
          pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hB0 : 0 ≤ (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) := by
          unfold certEpsDir; positivity
        have hTol1 : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        have hTol0 : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_nonneg
        have hQNN : 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_nonneg (egloCQ_pos p q (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le _)
        nlinarith only [hT, hB, hB0, hTol1, hTol0, hQNN]
      have hOpenB3 : ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1).card : ℝ) ≤
          2 * egloScaleB n m * qSl j idx.2.2.1.cell := by
        have h := eglo_openB3_le_of_not_egloQ p hn M_dir RB2 jF (pathPrefix ω₀ jF) hNotQ hcQ1 idx.2.2 hEx3
        dsimp only at h; rwa [hPtJ] at h
      have hOpenWt3 : egloT3 hn p.R0 M_dir RB2 hm idx.1.1 idx.2.1.1 idx.2.2.1 *
          ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1).card : ℝ) ≤
          2 * (64 * egloRScale n m) * qSl j idx.2.2.1.cell := by
        have h := eglo_openWt3_le_of_not_egloQ p hn3 M_dir RB2 hRB2Pos jF (pathPrefix ω₀ jF) hNotQ hcQ1 idx.1.1 idx.2.1.1 idx.2.2 hEx3
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hOpenWt2 : (∑ ij : Fin m × Fin m,
          egloT2 hn p.R0 M_dir RB2 hm idx.1.1 ⟨idx.2.1.1, ij.1, ij.2⟩ idx.2.2.1 *
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨idx.2.1.1, ij.1, ij.2⟩).card : ℝ)) ≤
          2 * (64 * egloRScale n m) * qSl j idx.2.1.1 := by
        have h := eglo_openWt2_le_of_not_egloQ p hn3 hM hRB2Pos (egloCQ_pos p q (by omega)).le hScaleRatio
          jF (pathPrefix ω₀ jF) hNotQ hBdy idx.1.1 idx.2.1.1 idx.2.1.2 hLive.2.1 hEx2 idx.2.2.1
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hOpenWt1 : (∑ ij : Fin m × Fin m,
          egloT1 hn p.R0 M_dir RB2 hm ⟨idx.1.1, ij.1, ij.2⟩ idx.2.1.1 idx.2.2.1 *
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨idx.1.1, ij.1, ij.2⟩).card : ℝ)) ≤
          2 * (64 * egloRScale n m) * qSl j idx.1.1 := by
        have h := eglo_openWt1_le_of_not_egloQ p hn3 hM hRB2Pos (egloCQ_pos p q (by omega)).le hScaleRatio
          jF (pathPrefix ω₀ jF) hNotQ hBdy idx.1.1 idx.2.1.1 idx.1.2 hLive.1 hEx1 idx.2.2.1
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hεSqJ : ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        refine le_trans ?_ hEpsSqLe1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
          (sq_nonneg _)
      have hR1 : ∀ l : PaperBand1LineIdx n p.R0, spec.targetRate j l ≤ certBand1RateConst / (n : ℝ) := fun l =>
        band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le l.dirIdx _
      have hROpenExp := egloROpenWt_condExp_abs_diff_le hn p.R0_pos hRB2GeR0 hm hj p.C0 p.uMax p.eta1
        (fun _ => 1) (fun _ => by norm_num) idx.1.1 idx.2.1.1 idx.2.2.1 ω₀ hProb hNotAb hNonempty hSlackAll
        (R1_max := certBand1RateConst / (n : ℝ)) (H_sl_max := egloRSHslMax p.C0 p.eta1 n)
        (P_thin_max := egloRSPthinMax p.C0 p.eta1 n)
        hR1 (fun u hu _ => ⟨(hSlAll u hu).2.2.1, (hSlAll u hu).2.2.2⟩) σ
      have hTRExp := egloTR_norm_condExp_abs_diff_le_wt hn3 p.R0_pos hRB2GeR0 hm hj hC00 huMax0 hEta0
        idx.1.1 idx.2.1.1 idx.2.2.1 ω₀ hProb hNotAb hNonempty hSlackAll
        (W_cap := 64 * egloRScale n m) (R1_max := certBand1RateConst / (n : ℝ))
        (H_sl_max := egloRSHslMax p.C0 p.eta1 n) (P_thin_max := egloRSPthinMax p.C0 p.eta1 n)
        (Δ_max := egloRSDeltaMax p.C0 p.eta1 n) (varB := egloRSvarB p.R0 n)
        (div_nonneg certBand1RateConst_pos.le hnPos.le)
        (by unfold egloRSHslMax certAlphaDiscDerivMax; positivity)
        (by unfold egloRSPthinMax certAlphaDiscDerivMax; positivity) hDel3
        hR1 (fun u hu _ => ⟨(hSlAll u hu).2.2.1, (hSlAll u hu).2.2.2⟩)
        (egloBTrip_le_64_egloRScale M_dir hn3 hRB2Pos hm idx.1.1 idx.2.1.1 idx.2.2.1)
        hOpenWt3 hOpenWt2 hOpenWt1
        (fun c hc => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl
          · exact hStep1.1
          · exact hStep2.1
          · exact hStep3.1)
        (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) hVar1 hVar2 hVar3
      have hTripCard := eglo_openTripCard_le_of_hStk3 hn3 hRB2Pos hm st idx.1.1 idx.2.1.1 idx.2.2.1 hεSqJ hOpenB3
        (fun v hv => hStk.hStk3 j hj ω₀ hjI idx.1.1 idx.2.1.1 idx.1.2 idx.2.1.2 hLive.1 hLive.2.1 hEx1 hEx2 v (Finset.mem_inter.mp hv).1)
      have hqPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
      have hqDenPos : 0 < qDen idx (j + 1) := mul_pos (mul_pos (hqPos _ _) (hqPos _ _)) (hqPos _ _)
      have hTripNorm : (1 / qDen idx (j + 1)) *
          (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1,
            (band3CollinearPairs RB2 v
              (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1)
              (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.2.1.1) : ℝ)) ≤
          8 * (64 * egloRScale n m) := by
        have hR123 : qDen idx j / qDen idx (j + 1) ≤ 8 := by
          have hEq : qDen idx j / qDen idx (j + 1) =
              (qSl j idx.1.1 / qSl (j + 1) idx.1.1) *
              (qSl j idx.2.1.1 / qSl (j + 1) idx.2.1.1) *
              (qSl j idx.2.2.1.cell / qSl (j + 1) idx.2.2.1.cell) := by
            dsimp only [qDen]; field_simp [(hqPos _ _).ne']
          rw [hEq]
          calc _ ≤ (2 * 2) * 2 := mul_le_mul (mul_le_mul hStep1.2 hStep2.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (by norm_num))
                hStep3.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (by norm_num)
            _ = 8 := by norm_num
        calc _ ≤ (1 / qDen idx (j + 1)) * (64 * egloRScale n m * qDen idx j) :=
              mul_le_mul_of_nonneg_left hTripCard (one_div_nonneg.mpr hqDenPos.le)
          _ = (qDen idx j / qDen idx (j + 1)) * (64 * egloRScale n m) := by field_simp [hqDenPos.ne']
          _ ≤ 8 * (64 * egloRScale n m) := mul_le_mul_of_nonneg_right hR123 (by have := egloRScale_pos (by omega : 2 ≤ n) m; positivity)
      -- Combine via `condExp_congr_fiber` + `condExp_mono` + `condExp_add` + `condExp_const_mul`:
      rw [condExp_congr_fiber μ ℱ j ω₀ (g := fun ω' =>
        |(1 / qDen idx (j + 1)) *
          ((egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
            egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1
              (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))) -
           (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ -
            egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st idx.1.1 idx.2.1.1 idx.2.2.1
              (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))))|) (fun ω' hH' => by
        have hAg := agree_of_pathFiltration_eq hj.le hH' ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
        have hP1 : pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) = ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ := by unfold pathPrefix; congr 1
        have hP0 : pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j) = st := by unfold pathPrefix; simpa [st] using hAg
        dsimp only [X]; rw [hP1, hP0])]
      have hMono : μ.condExp ℱ j (fun ω' =>
          |(1 / qDen idx (j + 1)) *
            ((egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
              egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))) -
             (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ -
              egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st idx.1.1 idx.2.1.1 idx.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))))|) ω₀ ≤
          μ.condExp ℱ j (fun ω' =>
            (1 / qDen idx (j + 1)) *
              |egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
               egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ| +
            |(1 / qDen idx (j + 1)) *
              (egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) -
               egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st idx.1.1 idx.2.1.1 idx.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)))|) ω₀ :=
        μ.condExp_mono ℱ j (fun ω' => by
          have hSp : (1 / qDen idx (j + 1)) *
              ((egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
                egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))) -
               (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ -
                egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st idx.1.1 idx.2.1.1 idx.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)))) =
              (1 / qDen idx (j + 1)) *
                (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
                 egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ) -
              (1 / qDen idx (j + 1)) *
                (egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) -
                 egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st idx.1.1 idx.2.1.1 idx.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))) := by ring
          rw [hSp]
          refine le_trans (abs_sub _ _) ?_
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hqDenPos)]) ω₀
      rw [μ.condExp_add, μ.condExp_const_mul] at hMono
      have hRateNN : 0 ≤ D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n := by
        unfold egloRSHslMax egloRSPthinMax certAlphaDiscDerivMax; have := certBand1RateConst_pos.le; positivity
      have hPart1 : (1 / qDen idx (j + 1)) *
          μ.condExp ℱ j (fun ω' => |egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
            egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ|) ω₀ ≤
          24 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) * (64 * egloRScale n m) := by
        calc _ ≤ (1 / qDen idx (j + 1)) * (3 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) * _) :=
              mul_le_mul_of_nonneg_left hROpenExp (one_div_nonneg.mpr hqDenPos.le)
          _ = 3 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) *
                ((1 / qDen idx (j + 1)) * _) := by ring
          _ ≤ 3 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) *
                (8 * (64 * egloRScale n m)) :=
              mul_le_mul_of_nonneg_left hTripNorm (mul_nonneg (by norm_num) hRateNN)
          _ = 24 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) * (64 * egloRScale n m) := by ring
      dsimp only [A_step_R]; unfold egloRSAstepR; linarith only [hMono, hPart1, hTRExp])
    -- `hStepDrift`:
    (fun idx hLive j hj hjEx ω hjI hProb => by
      have hEx1 : j ≤ paperRefinedCellExitTick n p.R0 idx.1.1 := le_trans hjEx (min_le_left _ _)
      have hEx2 : j ≤ paperRefinedCellExitTick n p.R0 idx.2.1.1 := le_trans hjEx (le_trans (min_le_right _ _) (min_le_left _ _))
      have hEx3 : j ≤ paperRefinedCellExitTick n p.R0 idx.2.2.1.cell := le_trans hjEx (le_trans (min_le_right _ _) (min_le_right _ _))
      have hG := egloRS_state_good_of_lt_stop hn3 hM hDiv80k hMSize q hcCellPos hCstk A_stk
        rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk hRB2Pos hRB2GeR0 hRB2LeN hLogGe2 hnSize
        hQSlN hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN hδYLeLog hEps1Le1 hDel3 hPthinLe1
        hB1Sub hB2Sub hMvSub hInvLogQ hScaleSumN j hj ω hjI hProb
      rcases hG with ⟨hNotAb, _, hNonempty, hQGe, _, hColHit, hM4, hCone, hSlackAll, hSlAll, _⟩
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hNotStop : ¬ rStop jF (pathPrefix ω jF) := fun hF => by
        have hLe : prefixStop rStop ω ≤ j := (firstFailure_le_iff _ jF).mpr ⟨jF, le_rfl, hF⟩; omega
      have hNotQ := hCovQ jF (pathPrefix ω jF) hNotStop
      have hNotOsc : ¬ ruleGloOscWeight p hn M_dir RB2 D₀ jF (pathPrefix ω jF) := fun hF =>
        hCovRS jF (pathPrefix ω jF) hNotStop (Or.inr (Or.inl hF))
      have hBdy := eglo_hBdySmall_of_bound q hn3 hj.le hLogGe2 hMLe2Pow hMLeN hRB2Lo hBdyCal
      set st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
      have hStep1 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.1.1
      have hStep2 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.2.1.1
      have hStep3 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.2.2.1.cell
      have hcQ1 : egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT := hTolCalN j hj
        have hB : (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) ≤ 1 :=
          pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hB0 : 0 ≤ (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) := by
          unfold certEpsDir; positivity
        have hTol1 : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        have hTol0 : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_nonneg
        have hQNN : 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_nonneg (egloCQ_pos p q (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le _)
        nlinarith only [hT, hB, hB0, hTol1, hTol0, hQNN]
      have hcQ3 : 3 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT := hTolCalN j hj
        have hB : (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) ≤ 1 :=
          pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hB0 : 0 ≤ (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) := by
          unfold certEpsDir; positivity
        have hTol1 : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        have hTol0 : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_nonneg
        nlinarith only [hT, hB, hB0, hTol1, hTol0]
      have hOpenB3 : ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1).card : ℝ) ≤
          2 * egloScaleB n m * qSl j idx.2.2.1.cell := by
        have h := eglo_openB3_le_of_not_egloQ p hn M_dir RB2 jF (pathPrefix ω jF) hNotQ hcQ1 idx.2.2 hEx3
        dsimp only at h; rwa [hPtJ] at h
      have hOpenWt3 : egloT3 hn p.R0 M_dir RB2 hm idx.1.1 idx.2.1.1 idx.2.2.1 *
          ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1).card : ℝ) ≤
          128 * egloRScale n m * qSl j idx.2.2.1.cell := by
        have h := eglo_openWt3_le_of_not_egloQ p hn3 M_dir RB2 hRB2Pos jF (pathPrefix ω jF) hNotQ hcQ1 idx.1.1 idx.2.1.1 idx.2.2 hEx3
        dsimp only at h; rwa [hPtJ] at h
      have hOpenC2 : ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.2.1.1).card : ℝ) ≤
          ((n : ℝ) ^ 2) * qSl j idx.2.1.1 := by
        have h := eglo_openC_le_of_not_egloQ p hn3 M_dir RB2 (egloCQ_pos p q (by omega)).le hScaleSumN
          jF (pathPrefix ω jF) hNotQ hcQ3 idx.2.1.1 idx.2.1.2 hLive.2.1 hEx2
        dsimp only at h; rwa [hPtJ] at h
      have hOpenC1 : ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1).card : ℝ) ≤
          ((n : ℝ) ^ 2) * qSl j idx.1.1 := by
        have h := eglo_openC_le_of_not_egloQ p hn3 M_dir RB2 (egloCQ_pos p q (by omega)).le hScaleSumN
          jF (pathPrefix ω jF) hNotQ hcQ3 idx.1.1 idx.1.2 hLive.1 hEx1
        dsimp only at h; rwa [hPtJ] at h
      have hOpenWt2 : (∑ ij : Fin m × Fin m,
          egloT2 hn p.R0 M_dir RB2 hm idx.1.1 ⟨idx.2.1.1, ij.1, ij.2⟩ idx.2.2.1 *
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨idx.2.1.1, ij.1, ij.2⟩).card : ℝ)) ≤
          128 * egloRScale n m * qSl j idx.2.1.1 := by
        have h := eglo_openWt2_le_of_not_egloQ p hn3 hM hRB2Pos (egloCQ_pos p q (by omega)).le hScaleRatio
          jF (pathPrefix ω jF) hNotQ hBdy idx.1.1 idx.2.1.1 idx.2.1.2 hLive.2.1 hEx2 idx.2.2.1
        dsimp only at h; rwa [hPtJ] at h
      have hOpenWt1 : (∑ ij : Fin m × Fin m,
          egloT1 hn p.R0 M_dir RB2 hm ⟨idx.1.1, ij.1, ij.2⟩ idx.2.1.1 idx.2.2.1 *
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨idx.1.1, ij.1, ij.2⟩).card : ℝ)) ≤
          128 * egloRScale n m * qSl j idx.1.1 := by
        have h := eglo_openWt1_le_of_not_egloQ p hn3 hM hRB2Pos (egloCQ_pos p q (by omega)).le hScaleRatio
          jF (pathPrefix ω jF) hNotQ hBdy idx.1.1 idx.2.1.1 idx.1.2 hLive.1 hEx1 idx.2.2.1
        dsimp only at h; rwa [hPtJ] at h
      have hOscW := eglo_osc_bounds_of_not_ruleGloOscWeight p hn M_dir RB2 D₀ jF (pathPrefix ω jF) hNotOsc
        idx.1.1 idx.2.1.1 idx.1.2 idx.2.1.2 idx.2.2.1 (liveMicroCellIdx_cell_mem idx.2.2)
      have hOsc2 := (hOscW.1 hLive.2.1 hEx2).1; dsimp only at hOsc2; rw [hPtJ] at hOsc2
      have hOsc1 := (hOscW.2 hLive.1 hEx1).1; dsimp only at hOsc1; rw [hPtJ] at hOsc1
      have hTol1 : 0 < 1 - certGloCoreRelTol := by linarith only [certGloCoreRelTol_le_quarter]
      have hDriftStep := egloR_stepDrift_le (M_dir := M_dir) (RB2 := RB2) hn3 hRB2GeR0 hm hj hC00 huMax0 hEta0
        idx.1.1 idx.2.1.1 idx.2.2.1 ω hProb hNotAb hNonempty
        (fun v hvO hvIn => ⟨by
          rcases hvIn with h1 | h2 | h3
          · exact mem_livePts_of_live_le_exitTick hn p.C0 p.uMax p.eta1 hLive.1 hEx1 h1
          · exact mem_livePts_of_live_le_exitTick hn p.C0 p.uMax p.eta1 hLive.2.1 hEx2 h2
          · exact mem_livePts_of_live_le_exitTick hn p.C0 p.uMax p.eta1 hLive.2.2 hEx3 h3,
          (hSlAll v hvO).1, (hSlAll v hvO).2.1⟩)
        hSlackAll
        (Q_min := ((1 - certGloCoreRelTol) * c_cell) * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))
        (p_col_max := ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) * ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
          ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / ((1 - certGloCoreRelTol) * c_cell)) *
            ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))))
        (M_4cyc := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0))
        (M_cone := (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))
        (R1_max := certBand1RateConst / (n : ℝ))
        (H_sl_max := egloRSHslMax p.C0 p.eta1 n)
        (P_thin_max := egloRSPthinMax p.C0 p.eta1 n)
        (c_cap := egloRScCap) (L := certMaxStageRate)
        (Δ_max := egloRSDeltaMax p.C0 p.eta1 n)
        (δ_Y := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j)
        (ε_X := C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j)
        (osc_T3 := (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))
        (osc_W := 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)))
        (by positivity) (by positivity) (by positivity) (by positivity)
        (div_nonneg certBand1RateConst_pos.le hnPos.le)
        (by unfold egloRSHslMax certAlphaDiscDerivMax; positivity)
        (by unfold egloRSPthinMax certAlphaDiscDerivMax; positivity)
        egloRScCap_pos certMaxStageRate_pos_rs hDel3
        (by have := egloEClock_pos p n j; positivity) (by have := egloEClock_pos p n j; positivity)
        (by positivity) (by positivity)
        hQGe hColHit hM4 hCone
        (fun l => band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le l.dirIdx _)
        (fun c _ d => band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le d _)
        (fun u hu => ⟨(hSlAll u hu).2.2.1, (hSlAll u hu).2.2.2⟩)
        (fun c _ d => le_trans (band1CumLoadStep_mono_step M_dir n d.1 (c.band1Band d) (Nat.succ_le_of_lt hj))
          (band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize d (c.band1Band d)))
        (fun c _ d => band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n j) d.1 (c.band1Band d))
        (fun c hc => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl
          · exact hStep1.1
          · exact hStep2.1
          · exact hStep3.1)
        (fun u hu _ => hStk.hB3Pt j hj ω hjI u hu)
        hOpenB3 hOpenWt3 hOpenC2 hOpenC1 hOpenWt2 hOpenWt1
        (egloBTrip_le_64_egloRScale M_dir hn3 hRB2Pos hm idx.1.1 idx.2.1.1 idx.2.2.1)
        (fun v hv => hStk.hStk3 j hj ω hjI idx.1.1 idx.2.1.1 idx.1.2 idx.2.1.2 hLive.1 hLive.2.1 hEx1 hEx2 v (Finset.mem_inter.mp hv).1)
        (fun w hw => hStk.hStk2 j hj ω hjI idx.1.1 idx.2.2.1 idx.1.2 (liveMicroCellIdx_cell_mem idx.2.2) hLive.1 hLive.2.2 hEx1 hEx3 w (Finset.mem_inter.mp hw).1)
        (fun u hu σ₂ σ₃ => eglo_hStk1_of_hStk2 hn hm st idx.2.1.1 idx.2.2.1 u σ₂ σ₃
          (hStk.hStk2 j hj ω hjI idx.2.1.1 idx.2.2.1 idx.2.1.2 (liveMicroCellIdx_cell_mem idx.2.2) hLive.2.1 hLive.2.2 hEx2 hEx3 u (Finset.mem_inter.mp hu).1 σ₂ σ₃))
        (fun v hv => by
          have hO := hOsc3N idx.1.1 idx.2.1.1 idx.2.2.1 v hv
          linarith only [hO, show (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) =
            (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) * (n : ℝ) ^ 2 * Real.log (n : ℝ) by ring])
        hOsc2 hOsc1
      have hεSqJ : ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        refine le_trans ?_ hEpsSqLe1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
          (sq_nonneg _)
      have hTripCard := eglo_openTripCard_le_of_hStk3 hn3 hRB2Pos hm st idx.1.1 idx.2.1.1 idx.2.2.1 hεSqJ hOpenB3
        (fun v hv => hStk.hStk3 j hj ω hjI idx.1.1 idx.2.1.1 idx.1.2 idx.2.1.2 hLive.1 hLive.2.1 hEx1 hEx2 v (Finset.mem_inter.mp hv).1)
      have hqPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
      have hqDenPos : 0 < qDen idx (j + 1) := mul_pos (mul_pos (hqPos _ _) (hqPos _ _)) (hqPos _ _)
      have hTripNorm : (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1,
          (band3CollinearPairs RB2 v
            (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1)
            (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.2.1.1) : ℝ)) / qDen idx (j + 1) ≤
          512 * egloRScale n m := by
        have hR123 : qDen idx j / qDen idx (j + 1) ≤ 8 := by
          have hEq : qDen idx j / qDen idx (j + 1) =
              (qSl j idx.1.1 / qSl (j + 1) idx.1.1) *
              (qSl j idx.2.1.1 / qSl (j + 1) idx.2.1.1) *
              (qSl j idx.2.2.1.cell / qSl (j + 1) idx.2.2.1.cell) := by
            dsimp only [qDen]; field_simp [(hqPos _ _).ne']
          rw [hEq]
          calc _ ≤ (2 * 2) * 2 := mul_le_mul (mul_le_mul hStep1.2 hStep2.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (by norm_num))
                hStep3.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (by norm_num)
            _ = 8 := by norm_num
        calc _ ≤ (64 * egloRScale n m * qDen idx j) / qDen idx (j + 1) :=
              div_le_div_of_nonneg_right hTripCard hqDenPos.le
          _ = (qDen idx j / qDen idx (j + 1)) * (64 * egloRScale n m) := by field_simp [hqDenPos.ne']
          _ ≤ 8 * (64 * egloRScale n m) := mul_le_mul_of_nonneg_right hR123 (by have := egloRScale_pos (by omega : 2 ≤ n) m; positivity)
          _ = 512 * egloRScale n m := by ring
      -- Match the LHS of `hStepDrift` identically to `hDriftStep` via `pathPrefix`:
      have hLhsEq :
          (∑ σ : Fin 3 × PaperBand1DirIdx p.R0 → Bool,
            |((1 / qDen idx (j + 1)) *
                μ.condExp ℱ j (fun ω' =>
                  X idx σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
                  X idx σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩)) ω +
              (1 / qDen idx (j + 1) - 1 / qDen idx j) * X idx σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩)) -
              (metzlerOp (rRate idx j) (fun τ => if ht : j ≤ N then X idx τ ⟨j, Nat.lt_succ_of_le ht⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le ht⟩) / qDen idx j else 0) σ -
               (if ht : j ≤ N then X idx σ ⟨j, Nat.lt_succ_of_le ht⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le ht⟩) / qDen idx j else 0))|) =
          (∑ σ : Fin 3 × PaperBand1DirIdx p.R0 → Bool,
            |((1 / qDen idx (j + 1)) *
                μ.condExp ℱ j (fun ω' =>
                  (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
                   egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1
                     (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))) -
                  (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
                   egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx.1.1 idx.2.1.1 idx.2.2.1
                     (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)))) ω +
              (1 / qDen idx (j + 1) - 1 / qDen idx j) *
                (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ -
                 egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st idx.1.1 idx.2.1.1 idx.2.2.1
                   (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)))) -
              (metzlerOp (rRate idx j) (fun τ => (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 τ -
                egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st idx.1.1 idx.2.1.1 idx.2.2.1
                  (fun d => τ (0, d)) (fun d => τ (1, d)) (fun d => τ (2, d))) / qDen idx j) σ -
               (egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ -
                egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st idx.1.1 idx.2.1.1 idx.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))) / qDen idx j)|) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hjN : j ≤ N := hj.le
        simp only [hjN, ↓reduceDIte]
        have hP0 : pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j) = st := by unfold pathPrefix; congr 1
        dsimp only [X]; rw [hP0]; congr 2
      dsimp only at hDriftStep ⊢
      rw [hLhsEq]
      refine le_trans hDriftStep (le_trans ?_ (hDriftR j hj.le))
      -- Compare the two slight differences: `openTripCard / qDen(j+1) ≤ 512 * egloRScale` and `1 + 129 ≤ 129 + max 1 D₀²` and `2*(osc_T3 + osc_W) ≤ 2*osc_T3 + 4*osc_W`:
      have hMono1 := mul_le_mul_of_nonneg_right hTripNorm
        (show 0 ≤ card3 * (3 * (egloRSHslMax p.C0 p.eta1 n * egloRSPthinMax p.C0 p.eta1 n) +
            2 * (((3 * Fintype.card (PaperBand1DirIdx p.R0) + 3 : ℕ) : ℝ) ^ 3) *
              (((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) * ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
               ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / ((1 - certGloCoreRelTol) * c_cell)) *
                 ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) +
               (2 + (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) + (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) /
                 (((1 - certGloCoreRelTol) * c_cell) * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) +
               4 * (certBand1RateConst / (n : ℝ) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) ^ 2)) +
          (3 / 2 : ℝ) * certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) +
          (3 * egloRSDeltaMax p.C0 p.eta1 n) ^ 2 +
          18 * egloRSDeltaMax p.C0 p.eta1 n * (D_r * (certBand1RateConst / (n : ℝ))) by
          unfold egloRSHslMax egloRSPthinMax egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip
          have := certBand1RateConst_pos.le; positivity)
      have hMono2 :
          3 * (C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j) *
            (2 * ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
              (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) *
              (1 + 129 + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) +
             2 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)))) * egloRScale n m ≤
          3 * (C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j) *
            (2 * ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
              (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) *
              (129 + max 1 ((D₀ : ℝ) ^ 2) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) +
             2 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) + 4 * (3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)))) * egloRScale n m := by
        have h1Le : (1 : ℝ) ≤ max 1 ((D₀ : ℝ) ^ 2) := le_max_left _ _
        have hOsc0 : 0 ≤ (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) := Real.rpow_nonneg hnPos.le _
        have hIn : 2 * ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
              (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) *
              (1 + 129 + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) +
             2 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) ≤
            2 * ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
              (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) *
              (129 + max 1 ((D₀ : ℝ) ^ 2) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) +
             2 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) + 4 * (3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) := by
          have hM := mul_le_mul_of_nonneg_left (show 1 + 129 + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) ≤
            129 + max 1 ((D₀ : ℝ) ^ 2) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) by linarith only [h1Le])
            (show 0 ≤ 2 * ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
              (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) by have := egloEClock_pos p n j; positivity)
          linarith only [hM, hOsc0]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hIn (by have := egloEClock_pos p n j; positivity))
          (egloRScale_pos (by omega : 2 ≤ n) m).le
      dsimp only [egloRSerrE, egloRSvarB, egloRSstepB, egloRSe1, egloRScCap] at hMono1 ⊢
      linarith only [hMono1, hMono2])
  -- Show `rR` is IDENTICALLY equal to `hMain`'s `rFail`!
  have hRuleEq : rR = (fun k pref => ∃ r : EgloTripIdx p.R0 M_dir m, isLive r ∧ k.1 ≤ T_exit r ∧
      qDen r k.1 * (egloCR n * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloRScale n m) <
        ∑ σ : Fin 3 × PaperBand1DirIdx p.R0 → Bool, |X r σ k pref|) := by
    funext k pref; apply propext
    refine exists_congr fun idx => and_congr_right fun _ => and_congr_right fun _ => ?_
    have hSumEq : (∑ σ : Fin 3 × PaperBand1DirIdx p.R0 → Bool, |X idx σ k pref|) =
        ∑ σ₁ : Band1StateSig p.R0, ∑ σ₂ : Band1StateSig p.R0, ∑ σ₃ : Band1StateSig p.R0,
          |egloROpen hn p.R0 M_dir RB2 hm (pref (Fin.last k.1)) idx.1.1 idx.2.1.1 idx.2.2.1 σ₁ σ₂ σ₃ -
           egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 (pref (Fin.last k.1)) idx.1.1 idx.2.1.1 idx.2.2.1 σ₁ σ₂ σ₃| := by
      rw [← (prod3SigEquiv p.R0).sum_comp, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => Finset.sum_congr rfl fun σ₃ _ => ?_
      dsimp only [X]; rw [egloROpenWt_eq_egloROpen]; rfl
    rw [hSumEq]
  rw [hRuleEq]
  refine le_trans hMain ?_
  have hCard := card_egloTripIdx_le p.R0 M_dir m
  have hmSq : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hMLeN) 2
  have hCardN : (Fintype.card (EgloTripIdx p.R0 M_dir m) : ℝ) ≤
      (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) * ((n : ℝ) ^ 2) :=
    le_trans hCard (mul_le_mul_of_nonneg_left hmSq (by positivity))
  have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have h2 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith only [h1, h2, hnPos]
  unfold egloRSRTailBound
  refine add_le_add ?_ ?_
  · change 2 * (Fintype.card (EgloTripIdx p.R0 M_dir m) : ℝ) *
        (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ) * Real.exp (-R_F) ≤
      (2 * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) *
        (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) * ((n : ℝ) ^ 2) * Real.exp (-R_F)
    have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCardN (by norm_num : (0 : ℝ) ≤ 2))
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool))) (Real.exp_pos (-R_F)).le)
    linarith only [hM, show 2 * (Fintype.card (EgloTripIdx p.R0 M_dir m) : ℝ) *
        (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ) * Real.exp (-R_F) =
        (2 * (Fintype.card (EgloTripIdx p.R0 M_dir m) : ℝ)) *
          ((Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ) * Real.exp (-R_F)) by ring,
      show 2 * ((((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) * ((n : ℝ) ^ 2)) *
          ((Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ) * Real.exp (-R_F)) =
        (2 * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) *
          (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) * ((n : ℝ) ^ 2) * Real.exp (-R_F) by ring]
  · have hNp : (N : ℝ) * p_bad_R ≤ 12 * (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
      dsimp only [p_bad_R]
      have h1 := mul_le_mul_of_nonneg_right hNLe2n (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (Real.exp_pos (-((Real.log (n : ℝ)) ^ 2))).le)
      linarith only [h1, show 2 * (n : ℝ) * (6 * Real.exp (-((Real.log (n : ℝ)) ^ 2))) =
        12 * (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) by ring]
    have hM := mul_le_mul (mul_le_mul_of_nonneg_right hCardN (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool))))
      hNp (by dsimp only [p_bad_R]; positivity) (by positivity)
    linarith only [hM, show (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3 * (n : ℝ) ^ 2 *
        (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) * (12 * (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) =
        (12 * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) *
          (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) * ((n : ℝ) ^ 3) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) by ring]

set_option maxHeartbeats 3200000 in
/-- **SUB-TAIL 5 DISCHARGED (`ruleGloEgloRHat`, `χ ≠ 1`)**:
    Complete first-failure tail bound `≤ egloRSRHatTailBound p M_dir D₀ n → 0` on
    `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` at `certScheduleBaseActual`. -/
theorem concretePaperSpecFull_egloRHat_tail_discharged
    {n M_dir D₀ : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir) (hD₀ : 0 < D₀)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    {c_cell C_stk : ℝ} (hcCellPos : 0 < c_cell) (hCstk : 0 ≤ C_stk) (A_stk : ℕ)
    (rExtExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))))
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))))
    (hCovCore : ∀ k pref, ¬ rStop k pref →
      ¬ ruleGloCore (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k pref)
    (hCovExt : ∀ k pref, ¬ rStop k pref →
      ¬ ruleExtActual (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.eta1 rExtExtra k pref)
    (hCovQ : ∀ k pref, ¬ rStop k pref →
      ¬ ruleGloEgloQ certScheduleBaseActual (by omega : 0 < n) M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) (egloCQ certScheduleBaseActual q n) k pref)
    (hCovRS : ∀ k pref, ¬ rStop k pref →
      ¬ ruleGloEgloRSWithOsc certScheduleBaseActual (by omega : 0 < n) M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀
        (egloCR n) (egloCS certScheduleBaseActual q n) k pref)
    (hStk : EgloRSDepth1StkBound hn3 M_dir (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ C_stk A_stk rStop)
    (hRB2Pos : 1 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
    (hRB2GeR0 : certScheduleBaseActual.R0 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
    (hRB2LeN : Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) ≤ n)
    (hRB2Lo : (n : ℝ) ^ certScheduleBaseActual.eta1 / 2 ≤ ((Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℕ) : ℝ))
    (hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ))
    (hMLe2Pow : (egloMicroGridM certScheduleBaseActual n : ℝ) ≤ 2 * (n : ℝ) ^ (certScheduleBaseActual.eta1 / 3))
    (hMLeN : egloMicroGridM certScheduleBaseActual n ≤ n)
    (hScaleLe4 : egloScaleB n (egloMicroGridM certScheduleBaseActual n) ≤ 4 * ((n : ℝ) ^ 2))
    (hScaleRatio : egloScaleB n (egloMicroGridM certScheduleBaseActual n) ≤
      2 * (((n / egloMicroGridM certScheduleBaseActual n) ^ 2 : ℕ) : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hQSlN : ∀ c : PaperRefinedCell certScheduleBaseActual.R0, paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
        Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
            (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
            certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k c)
    (hActN : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k,
        c_cell * ((n : ℝ) ^ 2) ≤ ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) *
          ∏ d : PaperBand1DirIdx certScheduleBaseActual.R0, band1BetaTotStepGen (gridTreeGet certStageGrid)
            (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d) ∧
        c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
            (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
            certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k c ∧
        2 ≤ concreteQRef (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k c)
    (hTgtLt1 : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).targetRate k l < 1)
    (hLineSum : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      let st := certStageOfStep n k
      let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
      (∑ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir st,
        unifiedStagePCell certScheduleBaseActual.R0 M_dir st c *
          (((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c ∩
            latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
           ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))) ≤
        (band1BarLambda M_dir st l.dir b + (2 / 1000 : ℝ) * certEpsDir) / (n : ℝ))
    (hGeomN : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ {d : ℤ × ℤ}, IsPrimitiveVec d → d ≠ (0, 0) → ∀ v : Fin n × Fin n,
      let lamC : PaperRefinedCell certScheduleBaseActual.R0 → ℝ := fun c =>
        (165000 : ℝ) * lambdaLine (Set.indicator (paperRefinedPoly certScheduleBaseActual.R0 M_dir c) (fun _ => (1 : ℝ)))
          d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
      (∀ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir (certStageOfStep n k), 0 ≤ lamC c) ∧
      (∑ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir (certStageOfStep n k), lamC c ≤ (165000 : ℝ) / (rInfVec d : ℝ)) ∧
      (∀ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir (certStageOfStep n k),
        isBand2SubstCell (by omega : 0 < n) certScheduleBaseActual.R0 M_dir (lineThroughPt d v) c →
        unifiedStagePCell certScheduleBaseActual.R0 M_dir (certStageOfStep n k) c *
          (((lineThroughPt d v ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) /
            ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ)) ≤ lamC c / (n : ℝ)))
    (hGrazN :
      48 / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((9 / 100000 : ℝ) * certEps0) ∧
      16 * (extMomentOrder n : ℝ) / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) ∧
      (2 * ((paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card : ℝ)) *
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℝ) *
        ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) ≤ 0.40)
    (hTolCalN : ∀ k < Nat.floor (certMass * (n : ℝ)),
      3 * egloCQ certScheduleBaseActual q n * (egloEClock certScheduleBaseActual n k) ^ ((6 : ℝ) / 5) ≤
        certGloCoreRelTol * ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)))
    (hδYLeLog : C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) *
      ((n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 8))) ≤ Real.log (n : ℝ) / (n : ℝ))
    (hEpsSqLe1 : ((Fintype.card (Band1StateSig certScheduleBaseActual.R0) : ℝ) ^ 2) *
      (C_stk * (Real.log (n : ℝ)) ^ A_stk * ((n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 8)))) ≤ 1)
    (hEps1Le1 : (Fintype.card (Band1StateSig certScheduleBaseActual.R0) : ℝ) *
      (C_stk * (Real.log (n : ℝ)) ^ A_stk * ((n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 8)))) ≤ 1)
    (hDel3 : 3 * egloRSDeltaMax certScheduleBaseActual.C0 certScheduleBaseActual.eta1 n ≤ 1)
    (hPthinLe1 : egloRSPthinMax certScheduleBaseActual.C0 certScheduleBaseActual.eta1 n ≤ 1)
    (hB1Sub : 16 * (extMomentOrder n : ℝ) /
      Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤ (n : ℝ))
    (hB2Sub : (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℝ) *
      (16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) +
        (extMomentOrder n : ℝ) / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))))) *
      (9 * certScheduleBaseActual.C0 * certScheduleBaseActual.eta1 * Real.log (n : ℝ)) ≤ (n : ℝ) * Real.log (n : ℝ))
    (hMvSub : ((Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) * (n / M_dir + 2) : ℕ) : ℝ) *
      (certBand1RateConst / (n : ℝ)) ≤ 2 * ((Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * certBand1RateConst))
    (hInvLogQ : 1 / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) +
      ((Real.log (n : ℝ)) ^ 2) / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤ (n : ℝ))
    (hScaleSumN : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      0 < polyArea certScheduleBaseActual.R0 M_dir c →
      let m := egloMicroGridM certScheduleBaseActual n
      let hm : 0 < m := egloMicroGridM_pos certScheduleBaseActual n
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
      (nonEmptySq.card : ℝ) * egloScaleB n m ≤
        3 * ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (hOsc3N : ∀ (c₁ c₂ : PaperRefinedCell certScheduleBaseActual.R0)
      (B₃ : MicroSubCell certScheduleBaseActual.R0 (egloMicroGridM certScheduleBaseActual n)),
      ∀ v ∈ microSubCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (egloMicroGridM_pos certScheduleBaseActual n) B₃,
        |(band3CollinearPairs (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) v
            (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₁)
            (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₂) : ℝ) -
          egloT3 (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
            (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
            (egloMicroGridM_pos certScheduleBaseActual n) c₁ c₂ B₃| ≤
          ((n : ℝ) ^ (-(0.065 : ℝ) * certScheduleBaseActual.eta1)) * ((n : ℝ) ^ (2 : ℕ)) * Real.log (n : ℝ))
    -- R̂-specific calibrations (from `exists_N_egloRS_R_calibrations`):
    (hRate1 : 3 * (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    (hBdyCal :
      let p := certScheduleBaseActual
      let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
      egloCQ p q n * ((n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1)) * (48 + 64 * (K_bdy : ℝ)) ≤ 64)
    (hInitRHat :
      let p := certScheduleBaseActual
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let m := egloMicroGridM p n
      let C_col : ℝ := ((16 + 2 * Fintype.card (PaperBand1DirIdx p.R0)) * (4 * max 1 p.R0 * D₀ + 1) : ℕ)
      let C_blk : ℝ := ((D₀ ^ 2 * (57 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)) : ℕ) : ℝ)
      2 * C_col * (n : ℝ) * ((2 * (n / RB2) + 1 : ℕ) : ℝ) * egloScaleB n m +
      (C_col + C_blk * (3 : ℝ)) * ((n / m + 1 : ℕ) : ℝ) *
        (8 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) +
      2 * (m : ℝ) ^ 2 * (C_blk * (3 : ℝ) * ((n / m + 1 : ℕ) : ℝ)) *
        (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) ≤
      (1 / 4 : ℝ) * egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m)
    (hBiasR :
      let p := certScheduleBaseActual
      let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
      let card3 : ℝ := (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
      let R_tot_3 : ℝ := 6 * D_r * certBand1RateConst
      let N := Nat.floor (certMass * (n : ℝ))
      let m := egloMicroGridM p n
      let qSl_min : ℝ := Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))
      (1 + 2 * R_tot_3) * (card3 * ((N : ℝ) * (10 * ((n : ℝ) ^ 6) / qSl_min ^ 3) * (6 * Real.exp (-((Real.log (n : ℝ)) ^ 2))))) ≤
        (1 / 8 : ℝ) * egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m)
    (hRatioR :
      let p := certScheduleBaseActual
      let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
      let card3 : ℝ := (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
      let R_tot_3 : ℝ := 6 * D_r * certBand1RateConst
      let N := Nat.floor (certMass * (n : ℝ))
      let m := egloMicroGridM p n
      let B_norm_R := egloRSBnormR M_dir n
      let A_step_R := egloRSAstepR n
      let lam_R := (1 / (8 * (1 + 2 * R_tot_3) * card3)) *
        egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m
      ((n : ℝ) ^ ((20 / 100 : ℝ) * p.eta1)) *
        (2 * (max 1 (N : ℝ) * (B_norm_R * A_step_R) + (2 * B_norm_R) * lam_R / 3)) ≤ lam_R ^ 2)
    (hDriftR : ∀ j ≤ Nat.floor (certMass * (n : ℝ)),
      let p := certScheduleBaseActual
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let m := egloMicroGridM p n
      let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
      let card1D : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
      let card2D : ℝ := card1D ^ 2
      let card3 : ℝ := (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
      let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
      let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
      let p_col_max : ℝ := ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) *
          ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
        ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff) *
          ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))
      let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
      let M_cone : ℝ := (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)
      let R1_max : ℝ := certBand1RateConst / (n : ℝ)
      let H_sl_max : ℝ := egloRSHslMax p.C0 p.eta1 n
      let P_thin_max : ℝ := egloRSPthinMax p.C0 p.eta1 n
      let Δ_max : ℝ := egloRSDeltaMax p.C0 p.eta1 n
      let δ_Y_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j
      let ε_X_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j
      let osc_T3 : ℝ := (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)
      let osc_W : ℝ := 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))
      let D1 : ℕ := Fintype.card (PaperBand1DirIdx p.R0) + 1
      let D3 : ℕ := 3 * Fintype.card (PaperBand1DirIdx p.R0) + 3
      let pairCap1 : ℝ := 2 / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
      let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
      let errE : ℝ := egloRSerrE p.R0 n
      let varB : ℝ := egloRSvarB p.R0 n
      let e_single : ℝ := H_sl_max * P_thin_max + 2 * ((D1 : ℝ) ^ 3) * pairCap1 +
        (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δ_max ^ 2 + 2 * Δ_max * (D_r * R1_max)
      let B0 : ℝ := 64 * egloRScale n m
      let E_u : ℝ := (6 * card1D * e_single + card1D * errE) * B0
      (512 * egloRScale n m) *
        (card3 * (3 * (H_sl_max * P_thin_max) + (2 * ((D3 : ℝ) ^ 3)) * pairCap) +
         (3 / 2 : ℝ) * certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (3 * Δ_max) ^ 2 +
         18 * Δ_max * (D_r * R1_max)) +
      B0 * (3 * (card1D * errE) + 3 * varB ^ 2 + varB ^ 3) +
      3 * (E_u + (2 * (card1D * errE) + varB ^ 2) * (3 * B0) +
        (2 * varB + varB ^ 2) * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)) +
      3 * δ_Y_j * (2 * card2D * ε_X_j * (129 + max 1 ((D₀ : ℝ) ^ 2) + osc_W) + 2 * osc_T3 + 4 * osc_W) * egloRScale n m +
      72 * Δ_max * δ_Y_j * B0 ≤
        ((1 / 2 : ℝ) * p.c0) * egloCR n * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloRScale n m) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let rRHat := ruleGloEgloRHat p hn M_dir RB2 D₀ (egloCR n)
    μ.probOf (fun ω => prefixStop rRHat ω ≤ N ∧ prefixStop rRHat ω ≤ prefixStop rStop ω) ≤
      egloRSRHatTailBound p M_dir D₀ n := by
  intro p hn N RB2 spec μ rRHat
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hC00 : 0 ≤ p.C0 := p.C0_pos.le
  have huMax0 : 0 ≤ p.uMax := by dsimp only [p]; rw [certScheduleBaseActual_uMax]; norm_num
  have hEta0 : 0 ≤ p.eta1 := p.eta1_pos.le
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
  let card3 : ℝ := (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
  let R_tot_3 : ℝ := 6 * D_r * certBand1RateConst
  let qSl : ℕ → PaperRefinedCell p.R0 → ℝ := fun t c =>
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t c
  let isLive : EgloTripCharIdx p.R0 M_dir D₀ m → Prop := fun idx => egloRIsLive p.R0 idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
  let T_exit : EgloTripCharIdx p.R0 M_dir D₀ m → ℕ := fun idx => egloExitR n p.R0 idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
  let X : EgloTripCharIdx p.R0 M_dir D₀ m → (Fin 3 × PaperBand1DirIdx p.R0 → Bool) →
      (k : Fin (N + 1)) → (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ :=
    fun idx σ k pref =>
      egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (pref (Fin.last k.1))
        idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
      egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k.1 (pref (Fin.last k.1))
        idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
        (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2
  let qDen : EgloTripCharIdx p.R0 M_dir D₀ m → ℕ → ℝ := fun idx t =>
    qSl t idx.1.1.1 * qSl t idx.1.2.1.1 * qSl t idx.1.2.2.1.cell
  let rRate : EgloTripCharIdx p.R0 M_dir D₀ m → ℕ → (Fin 3 × PaperBand1DirIdx p.R0) → ℝ :=
    fun idx j => prod3Rates M_dir n j idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1.cell
  let qSl_min : ℝ := Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))
  let qDen_min : ℝ := qSl_min ^ 3
  let B_norm_R : ℝ := egloRSBnormR M_dir n
  let A_step_R : ℝ := egloRSAstepR n
  let M_abs_R : ℝ := 10 * ((n : ℝ) ^ 6)
  let lam_R : ℝ := (1 / (8 * (1 + 2 * R_tot_3) * card3)) *
    egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m
  let R_F : ℝ := (n : ℝ) ^ ((20 / 100 : ℝ) * p.eta1)
  let p_bad_R : ℝ := 6 * Real.exp (-((Real.log (n : ℝ)) ^ 2))
  have hBnormPos : 0 < B_norm_R := by
    dsimp only [B_norm_R]; unfold egloRSBnormR egloRSBaff egloRSDeltaMax egloRSvarB egloRSerrE egloRSstepB egloRSe1
    unfold certAlphaDiscDerivMax certAlphaDiscStepLip
    have := egloRSBaffConst_pos p.R0 M_dir hC00 hEta0; have := certBand1RateConst_pos
    have := egloRScCap_pos; have := certMaxStageRate_pos_rs; have := egloRScale_pos (by omega : 2 ≤ n) m
    positivity
  have hAstepPos : 0 < A_step_R := by
    dsimp only [A_step_R]; unfold egloRSAstepR egloRSHslMax egloRSPthinMax egloRSDeltaMax egloRSvarB egloRSerrE egloRSstepB egloRSe1
    unfold certAlphaDiscDerivMax certAlphaDiscStepLip
    have := certBand1RateConst_pos; have := egloRScCap_pos; have := certMaxStageRate_pos_rs
    have := egloRScale_pos (by omega : 2 ≤ n) m; positivity
  have hLamPos : 0 < lam_R := by
    dsimp only [lam_R, R_tot_3, card3]
    have := egloCR_pos (by omega : 2 ≤ n); have := egloEClock_pos p n 0
    have := egloRScale_pos (by omega : 2 ≤ n) m; have := certBand1RateConst_pos.le
    have : (0 : ℝ) < (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hMain := concretePaperSpecFull_prodMetzler_truncated_firstFailure_tail_var (M_dir := M_dir) (RB2 := RB2)
    p hn3 rStop isLive T_exit X qDen rRate
    (c_bar := egloCR n) (Scale := egloRScale n m) (c_drift := (1 / 2 : ℝ) * p.c0) (R_tot := R_tot_3)
    (qDen_min := qDen_min) (B_norm := B_norm_R) (A_step := A_step_R) (M_abs := M_abs_R)
    (lam := lam_R) (R_F := R_F) (p_bad := p_bad_R)
    (egloCR_pos (by omega : 2 ≤ n)) (egloRScale_pos (by omega : 2 ≤ n) m)
    (by have := p.c0_pos; positivity) (by have := p.c0_pos; linarith only [this])
    (fun idx t => mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _))
    (by dsimp only [qDen_min, qSl_min]; positivity) hBnormPos hAstepPos
    (by dsimp only [M_abs_R]; positivity) hLamPos (by dsimp only [p_bad_R]; positivity)
    hRatioR
    -- `hQDenLo`:
    (fun idx hLive j hj hjEx => by
      have h1 := hQSlN idx.1.1.1 hLive.1 (j + 1) (Nat.succ_le_of_lt hj) (le_trans hjEx (min_le_left _ _))
      have h2 := hQSlN idx.1.2.1.1 hLive.2.1 (j + 1) (Nat.succ_le_of_lt hj) (le_trans hjEx (le_trans (min_le_right _ _) (min_le_left _ _)))
      have h3 := hQSlN idx.1.2.2.1.cell hLive.2.2 (j + 1) (Nat.succ_le_of_lt hj) (le_trans hjEx (le_trans (min_le_right _ _) (min_le_right _ _)))
      have hq0 : 0 ≤ qSl_min := (Real.exp_pos _).le
      calc qDen_min = qSl_min * qSl_min * qSl_min := by dsimp only [qDen_min]; ring
        _ ≤ qDen idx (j + 1) := mul_le_mul (mul_le_mul h1 h2 hq0 (Real.exp_pos _).le) h3 hq0 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    -- `hRates`:
    (fun idx _ j hj => (prod3Rates_bounds hn hM hDiv80k hMSize hnSize hRate1 idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1.cell).1 j hj)
    -- `hRateSum`:
    (fun idx _ => (prod3Rates_bounds hn hM hDiv80k hMSize hnSize hRate1 idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1.cell).2)
    -- `hInitAndMart`:
    (fun idx _ ω hProb => by
      have hInit0 : ω 0 = initFullState n (PaperBand1LineIdx n p.R0) := by
        by_contra hNe
        have h0 : μ.prob ω = 0 := by
          change (if ω 0 = initFullState n (PaperBand1LineIdx n p.R0) then (1 : ℝ) else 0) * _ = 0
          simp only [hNe, ↓reduceIte, zero_mul]
        linarith only [hProb, h0]
      have hQDen0 : qDen idx 0 = 1 := by
        have h1 : ∀ c, qSl 0 c = 1 := fun c => by dsimp only [qSl]; unfold concreteQSlHatGen concreteAlphaTotGen; simp
        dsimp only [qDen]; rw [h1, h1, h1]; ring
      have hInitSum : (∑ σ : Fin 3 × PaperBand1DirIdx p.R0 → Bool, |X idx σ 0 (pathPrefix ω 0) / qDen idx 0|) ≤
          (1 / 4 : ℝ) * egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m := by
        have hSt0 : pathPrefix ω 0 (Fin.last (0 : Fin (N + 1)).1) = initFullState n (PaperBand1LineIdx n p.R0) := by
          unfold pathPrefix; simpa using hInit0
        have hEq : (∑ σ : Fin 3 × PaperBand1DirIdx p.R0 → Bool, |X idx σ 0 (pathPrefix ω 0) / qDen idx 0|) =
            ∑ σ₁ : Band1StateSig p.R0, ∑ σ₂ : Band1StateSig p.R0, ∑ σ₃ : Band1StateSig p.R0,
              |egloRHat hn p.R0 M_dir RB2 D₀ hm (initFullState n (PaperBand1LineIdx n p.R0))
                idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ₁ σ₂ σ₃ idx.2.1 idx.2.2 -
               egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 0 (initFullState n (PaperBand1LineIdx n p.R0))
                idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ₁ σ₂ σ₃ idx.2.1 idx.2.2| := by
          rw [hQDen0]; simp_rw [div_one]
          rw [← (prod3SigEquiv p.R0).sum_comp, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => Finset.sum_congr rfl fun σ₃ _ => ?_
          dsimp only [X]; rw [hSt0, egloROpenWt_eq_egloRHat]; rfl
        rw [hEq]
        exact le_trans
          (egloRHat_sub_egloTRHat_init_le hn3 hM hRB2Pos hD₀ hm p.C0 p.uMax p.eta1
            idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 idx.2.1 idx.2.2)
          hInitRHat
      have hRtot0 : 0 ≤ R_tot_3 := by dsimp only [R_tot_3]; have := certBand1RateConst_pos.le; positivity
      have hC3Pos : 0 < card3 := by dsimp only [card3]; exact Nat.cast_pos.mpr Fintype.card_pos
      have hLamTerm : (1 + 2 * R_tot_3) * (card3 * lam_R) =
          (1 / 8 : ℝ) * egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m := by
        dsimp only [lam_R]
        have hDen : (1 + 2 * R_tot_3) ≠ 0 := by linarith only [hRtot0]
        field_simp [hDen, hC3Pos.ne']
      have hSplit : (1 + 2 * R_tot_3) * (card3 * (lam_R + (N : ℝ) * (M_abs_R / qDen_min) * p_bad_R)) =
          (1 + 2 * R_tot_3) * (card3 * lam_R) +
          (1 + 2 * R_tot_3) * (card3 * ((N : ℝ) * (M_abs_R / qDen_min) * p_bad_R)) := by ring
      rw [hSplit, hLamTerm]
      have hBiasR' : (1 + 2 * R_tot_3) * (card3 * ((N : ℝ) * (M_abs_R / qDen_min) * p_bad_R)) ≤
          (1 / 8 : ℝ) * egloCR n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloRScale n m := hBiasR
      linarith only [hInitSum, hBiasR'])
    -- `hRawAbs`:
    (fun idx _ σ j hj ω => by
      set st := ω ⟨j, Nat.lt_succ_of_lt hj⟩
      set st' := ω ⟨j + 1, Nat.succ_lt_succ hj⟩
      have hR1 := abs_egloROpenWt_le hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2)
        (egloCharWeight_abs_le_one D₀ idx.2.1 idx.2.2) st' idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ
      have hR0 := abs_egloROpenWt_le hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2)
        (egloCharWeight_abs_le_one D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ
      have hT1 := abs_egloTRHat_le hn3 p.R0 M_dir RB2 D₀ hm hC00 huMax0 hEta0 (j + 1) st'
        idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2
      have hT0 := abs_egloTRHat_le hn3 p.R0 M_dir RB2 D₀ hm hC00 huMax0 hEta0 j st
        idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2
      have hP1 : pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) = st' := by unfold pathPrefix; congr 1
      have hP0 : pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j) = st := by unfold pathPrefix; congr 1
      dsimp only [X, M_abs_R]; rw [hP1, hP0]
      have hTri1 := abs_sub
        (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st' idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
         egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) st' idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
           (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2)
        (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
         egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
           (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2)
      have hTri2 := abs_sub
        (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st' idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ)
        (egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) st' idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
          (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2)
      have hTri3 := abs_sub
        (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ)
        (egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
          (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2)
      have hn6NN : (0 : ℝ) ≤ (n : ℝ) ^ 6 := pow_nonneg hnPos.le 6
      linarith only [hR1, hR0, hT1, hT0, hTri1, hTri2, hTri3, hn6NN])
    -- `hCondBad`:
    (fun idx hLive σ j hj ω hjCut => by
      refine condExp_le_of_pos_fiber μ ℱ j _ p_bad_R (by dsimp only [p_bad_R]; positivity) ω fun ω₀ hHist hProb => ?_
      have hjCut0 : j < prefixStop (ruleOrCut rStop (T_exit idx)) ω₀ :=
        lt_prefixStop_of_hist_eq hj.le (ruleOrCut rStop (T_exit idx)) hHist hjCut
      rcases (lt_prefixStop_ruleOrCut_iff rStop (T_exit idx) ω₀ hj.le).mp hjCut0 with ⟨hjI, hjEx⟩
      have hEx1 : j ≤ paperRefinedCellExitTick n p.R0 idx.1.1.1 := le_trans hjEx.le (min_le_left _ _)
      have hEx2 : j ≤ paperRefinedCellExitTick n p.R0 idx.1.2.1.1 := le_trans hjEx.le (le_trans (min_le_right _ _) (min_le_left _ _))
      have hEx3 : j ≤ paperRefinedCellExitTick n p.R0 idx.1.2.2.1.cell := le_trans hjEx.le (le_trans (min_le_right _ _) (min_le_right _ _))
      have hG := egloRS_state_good_of_lt_stop hn3 hM hDiv80k hMSize q hcCellPos hCstk A_stk
        rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk hRB2Pos hRB2GeR0 hRB2LeN hLogGe2 hnSize
        hQSlN hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN hδYLeLog hEps1Le1 hDel3 hPthinLe1
        hB1Sub hB2Sub hMvSub hInvLogQ hScaleSumN j hj ω₀ hjI hProb
      rcases hG with ⟨hNotAb, _, hNonempty, _, _, _, _, _, _, _, hCellAffBad⟩
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hNotStop : ¬ rStop jF (pathPrefix ω₀ jF) := fun hF => by
        have hLe : prefixStop rStop ω₀ ≤ j := (firstFailure_le_iff _ jF).mpr ⟨jF, le_rfl, hF⟩; omega
      have hNotQ := hCovQ jF (pathPrefix ω₀ jF) hNotStop
      have hBdy := eglo_hBdySmall_of_bound q hn3 hj.le hLogGe2 hMLe2Pow hMLeN hRB2Lo hBdyCal
      set st := ω₀ ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hPtJ : pathPrefix ω₀ jF (Fin.last j) = st := by unfold pathPrefix; congr 1
      let P_bad : FullProcessState n (PaperBand1LineIdx n p.R0) → Prop := fun s' =>
        B_norm_R < |(1 / qDen idx (j + 1)) *
          ((egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) s' idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
            egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) s' idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
              (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2) -
           (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
            egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
              (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2))|
      rw [condExp_congr_fiber μ ℱ j ω₀ (g := badIndicator (fun ω' => P_bad (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩))) (fun ω' hH' => by
        have hAg := agree_of_pathFiltration_eq hj.le hH' ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
        have hP1 : pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) = ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ := by unfold pathPrefix; congr 1
        have hP0 : pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j) = st := by unfold pathPrefix; simpa [st] using hAg
        have hValEq : X idx σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            X idx σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩) =
            (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)
              idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
             egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)
              idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
              (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2) -
            (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st
              idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
             egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st
              idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
              (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2) := by
          dsimp only [X]; rw [hP1, hP0]
        unfold badIndicator; refine if_congr (by dsimp only [P_bad]; rw [hValEq]) rfl rfl)]
      have hStep1 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.1.1.1
      have hStep2 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.1.2.1.1
      have hStep3 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.1.2.2.1.cell
      have hVar1 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.1.1.1).2 (fun d => σ (0, d))
      have hVar2 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.1.2.1.1).2 (fun d => σ (1, d))
      have hVar3 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.1.2.2.1.cell).2 (fun d => σ (2, d))
      have hcQ1 : egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT := hTolCalN j hj
        have hB : (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) ≤ 1 :=
          pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hB0 : 0 ≤ (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) := by
          unfold certEpsDir; positivity
        have hTol1 : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        have hTol0 : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_nonneg
        have hQNN : 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_nonneg (egloCQ_pos p q (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le _)
        nlinarith only [hT, hB, hB0, hTol1, hTol0, hQNN]
      have hOpenWt3 : egloT3 hn p.R0 M_dir RB2 hm idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 *
          ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1).card : ℝ) ≤
          2 * (64 * egloRScale n m) * qSl j idx.1.2.2.1.cell := by
        have h := eglo_openWt3_le_of_not_egloQ p hn3 M_dir RB2 hRB2Pos jF (pathPrefix ω₀ jF) hNotQ hcQ1 idx.1.1.1 idx.1.2.1.1 idx.1.2.2 hEx3
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hOpenWt2 : (∑ ij : Fin m × Fin m,
          egloT2 hn p.R0 M_dir RB2 hm idx.1.1.1 ⟨idx.1.2.1.1, ij.1, ij.2⟩ idx.1.2.2.1 *
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨idx.1.2.1.1, ij.1, ij.2⟩).card : ℝ)) ≤
          2 * (64 * egloRScale n m) * qSl j idx.1.2.1.1 := by
        have h := eglo_openWt2_le_of_not_egloQ p hn3 hM hRB2Pos (egloCQ_pos p q (by omega)).le hScaleRatio
          jF (pathPrefix ω₀ jF) hNotQ hBdy idx.1.1.1 idx.1.2.1.1 idx.1.2.1.2 hLive.2.1 hEx2 idx.1.2.2.1
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hOpenWt1 : (∑ ij : Fin m × Fin m,
          egloT1 hn p.R0 M_dir RB2 hm ⟨idx.1.1.1, ij.1, ij.2⟩ idx.1.2.1.1 idx.1.2.2.1 *
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨idx.1.1.1, ij.1, ij.2⟩).card : ℝ)) ≤
          2 * (64 * egloRScale n m) * qSl j idx.1.1.1 := by
        have h := eglo_openWt1_le_of_not_egloQ p hn3 hM hRB2Pos (egloCQ_pos p q (by omega)).le hScaleRatio
          jF (pathPrefix ω₀ jF) hNotQ hBdy idx.1.1.1 idx.1.2.1.1 idx.1.1.2 hLive.1 hEx1 idx.1.2.2.1
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hεSqJ : ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        refine le_trans ?_ hEpsSqLe1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
          (sq_nonneg _)
      have hBadBound := condExp_badIndicator_of_cellAff_le3 (M_dir := M_dir) (RB2 := RB2) hn hj p.C0 p.uMax p.eta1
        ω₀ hProb hNotAb hNonempty idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1.cell
        (B_aff := egloRSBaff p.R0 M_dir p.C0 p.eta1 n) (p_cell := 2 * Real.exp (-((Real.log (n : ℝ)) ^ 2)))
        P_bad
        (fun s _ hAff1 hAff2 hAff3 => by
          dsimp only [P_bad]; push Not
          set st' := stepFromCoins spec.linePts st s.1 s.2.1 s.2.2
          have hSubO : st'.openSet ⊆ st.openSet := stepFromCoins_openSet_subset _ _ _ _ _
          have hTR := egloTRHat_norm_step_diff_le hn3 hm hC00 huMax0 hEta0 idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
            st st' hSubO (W_cap := 64 * egloRScale n m) (B_aff := egloRSBaff p.R0 M_dir p.C0 p.eta1 n)
            (T_max := 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) (Δ_max := egloRSDeltaMax p.C0 p.eta1 n) (varB := egloRSvarB p.R0 n)
            (by positivity) hDel3 hAff1 hAff2 hAff3
            (egloBTrip_le_64_egloRScale M_dir hn3 hRB2Pos hm idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1)
            hOpenWt3 hOpenWt2 hOpenWt1
            (egloT3_le_24_sq_log hn3 hRB2Pos hm idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1)
            (fun ij => egloT2_le_24_sq_log hn3 hRB2Pos hm idx.1.1.1 ⟨idx.1.2.1.1, ij.1, ij.2⟩ idx.1.2.2.1)
            (fun ij => egloT1_le_24_sq_log hn3 hRB2Pos hm ⟨idx.1.1.1, ij.1, ij.2⟩ idx.1.2.1.1 idx.1.2.2.1)
            (fun c hc => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc
              rcases hc with rfl | rfl | rfl
              · exact hStep1.1
              · exact hStep2.1
              · exact hStep3.1)
            (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2 hVar1 hVar2 hVar3
          have hqPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
          have hROpen := egloROpenWt_step_diff_le_of_affected hn hm (egloCharWeight D₀ idx.2.1 idx.2.2)
            (egloCharWeight_abs_le_one D₀ idx.2.1 idx.2.2) st st' hSubO
            idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
            (M_v := 32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.1.1.1 * qSl j idx.1.2.1.1)
            (M_w := 52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.1.1.1 * qSl j idx.1.2.2.1.cell)
            (M_p := 52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.1.2.1.1 * qSl j idx.1.2.2.1.cell)
            (by have := (hqPos j idx.1.1.1).le; have := (hqPos j idx.1.2.1.1).le; positivity)
            (by have := (hqPos j idx.1.1.1).le; have := (hqPos j idx.1.2.2.1.cell).le; positivity)
            (by have := (hqPos j idx.1.2.1.1).le; have := (hqPos j idx.1.2.2.1.cell).le; positivity)
            (fun v hv => eglo_Mv_R_le_of_hStk3 hn3 hRB2Pos st idx.1.1.1 idx.1.2.1.1 v (le_trans hεSqJ (by norm_num))
              (hStk.hStk3 j hj ω₀ hjI idx.1.1.1 idx.1.2.1.1 idx.1.1.2 idx.1.2.1.2 hLive.1 hLive.2.1 hEx1 hEx2 v (Finset.mem_inter.mp hv).1))
            (fun w hw => eglo_Mw_R_le_of_hStk2 hn3 hRB2Pos hm st idx.1.1.1 idx.1.2.2.1 w hScaleLe4 (le_trans hεSqJ (by norm_num))
              (hStk.hStk2 j hj ω₀ hjI idx.1.1.1 idx.1.2.2.1 idx.1.1.2 (liveMicroCellIdx_cell_mem idx.1.2.2) hLive.1 hLive.2.2 hEx1 hEx3 w (Finset.mem_inter.mp hw).1))
            (fun u hu => by
              rw [band3CollinearPairs_symm]
              exact eglo_Mw_R_le_of_hStk2 hn3 hRB2Pos hm st idx.1.2.1.1 idx.1.2.2.1 u hScaleLe4 (le_trans hεSqJ (by norm_num))
                (hStk.hStk2 j hj ω₀ hjI idx.1.2.1.1 idx.1.2.2.1 idx.1.2.1.2 (liveMicroCellIdx_cell_mem idx.1.2.2) hLive.2.1 hLive.2.2 hEx2 hEx3 u (Finset.mem_inter.mp hu).1))
            σ
          have hqDenPos : 0 < qDen idx (j + 1) := mul_pos (mul_pos (hqPos _ _) (hqPos _ _)) (hqPos _ _)
          have hROpenNorm : |(1 / qDen idx (j + 1)) *
              (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st' idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
               egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ)| ≤
              544 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n := by
            rw [abs_mul, abs_of_pos (one_div_pos.mpr hqDenPos)]
            refine le_trans (mul_le_mul_of_nonneg_left hROpen (one_div_nonneg.mpr hqDenPos.le)) ?_
            have hA3 : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.2.2.1.cell)).card : ℝ) *
                (32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.1.1.1 * qSl j idx.1.2.1.1)) ≤
                128 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n := by
              have hEq : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.2.2.1.cell)).card : ℝ) *
                  (32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.1.1.1 * qSl j idx.1.2.1.1)) =
                  32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) *
                    (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.2.2.1.cell)).card : ℝ) / qSl (j + 1) idx.1.2.2.1.cell) *
                    ((qSl j idx.1.1.1 / qSl (j + 1) idx.1.1.1) * (qSl j idx.1.2.1.1 / qSl (j + 1) idx.1.2.1.1)) := by
                dsimp only [qDen]; field_simp [(hqPos _ _).ne']
              rw [hEq]
              have hR12 : (qSl j idx.1.1.1 / qSl (j + 1) idx.1.1.1) * (qSl j idx.1.2.1.1 / qSl (j + 1) idx.1.2.1.1) ≤ 4 := by
                calc _ ≤ 2 * 2 := mul_le_mul hStep1.2 hStep2.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (by norm_num)
                  _ = 4 := by norm_num
              have hM := mul_le_mul hAff3 hR12 (mul_nonneg (div_nonneg (hqPos _ _).le (hqPos _ _).le) (div_nonneg (hqPos _ _).le (hqPos _ _).le)) (egloRSBaff_pos p.R0 M_dir hC00 hEta0 hn3).le
              have hM2 := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))
              linarith only [hM2, show 32 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (egloRSBaff p.R0 M_dir p.C0 p.eta1 n * 4) =
                128 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n by ring,
                show 32 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.2.2.1.cell)).card : ℝ) / qSl (j + 1) idx.1.2.2.1.cell *
                  ((qSl j idx.1.1.1 / qSl (j + 1) idx.1.1.1) * (qSl j idx.1.2.1.1 / qSl (j + 1) idx.1.2.1.1))) =
                32 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.2.2.1.cell)).card : ℝ) / qSl (j + 1) idx.1.2.2.1.cell) *
                  ((qSl j idx.1.1.1 / qSl (j + 1) idx.1.1.1) * (qSl j idx.1.2.1.1 / qSl (j + 1) idx.1.2.1.1)) by ring]
            have hA2 : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1)).card : ℝ) *
                (52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.1.1.1 * qSl j idx.1.2.2.1.cell)) ≤
                208 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n := by
              have hEq : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1)).card : ℝ) *
                  (52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.1.1.1 * qSl j idx.1.2.2.1.cell)) =
                  52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) *
                    (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1)).card : ℝ) / qSl (j + 1) idx.1.2.1.1) *
                    ((qSl j idx.1.1.1 / qSl (j + 1) idx.1.1.1) * (qSl j idx.1.2.2.1.cell / qSl (j + 1) idx.1.2.2.1.cell)) := by
                dsimp only [qDen]; field_simp [(hqPos _ _).ne']
              rw [hEq]
              have hR13 : (qSl j idx.1.1.1 / qSl (j + 1) idx.1.1.1) * (qSl j idx.1.2.2.1.cell / qSl (j + 1) idx.1.2.2.1.cell) ≤ 4 := by
                calc _ ≤ 2 * 2 := mul_le_mul hStep1.2 hStep3.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (by norm_num)
                  _ = 4 := by norm_num
              have hM := mul_le_mul hAff2 hR13 (mul_nonneg (div_nonneg (hqPos _ _).le (hqPos _ _).le) (div_nonneg (hqPos _ _).le (hqPos _ _).le)) (egloRSBaff_pos p.R0 M_dir hC00 hEta0 hn3).le
              have hM2 := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))
              linarith only [hM2, show 52 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (egloRSBaff p.R0 M_dir p.C0 p.eta1 n * 4) =
                208 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n by ring,
                show 52 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1)).card : ℝ) / qSl (j + 1) idx.1.2.1.1 *
                  ((qSl j idx.1.1.1 / qSl (j + 1) idx.1.1.1) * (qSl j idx.1.2.2.1.cell / qSl (j + 1) idx.1.2.2.1.cell))) =
                52 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1)).card : ℝ) / qSl (j + 1) idx.1.2.1.1) *
                  ((qSl j idx.1.1.1 / qSl (j + 1) idx.1.1.1) * (qSl j idx.1.2.2.1.cell / qSl (j + 1) idx.1.2.2.1.cell)) by ring]
            have hA1 : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.1.1)).card : ℝ) *
                (52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.1.2.1.1 * qSl j idx.1.2.2.1.cell)) ≤
                208 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n := by
              have hEq : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.1.1)).card : ℝ) *
                  (52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.1.2.1.1 * qSl j idx.1.2.2.1.cell)) =
                  52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) *
                    (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.1.1)).card : ℝ) / qSl (j + 1) idx.1.1.1) *
                    ((qSl j idx.1.2.1.1 / qSl (j + 1) idx.1.2.1.1) * (qSl j idx.1.2.2.1.cell / qSl (j + 1) idx.1.2.2.1.cell)) := by
                dsimp only [qDen]; field_simp [(hqPos _ _).ne']
              rw [hEq]
              have hR23 : (qSl j idx.1.2.1.1 / qSl (j + 1) idx.1.2.1.1) * (qSl j idx.1.2.2.1.cell / qSl (j + 1) idx.1.2.2.1.cell) ≤ 4 := by
                calc _ ≤ 2 * 2 := mul_le_mul hStep2.2 hStep3.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (by norm_num)
                  _ = 4 := by norm_num
              have hM := mul_le_mul hAff1 hR23 (mul_nonneg (div_nonneg (hqPos _ _).le (hqPos _ _).le) (div_nonneg (hqPos _ _).le (hqPos _ _).le)) (egloRSBaff_pos p.R0 M_dir hC00 hEta0 hn3).le
              have hM2 := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))
              linarith only [hM2, show 52 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (egloRSBaff p.R0 M_dir p.C0 p.eta1 n * 4) =
                208 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n by ring,
                show 52 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.1.1)).card : ℝ) / qSl (j + 1) idx.1.1.1 *
                  ((qSl j idx.1.2.1.1 / qSl (j + 1) idx.1.2.1.1) * (qSl j idx.1.2.2.1.cell / qSl (j + 1) idx.1.2.2.1.cell))) =
                52 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.1.1)).card : ℝ) / qSl (j + 1) idx.1.1.1) *
                  ((qSl j idx.1.2.1.1 / qSl (j + 1) idx.1.2.1.1) * (qSl j idx.1.2.2.1.cell / qSl (j + 1) idx.1.2.2.1.cell)) by ring]
            rw [mul_add, mul_add]; linarith only [hA3, hA2, hA1]
          have hSplit : (1 / qDen idx (j + 1)) *
              ((egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st' idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
                egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) st' idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2) -
               (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
                egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2)) =
              (1 / qDen idx (j + 1)) *
                (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st' idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
                 egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ) -
              (1 / qDen idx (j + 1)) *
                (egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) st' idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2 -
                 egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2) := by ring
          rw [hSplit]
          have hTri := abs_sub
            ((1 / qDen idx (j + 1)) * (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st' idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
              egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ))
            ((1 / qDen idx (j + 1)) * (egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) st' idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2 -
              egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2))
          have hCoeffLe : (66 * egloRSDeltaMax p.C0 p.eta1 n + 21 * egloRSvarB p.R0 n) * (64 * egloRScale n m) ≤
              (72 * egloRSDeltaMax p.C0 p.eta1 n + 24 * egloRSvarB p.R0 n) * (64 * egloRScale n m) := by
            have hD0 : 0 ≤ egloRSDeltaMax p.C0 p.eta1 n := by unfold egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
            have hV0 : 0 ≤ egloRSvarB p.R0 n := by
              unfold egloRSvarB egloRSerrE egloRSstepB egloRSe1
              have := certBand1RateConst_pos.le; have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity
            exact mul_le_mul_of_nonneg_right (by linarith only [hD0, hV0]) (by have := egloRScale_pos (by omega : 2 ≤ n) m; positivity)
          dsimp only [B_norm_R]; unfold egloRSBnormR; linarith only [hTri, hROpenNorm, hTR, hCoeffLe])
        (hCellAffBad idx.1.1.1 idx.1.1.2 hLive.1 hEx1)
        (hCellAffBad idx.1.2.1.1 idx.1.2.1.2 hLive.2.1 hEx2)
        (hCellAffBad idx.1.2.2.1.cell (liveMicroCellIdx_cell_mem idx.1.2.2) hLive.2.2 hEx3)
      dsimp only [p_bad_R]; linarith only [hBadBound])
    -- `hCondAbs`:
    (fun idx hLive σ j hj ω hjCut => by
      refine condExp_le_of_pos_fiber μ ℱ j _ A_step_R hAstepPos.le ω fun ω₀ hHist hProb => ?_
      have hjCut0 : j < prefixStop (ruleOrCut rStop (T_exit idx)) ω₀ :=
        lt_prefixStop_of_hist_eq hj.le (ruleOrCut rStop (T_exit idx)) hHist hjCut
      rcases (lt_prefixStop_ruleOrCut_iff rStop (T_exit idx) ω₀ hj.le).mp hjCut0 with ⟨hjI, hjEx⟩
      have hEx1 : j ≤ paperRefinedCellExitTick n p.R0 idx.1.1.1 := le_trans hjEx.le (min_le_left _ _)
      have hEx2 : j ≤ paperRefinedCellExitTick n p.R0 idx.1.2.1.1 := le_trans hjEx.le (le_trans (min_le_right _ _) (min_le_left _ _))
      have hEx3 : j ≤ paperRefinedCellExitTick n p.R0 idx.1.2.2.1.cell := le_trans hjEx.le (le_trans (min_le_right _ _) (min_le_right _ _))
      have hG := egloRS_state_good_of_lt_stop hn3 hM hDiv80k hMSize q hcCellPos hCstk A_stk
        rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk hRB2Pos hRB2GeR0 hRB2LeN hLogGe2 hnSize
        hQSlN hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN hδYLeLog hEps1Le1 hDel3 hPthinLe1
        hB1Sub hB2Sub hMvSub hInvLogQ hScaleSumN j hj ω₀ hjI hProb
      rcases hG with ⟨hNotAb, _, hNonempty, _, _, _, _, _, hSlackAll, hSlAll, _⟩
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hNotStop : ¬ rStop jF (pathPrefix ω₀ jF) := fun hF => by
        have hLe : prefixStop rStop ω₀ ≤ j := (firstFailure_le_iff _ jF).mpr ⟨jF, le_rfl, hF⟩; omega
      have hNotQ := hCovQ jF (pathPrefix ω₀ jF) hNotStop
      have hBdy := eglo_hBdySmall_of_bound q hn3 hj.le hLogGe2 hMLe2Pow hMLeN hRB2Lo hBdyCal
      set st := ω₀ ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hPtJ : pathPrefix ω₀ jF (Fin.last j) = st := by unfold pathPrefix; congr 1
      have hStep1 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.1.1.1
      have hStep2 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.1.2.1.1
      have hStep3 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.1.2.2.1.cell
      have hVar1 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.1.1.1).2 (fun d => σ (0, d))
      have hVar2 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.1.2.1.1).2 (fun d => σ (1, d))
      have hVar3 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.1.2.2.1.cell).2 (fun d => σ (2, d))
      have hcQ1 : egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT := hTolCalN j hj
        have hB : (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) ≤ 1 :=
          pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hB0 : 0 ≤ (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) := by
          unfold certEpsDir; positivity
        have hTol1 : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        have hTol0 : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_nonneg
        have hQNN : 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_nonneg (egloCQ_pos p q (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le _)
        nlinarith only [hT, hB, hB0, hTol1, hTol0, hQNN]
      have hOpenB3 : ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1).card : ℝ) ≤
          2 * egloScaleB n m * qSl j idx.1.2.2.1.cell := by
        have h := eglo_openB3_le_of_not_egloQ p hn M_dir RB2 jF (pathPrefix ω₀ jF) hNotQ hcQ1 idx.1.2.2 hEx3
        dsimp only at h; rwa [hPtJ] at h
      have hOpenWt3 : egloT3 hn p.R0 M_dir RB2 hm idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 *
          ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1).card : ℝ) ≤
          2 * (64 * egloRScale n m) * qSl j idx.1.2.2.1.cell := by
        have h := eglo_openWt3_le_of_not_egloQ p hn3 M_dir RB2 hRB2Pos jF (pathPrefix ω₀ jF) hNotQ hcQ1 idx.1.1.1 idx.1.2.1.1 idx.1.2.2 hEx3
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hOpenWt2 : (∑ ij : Fin m × Fin m,
          egloT2 hn p.R0 M_dir RB2 hm idx.1.1.1 ⟨idx.1.2.1.1, ij.1, ij.2⟩ idx.1.2.2.1 *
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨idx.1.2.1.1, ij.1, ij.2⟩).card : ℝ)) ≤
          2 * (64 * egloRScale n m) * qSl j idx.1.2.1.1 := by
        have h := eglo_openWt2_le_of_not_egloQ p hn3 hM hRB2Pos (egloCQ_pos p q (by omega)).le hScaleRatio
          jF (pathPrefix ω₀ jF) hNotQ hBdy idx.1.1.1 idx.1.2.1.1 idx.1.2.1.2 hLive.2.1 hEx2 idx.1.2.2.1
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hOpenWt1 : (∑ ij : Fin m × Fin m,
          egloT1 hn p.R0 M_dir RB2 hm ⟨idx.1.1.1, ij.1, ij.2⟩ idx.1.2.1.1 idx.1.2.2.1 *
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨idx.1.1.1, ij.1, ij.2⟩).card : ℝ)) ≤
          2 * (64 * egloRScale n m) * qSl j idx.1.1.1 := by
        have h := eglo_openWt1_le_of_not_egloQ p hn3 hM hRB2Pos (egloCQ_pos p q (by omega)).le hScaleRatio
          jF (pathPrefix ω₀ jF) hNotQ hBdy idx.1.1.1 idx.1.2.1.1 idx.1.1.2 hLive.1 hEx1 idx.1.2.2.1
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hεSqJ : ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        refine le_trans ?_ hEpsSqLe1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
          (sq_nonneg _)
      have hR1 : ∀ l : PaperBand1LineIdx n p.R0, spec.targetRate j l ≤ certBand1RateConst / (n : ℝ) := fun l =>
        band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le l.dirIdx _
      have hROpenExp := egloROpenWt_condExp_abs_diff_le hn p.R0_pos hRB2GeR0 hm hj p.C0 p.uMax p.eta1
        (egloCharWeight D₀ idx.2.1 idx.2.2) (egloCharWeight_abs_le_one D₀ idx.2.1 idx.2.2)
        idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 ω₀ hProb hNotAb hNonempty hSlackAll
        (R1_max := certBand1RateConst / (n : ℝ)) (H_sl_max := egloRSHslMax p.C0 p.eta1 n)
        (P_thin_max := egloRSPthinMax p.C0 p.eta1 n)
        hR1 (fun u hu _ => ⟨(hSlAll u hu).2.2.1, (hSlAll u hu).2.2.2⟩) σ
      have hTRExp := egloTRHat_norm_condExp_abs_diff_le hn3 p.R0_pos hRB2GeR0 hm hj hC00 huMax0 hEta0
        idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 ω₀ hProb hNotAb hNonempty hSlackAll
        (W_cap := 64 * egloRScale n m) (R1_max := certBand1RateConst / (n : ℝ))
        (H_sl_max := egloRSHslMax p.C0 p.eta1 n) (P_thin_max := egloRSPthinMax p.C0 p.eta1 n)
        (Δ_max := egloRSDeltaMax p.C0 p.eta1 n) (varB := egloRSvarB p.R0 n)
        (div_nonneg certBand1RateConst_pos.le hnPos.le)
        (by unfold egloRSHslMax certAlphaDiscDerivMax; positivity)
        (by unfold egloRSPthinMax certAlphaDiscDerivMax; positivity) hDel3
        hR1 (fun u hu _ => ⟨(hSlAll u hu).2.2.1, (hSlAll u hu).2.2.2⟩)
        (egloBTrip_le_64_egloRScale M_dir hn3 hRB2Pos hm idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1)
        hOpenWt3 hOpenWt2 hOpenWt1
        (fun c hc => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl
          · exact hStep1.1
          · exact hStep2.1
          · exact hStep3.1)
        (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2 hVar1 hVar2 hVar3
      have hTripCard := eglo_openTripCard_le_of_hStk3 hn3 hRB2Pos hm st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 hεSqJ hOpenB3
        (fun v hv => hStk.hStk3 j hj ω₀ hjI idx.1.1.1 idx.1.2.1.1 idx.1.1.2 idx.1.2.1.2 hLive.1 hLive.2.1 hEx1 hEx2 v (Finset.mem_inter.mp hv).1)
      have hqPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
      have hqDenPos : 0 < qDen idx (j + 1) := mul_pos (mul_pos (hqPos _ _) (hqPos _ _)) (hqPos _ _)
      have hTripNorm : (1 / qDen idx (j + 1)) *
          (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1,
            (band3CollinearPairs RB2 v
              (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1.1)
              (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1) : ℝ)) ≤
          8 * (64 * egloRScale n m) := by
        have hR123 : qDen idx j / qDen idx (j + 1) ≤ 8 := by
          have hEq : qDen idx j / qDen idx (j + 1) =
              (qSl j idx.1.1.1 / qSl (j + 1) idx.1.1.1) *
              (qSl j idx.1.2.1.1 / qSl (j + 1) idx.1.2.1.1) *
              (qSl j idx.1.2.2.1.cell / qSl (j + 1) idx.1.2.2.1.cell) := by
            dsimp only [qDen]; field_simp [(hqPos _ _).ne']
          rw [hEq]
          calc _ ≤ (2 * 2) * 2 := mul_le_mul (mul_le_mul hStep1.2 hStep2.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (by norm_num))
                hStep3.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (by norm_num)
            _ = 8 := by norm_num
        calc _ ≤ (1 / qDen idx (j + 1)) * (64 * egloRScale n m * qDen idx j) :=
              mul_le_mul_of_nonneg_left hTripCard (one_div_nonneg.mpr hqDenPos.le)
          _ = (qDen idx j / qDen idx (j + 1)) * (64 * egloRScale n m) := by field_simp [hqDenPos.ne']
          _ ≤ 8 * (64 * egloRScale n m) := mul_le_mul_of_nonneg_right hR123 (by have := egloRScale_pos (by omega : 2 ≤ n) m; positivity)
      rw [condExp_congr_fiber μ ℱ j ω₀ (g := fun ω' =>
        |(1 / qDen idx (j + 1)) *
          ((egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
            egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
              (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2) -
           (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
            egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
              (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2))|) (fun ω' hH' => by
        have hAg := agree_of_pathFiltration_eq hj.le hH' ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
        have hP1 : pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) = ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ := by unfold pathPrefix; congr 1
        have hP0 : pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j) = st := by unfold pathPrefix; simpa [st] using hAg
        dsimp only [X]; rw [hP1, hP0])]
      have hMono : μ.condExp ℱ j (fun ω' =>
          |(1 / qDen idx (j + 1)) *
            ((egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
              egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2) -
             (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
              egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2))|) ω₀ ≤
          μ.condExp ℱ j (fun ω' =>
            (1 / qDen idx (j + 1)) *
              |egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
               egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ| +
            |(1 / qDen idx (j + 1)) *
              (egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2 -
               egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2)|) ω₀ :=
        μ.condExp_mono ℱ j (fun ω' => by
          have hSp : (1 / qDen idx (j + 1)) *
              ((egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
                egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2) -
               (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
                egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2)) =
              (1 / qDen idx (j + 1)) *
                (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
                 egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ) -
              (1 / qDen idx (j + 1)) *
                (egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2 -
                 egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2) := by ring
          rw [hSp]
          refine le_trans (abs_sub _ _) ?_
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hqDenPos)]) ω₀
      rw [μ.condExp_add, μ.condExp_const_mul] at hMono
      have hRateNN : 0 ≤ D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n := by
        unfold egloRSHslMax egloRSPthinMax certAlphaDiscDerivMax; have := certBand1RateConst_pos.le; positivity
      have hPart1 : (1 / qDen idx (j + 1)) *
          μ.condExp ℱ j (fun ω' => |egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
            egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ|) ω₀ ≤
          24 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) * (64 * egloRScale n m) := by
        calc _ ≤ (1 / qDen idx (j + 1)) * (3 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) * _) :=
              mul_le_mul_of_nonneg_left hROpenExp (one_div_nonneg.mpr hqDenPos.le)
          _ = 3 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) *
                ((1 / qDen idx (j + 1)) * _) := by ring
          _ ≤ 3 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) *
                (8 * (64 * egloRScale n m)) :=
              mul_le_mul_of_nonneg_left hTripNorm (mul_nonneg (by norm_num) hRateNN)
          _ = 24 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) * (64 * egloRScale n m) := by ring
      have hCoeffLe : (18 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) +
            66 * egloRSDeltaMax p.C0 p.eta1 n + 21 * egloRSvarB p.R0 n) * (64 * egloRScale n m) ≤
          (18 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) +
            72 * egloRSDeltaMax p.C0 p.eta1 n + 24 * egloRSvarB p.R0 n) * (64 * egloRScale n m) := by
        have hD0 : 0 ≤ egloRSDeltaMax p.C0 p.eta1 n := by unfold egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
        have hV0 : 0 ≤ egloRSvarB p.R0 n := by
          unfold egloRSvarB egloRSerrE egloRSstepB egloRSe1
          have := certBand1RateConst_pos.le; have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity
        exact mul_le_mul_of_nonneg_right (by linarith only [hD0, hV0]) (by have := egloRScale_pos (by omega : 2 ≤ n) m; positivity)
      dsimp only [A_step_R]; unfold egloRSAstepR; linarith only [hMono, hPart1, hTRExp, hCoeffLe])
    -- `hStepDrift`:
    (fun idx hLive j hj hjEx ω hjI hProb => by
      have hEx1 : j ≤ paperRefinedCellExitTick n p.R0 idx.1.1.1 := le_trans hjEx (min_le_left _ _)
      have hEx2 : j ≤ paperRefinedCellExitTick n p.R0 idx.1.2.1.1 := le_trans hjEx (le_trans (min_le_right _ _) (min_le_left _ _))
      have hEx3 : j ≤ paperRefinedCellExitTick n p.R0 idx.1.2.2.1.cell := le_trans hjEx (le_trans (min_le_right _ _) (min_le_right _ _))
      have hG := egloRS_state_good_of_lt_stop hn3 hM hDiv80k hMSize q hcCellPos hCstk A_stk
        rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk hRB2Pos hRB2GeR0 hRB2LeN hLogGe2 hnSize
        hQSlN hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN hδYLeLog hEps1Le1 hDel3 hPthinLe1
        hB1Sub hB2Sub hMvSub hInvLogQ hScaleSumN j hj ω hjI hProb
      rcases hG with ⟨hNotAb, _, hNonempty, hQGe, _, hColHit, hM4, hCone, hSlackAll, hSlAll, _⟩
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hNotStop : ¬ rStop jF (pathPrefix ω jF) := fun hF => by
        have hLe : prefixStop rStop ω ≤ j := (firstFailure_le_iff _ jF).mpr ⟨jF, le_rfl, hF⟩; omega
      have hNotQ := hCovQ jF (pathPrefix ω jF) hNotStop
      have hNotOsc : ¬ ruleGloOscWeight p hn M_dir RB2 D₀ jF (pathPrefix ω jF) := fun hF =>
        hCovRS jF (pathPrefix ω jF) hNotStop (Or.inr (Or.inl hF))
      have hBdy := eglo_hBdySmall_of_bound q hn3 hj.le hLogGe2 hMLe2Pow hMLeN hRB2Lo hBdyCal
      set st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
      have hStep1 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.1.1.1
      have hStep2 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.1.2.1.1
      have hStep3 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.1.2.2.1.cell
      have hcQ1 : egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT := hTolCalN j hj
        have hB : (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) ≤ 1 :=
          pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hB0 : 0 ≤ (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) := by
          unfold certEpsDir; positivity
        have hTol1 : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        have hTol0 : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_nonneg
        have hQNN : 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_nonneg (egloCQ_pos p q (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le _)
        nlinarith only [hT, hB, hB0, hTol1, hTol0, hQNN]
      have hcQ3 : 3 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT := hTolCalN j hj
        have hB : (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) ≤ 1 :=
          pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hB0 : 0 ≤ (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) := by
          unfold certEpsDir; positivity
        have hTol1 : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        have hTol0 : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_nonneg
        nlinarith only [hT, hB, hB0, hTol1, hTol0]
      have hOpenB3 : ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1).card : ℝ) ≤
          2 * egloScaleB n m * qSl j idx.1.2.2.1.cell := by
        have h := eglo_openB3_le_of_not_egloQ p hn M_dir RB2 jF (pathPrefix ω jF) hNotQ hcQ1 idx.1.2.2 hEx3
        dsimp only at h; rwa [hPtJ] at h
      have hOpenWt3 : egloT3 hn p.R0 M_dir RB2 hm idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 *
          ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1).card : ℝ) ≤
          128 * egloRScale n m * qSl j idx.1.2.2.1.cell := by
        have h := eglo_openWt3_le_of_not_egloQ p hn3 M_dir RB2 hRB2Pos jF (pathPrefix ω jF) hNotQ hcQ1 idx.1.1.1 idx.1.2.1.1 idx.1.2.2 hEx3
        dsimp only at h; rwa [hPtJ] at h
      have hOpenC2 : ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1).card : ℝ) ≤
          ((n : ℝ) ^ 2) * qSl j idx.1.2.1.1 := by
        have h := eglo_openC_le_of_not_egloQ p hn3 M_dir RB2 (egloCQ_pos p q (by omega)).le hScaleSumN
          jF (pathPrefix ω jF) hNotQ hcQ3 idx.1.2.1.1 idx.1.2.1.2 hLive.2.1 hEx2
        dsimp only at h; rwa [hPtJ] at h
      have hOpenC1 : ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1.1).card : ℝ) ≤
          ((n : ℝ) ^ 2) * qSl j idx.1.1.1 := by
        have h := eglo_openC_le_of_not_egloQ p hn3 M_dir RB2 (egloCQ_pos p q (by omega)).le hScaleSumN
          jF (pathPrefix ω jF) hNotQ hcQ3 idx.1.1.1 idx.1.1.2 hLive.1 hEx1
        dsimp only at h; rwa [hPtJ] at h
      have hOpenWt2 : (∑ ij : Fin m × Fin m,
          egloT2 hn p.R0 M_dir RB2 hm idx.1.1.1 ⟨idx.1.2.1.1, ij.1, ij.2⟩ idx.1.2.2.1 *
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨idx.1.2.1.1, ij.1, ij.2⟩).card : ℝ)) ≤
          128 * egloRScale n m * qSl j idx.1.2.1.1 := by
        have h := eglo_openWt2_le_of_not_egloQ p hn3 hM hRB2Pos (egloCQ_pos p q (by omega)).le hScaleRatio
          jF (pathPrefix ω jF) hNotQ hBdy idx.1.1.1 idx.1.2.1.1 idx.1.2.1.2 hLive.2.1 hEx2 idx.1.2.2.1
        dsimp only at h; rwa [hPtJ] at h
      have hOpenWt1 : (∑ ij : Fin m × Fin m,
          egloT1 hn p.R0 M_dir RB2 hm ⟨idx.1.1.1, ij.1, ij.2⟩ idx.1.2.1.1 idx.1.2.2.1 *
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨idx.1.1.1, ij.1, ij.2⟩).card : ℝ)) ≤
          128 * egloRScale n m * qSl j idx.1.1.1 := by
        have h := eglo_openWt1_le_of_not_egloQ p hn3 hM hRB2Pos (egloCQ_pos p q (by omega)).le hScaleRatio
          jF (pathPrefix ω jF) hNotQ hBdy idx.1.1.1 idx.1.2.1.1 idx.1.1.2 hLive.1 hEx1 idx.1.2.2.1
        dsimp only at h; rwa [hPtJ] at h
      have hOscW := eglo_osc_bounds_of_not_ruleGloOscWeight p hn M_dir RB2 D₀ jF (pathPrefix ω jF) hNotOsc
        idx.1.1.1 idx.1.2.1.1 idx.1.1.2 idx.1.2.1.2 idx.1.2.2.1 (liveMicroCellIdx_cell_mem idx.1.2.2)
      have hOsc2 := (hOscW.1 hLive.2.1 hEx2).1; dsimp only at hOsc2; rw [hPtJ] at hOsc2
      have hOsc2Hat := ((hOscW.1 hLive.2.1 hEx2).2 idx.2.1 idx.2.2).1; dsimp only at hOsc2Hat; rw [hPtJ] at hOsc2Hat
      have hOscSin2 := ((hOscW.1 hLive.2.1 hEx2).2 idx.2.1 idx.2.2).2; dsimp only at hOscSin2; rw [hPtJ] at hOscSin2
      have hOsc1 := (hOscW.2 hLive.1 hEx1).1; dsimp only at hOsc1; rw [hPtJ] at hOsc1
      have hOsc1Hat := ((hOscW.2 hLive.1 hEx1).2 idx.2.1 idx.2.2).1; dsimp only at hOsc1Hat; rw [hPtJ] at hOsc1Hat
      have hOscSin1 := ((hOscW.2 hLive.1 hEx1).2 idx.2.1 idx.2.2).2; dsimp only at hOscSin1; rw [hPtJ] at hOscSin1
      have hTol1 : 0 < 1 - certGloCoreRelTol := by linarith only [certGloCoreRelTol_le_quarter]
      have hDriftStep := egloRHat_stepDrift_le (M_dir := M_dir) (RB2 := RB2) (D₀ := D₀) hn3 hRB2GeR0 hm hD₀ hj hC00 huMax0 hEta0
        idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 idx.2.1 idx.2.2 ω hProb hNotAb hNonempty
        (fun v hvO hvIn => ⟨by
          rcases hvIn with h1 | h2 | h3
          · exact mem_livePts_of_live_le_exitTick hn p.C0 p.uMax p.eta1 hLive.1 hEx1 h1
          · exact mem_livePts_of_live_le_exitTick hn p.C0 p.uMax p.eta1 hLive.2.1 hEx2 h2
          · exact mem_livePts_of_live_le_exitTick hn p.C0 p.uMax p.eta1 hLive.2.2 hEx3 h3,
          (hSlAll v hvO).1, (hSlAll v hvO).2.1⟩)
        hSlackAll
        (Q_min := ((1 - certGloCoreRelTol) * c_cell) * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))
        (p_col_max := ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) * ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
          ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / ((1 - certGloCoreRelTol) * c_cell)) *
            ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))))
        (M_4cyc := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0))
        (M_cone := (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))
        (R1_max := certBand1RateConst / (n : ℝ))
        (H_sl_max := egloRSHslMax p.C0 p.eta1 n)
        (P_thin_max := egloRSPthinMax p.C0 p.eta1 n)
        (c_cap := egloRScCap) (L := certMaxStageRate)
        (Δ_max := egloRSDeltaMax p.C0 p.eta1 n)
        (δ_Y := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j)
        (ε_X := C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j)
        (osc_T3 := (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))
        (osc_W := 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)))
        (by positivity) (by positivity) (by positivity) (by positivity)
        (div_nonneg certBand1RateConst_pos.le hnPos.le)
        (by unfold egloRSHslMax certAlphaDiscDerivMax; positivity)
        (by unfold egloRSPthinMax certAlphaDiscDerivMax; positivity)
        egloRScCap_pos certMaxStageRate_pos_rs hDel3
        (by have := egloEClock_pos p n j; positivity) (by have := egloEClock_pos p n j; positivity)
        (by positivity) (by positivity)
        hQGe hColHit hM4 hCone
        (fun l => band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le l.dirIdx _)
        (fun c _ d => band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le d _)
        (fun u hu => ⟨(hSlAll u hu).2.2.1, (hSlAll u hu).2.2.2⟩)
        (fun c _ d => le_trans (band1CumLoadStep_mono_step M_dir n d.1 (c.band1Band d) (Nat.succ_le_of_lt hj))
          (band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize d (c.band1Band d)))
        (fun c _ d => band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n j) d.1 (c.band1Band d))
        (fun c hc => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl
          · exact hStep1.1
          · exact hStep2.1
          · exact hStep3.1)
        (fun u hu _ => hStk.hB3Pt j hj ω hjI u hu)
        hOpenB3 hOpenWt3 hOpenC2 hOpenC1 hOpenWt2 hOpenWt1
        (egloBTrip_le_64_egloRScale M_dir hn3 hRB2Pos hm idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1)
        (fun v hv => hStk.hStk3 j hj ω hjI idx.1.1.1 idx.1.2.1.1 idx.1.1.2 idx.1.2.1.2 hLive.1 hLive.2.1 hEx1 hEx2 v (Finset.mem_inter.mp hv).1)
        (fun w hw => hStk.hStk2Res j hj ω hjI idx.1.1.1 idx.1.2.2.1 idx.1.1.2 (liveMicroCellIdx_cell_mem idx.1.2.2) hLive.1 hLive.2.2 hEx1 hEx3 w (Finset.mem_inter.mp hw).1)
        (fun u hu σ₂ σ₃ r => eglo_hStk1Res_of_hStk2Res hn hm st idx.1.2.1.1 idx.1.2.2.1 u σ₂ σ₃ r
          (hStk.hStk2Res j hj ω hjI idx.1.2.1.1 idx.1.2.2.1 idx.1.2.1.2 (liveMicroCellIdx_cell_mem idx.1.2.2) hLive.2.1 hLive.2.2 hEx2 hEx3 u (Finset.mem_inter.mp hu).1 σ₂ σ₃ r))
        (fun v hv => by
          have hO := hOsc3N idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 v hv
          linarith only [hO, show (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) =
            (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) * (n : ℝ) ^ 2 * Real.log (n : ℝ) by ring])
        hOsc2 hOsc1 hOsc2Hat hOscSin2 hOsc1Hat hOscSin1
      have hεSqJ : ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        refine le_trans ?_ hEpsSqLe1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
          (sq_nonneg _)
      have hTripCard := eglo_openTripCard_le_of_hStk3 hn3 hRB2Pos hm st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 hεSqJ hOpenB3
        (fun v hv => hStk.hStk3 j hj ω hjI idx.1.1.1 idx.1.2.1.1 idx.1.1.2 idx.1.2.1.2 hLive.1 hLive.2.1 hEx1 hEx2 v (Finset.mem_inter.mp hv).1)
      have hqPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
      have hqDenPos : 0 < qDen idx (j + 1) := mul_pos (mul_pos (hqPos _ _) (hqPos _ _)) (hqPos _ _)
      have hTripNorm : (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1,
          (band3CollinearPairs RB2 v
            (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1.1)
            (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1) : ℝ)) / qDen idx (j + 1) ≤
          512 * egloRScale n m := by
        have hR123 : qDen idx j / qDen idx (j + 1) ≤ 8 := by
          have hEq : qDen idx j / qDen idx (j + 1) =
              (qSl j idx.1.1.1 / qSl (j + 1) idx.1.1.1) *
              (qSl j idx.1.2.1.1 / qSl (j + 1) idx.1.2.1.1) *
              (qSl j idx.1.2.2.1.cell / qSl (j + 1) idx.1.2.2.1.cell) := by
            dsimp only [qDen]; field_simp [(hqPos _ _).ne']
          rw [hEq]
          calc _ ≤ (2 * 2) * 2 := mul_le_mul (mul_le_mul hStep1.2 hStep2.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (by norm_num))
                hStep3.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (by norm_num)
            _ = 8 := by norm_num
        calc _ ≤ (64 * egloRScale n m * qDen idx j) / qDen idx (j + 1) :=
              div_le_div_of_nonneg_right hTripCard hqDenPos.le
          _ = (qDen idx j / qDen idx (j + 1)) * (64 * egloRScale n m) := by field_simp [hqDenPos.ne']
          _ ≤ 8 * (64 * egloRScale n m) := mul_le_mul_of_nonneg_right hR123 (by have := egloRScale_pos (by omega : 2 ≤ n) m; positivity)
          _ = 512 * egloRScale n m := by ring
      have hLhsEq :
          (∑ σ : Fin 3 × PaperBand1DirIdx p.R0 → Bool,
            |((1 / qDen idx (j + 1)) *
                μ.condExp ℱ j (fun ω' =>
                  X idx σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
                  X idx σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩)) ω +
              (1 / qDen idx (j + 1) - 1 / qDen idx j) * X idx σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩)) -
              (metzlerOp (rRate idx j) (fun τ => if ht : j ≤ N then X idx τ ⟨j, Nat.lt_succ_of_le ht⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le ht⟩) / qDen idx j else 0) σ -
               (if ht : j ≤ N then X idx σ ⟨j, Nat.lt_succ_of_le ht⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le ht⟩) / qDen idx j else 0))|) =
          (∑ σ : Fin 3 × PaperBand1DirIdx p.R0 → Bool,
            |((1 / qDen idx (j + 1)) *
                μ.condExp ℱ j (fun ω' =>
                  (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
                   egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                     (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2) -
                  (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
                   egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                     (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2)) ω +
              (1 / qDen idx (j + 1) - 1 / qDen idx j) *
                (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
                 egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                   (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2)) -
              (metzlerOp (rRate idx j) (fun τ => (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 τ -
                egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                  (fun d => τ (0, d)) (fun d => τ (1, d)) (fun d => τ (2, d)) idx.2.1 idx.2.2) / qDen idx j) σ -
               (egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
                egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) idx.2.1 idx.2.2) / qDen idx j)|) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hjN : j ≤ N := hj.le
        simp only [hjN, ↓reduceDIte]
        have hP0 : pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j) = st := by unfold pathPrefix; congr 1
        dsimp only [X]; rw [hP0]; congr 2
      dsimp only at hDriftStep ⊢
      rw [hLhsEq]
      refine le_trans hDriftStep (le_trans ?_ (hDriftR j hj.le))
      have hMono1 := mul_le_mul_of_nonneg_right hTripNorm
        (show 0 ≤ card3 * (3 * (egloRSHslMax p.C0 p.eta1 n * egloRSPthinMax p.C0 p.eta1 n) +
            2 * (((3 * Fintype.card (PaperBand1DirIdx p.R0) + 3 : ℕ) : ℝ) ^ 3) *
              (((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) * ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
               ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / ((1 - certGloCoreRelTol) * c_cell)) *
                 ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) +
               (2 + (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) + (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) /
                 (((1 - certGloCoreRelTol) * c_cell) * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) +
               4 * (certBand1RateConst / (n : ℝ) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) ^ 2)) +
          (3 / 2 : ℝ) * certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) +
          (3 * egloRSDeltaMax p.C0 p.eta1 n) ^ 2 +
          18 * egloRSDeltaMax p.C0 p.eta1 n * (D_r * (certBand1RateConst / (n : ℝ))) by
          unfold egloRSHslMax egloRSPthinMax egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip
          have := certBand1RateConst_pos.le; positivity)
      have hMono2 :
          3 * (C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j) *
            (2 * ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
              (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) *
              (129 + ((D₀ : ℝ) ^ 2) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) +
             2 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) + 4 * (3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)))) * egloRScale n m ≤
          3 * (C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j) *
            (2 * ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
              (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) *
              (129 + max 1 ((D₀ : ℝ) ^ 2) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) +
             2 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) + 4 * (3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)))) * egloRScale n m := by
        have hDLe : ((D₀ : ℝ) ^ 2) ≤ max 1 ((D₀ : ℝ) ^ 2) := le_max_right _ _
        have hIn : 2 * ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
              (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) *
              (129 + ((D₀ : ℝ) ^ 2) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) ≤
            2 * ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
              (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) *
              (129 + max 1 ((D₀ : ℝ) ^ 2) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) :=
          mul_le_mul_of_nonneg_left (by linarith only [hDLe]) (by have := egloEClock_pos p n j; positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hIn]) (by have := egloEClock_pos p n j; positivity))
          (egloRScale_pos (by omega : 2 ≤ n) m).le
      have hB0NN : 0 ≤ (64 * egloRScale n m) *
          (3 * ((Fintype.card (Band1StateSig p.R0) : ℝ) * egloRSerrE p.R0 n) +
           3 * (egloRSvarB p.R0 n) ^ 2 + (egloRSvarB p.R0 n) ^ 3) := by
        unfold egloRSvarB egloRSerrE egloRSstepB egloRSe1
        have := certBand1RateConst_pos.le; have := egloRScCap_pos; have := certMaxStageRate_pos_rs
        have := egloRScale_pos (by omega : 2 ≤ n) m; positivity
      have hEuDiff : 0 ≤ ((Fintype.card (Band1StateSig p.R0) : ℝ) * egloRSerrE p.R0 n) * (64 * egloRScale n m) := by
        unfold egloRSerrE egloRSstepB egloRSe1
        have := egloRScCap_pos; have := certMaxStageRate_pos_rs; have := egloRScale_pos (by omega : 2 ≤ n) m; positivity
      have hVarNN : 0 ≤ 2 * egloRSvarB p.R0 n + (egloRSvarB p.R0 n) ^ 2 := by
        unfold egloRSvarB egloRSerrE egloRSstepB egloRSe1
        have := certBand1RateConst_pos.le; have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity
      have hEuMono := mul_le_mul_of_nonneg_left hEuDiff hVarNN
      dsimp only [egloRSerrE, egloRSvarB, egloRSstepB, egloRSe1, egloRScCap] at hMono1 hB0NN hEuDiff hEuMono ⊢
      linarith only [hMono1, hMono2, hB0NN, hEuDiff, hEuMono])
  -- Show `rRHat` is IDENTICALLY equal to `hMain`'s `rFail`!
  have hRuleEq : rRHat = (fun k pref => ∃ r : EgloTripCharIdx p.R0 M_dir D₀ m, isLive r ∧ k.1 ≤ T_exit r ∧
      qDen r k.1 * (egloCR n * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloRScale n m) <
        ∑ σ : Fin 3 × PaperBand1DirIdx p.R0 → Bool, |X r σ k pref|) := by
    funext k pref; apply propext
    refine exists_congr fun idx => and_congr_right fun _ => and_congr_right fun _ => ?_
    have hSumEq : (∑ σ : Fin 3 × PaperBand1DirIdx p.R0 → Bool, |X idx σ k pref|) =
        ∑ σ₁ : Band1StateSig p.R0, ∑ σ₂ : Band1StateSig p.R0, ∑ σ₃ : Band1StateSig p.R0,
          |egloRHat hn p.R0 M_dir RB2 D₀ hm (pref (Fin.last k.1)) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ₁ σ₂ σ₃ idx.2.1 idx.2.2 -
           egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k.1 (pref (Fin.last k.1)) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ₁ σ₂ σ₃ idx.2.1 idx.2.2| := by
      rw [← (prod3SigEquiv p.R0).sum_comp, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => Finset.sum_congr rfl fun σ₃ _ => ?_
      dsimp only [X]; rw [egloROpenWt_eq_egloRHat]; rfl
    rw [hSumEq]
  rw [hRuleEq]
  refine le_trans hMain ?_
  have hCard := card_egloTripCharIdx_le p.R0 M_dir D₀ m
  have hmSq : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hMLeN) 2
  have hCardN : (Fintype.card (EgloTripCharIdx p.R0 M_dir D₀ m) : ℝ) ≤
      (2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)) * ((n : ℝ) ^ 2) :=
    le_trans hCard (mul_le_mul_of_nonneg_left hmSq (by positivity))
  have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have h2 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith only [h1, h2, hnPos]
  unfold egloRSRHatTailBound
  refine add_le_add ?_ ?_
  · change 2 * (Fintype.card (EgloTripCharIdx p.R0 M_dir D₀ m) : ℝ) *
        (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ) * Real.exp (-R_F) ≤
      (2 * (2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)) *
        (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) * ((n : ℝ) ^ 2) * Real.exp (-R_F)
    have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCardN (by norm_num : (0 : ℝ) ≤ 2))
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool))) (Real.exp_pos (-R_F)).le)
    linarith only [hM, show 2 * (Fintype.card (EgloTripCharIdx p.R0 M_dir D₀ m) : ℝ) *
        (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ) * Real.exp (-R_F) =
        (2 * (Fintype.card (EgloTripCharIdx p.R0 M_dir D₀ m) : ℝ)) *
          ((Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ) * Real.exp (-R_F)) by ring,
      show 2 * (2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) * ((n : ℝ) ^ 2)) *
          ((Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ) * Real.exp (-R_F)) =
        (2 * (2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)) *
          (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) * ((n : ℝ) ^ 2) * Real.exp (-R_F) by ring]
  · have hNp : (N : ℝ) * p_bad_R ≤ 12 * (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
      dsimp only [p_bad_R]
      have h1 := mul_le_mul_of_nonneg_right hNLe2n (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (Real.exp_pos (-((Real.log (n : ℝ)) ^ 2))).le)
      linarith only [h1, show 2 * (n : ℝ) * (6 * Real.exp (-((Real.log (n : ℝ)) ^ 2))) =
        12 * (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) by ring]
    have hM := mul_le_mul (mul_le_mul_of_nonneg_right hCardN (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool))))
      hNp (by dsimp only [p_bad_R]; positivity) (by positivity)
    linarith only [hM, show (2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) * (n : ℝ) ^ 2 *
        (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) * (12 * (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) =
        (12 * (2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)) *
          (Fintype.card (Fin 3 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) * ((n : ℝ) ^ 3) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) by ring]

end NoThreeInLine.Closure
