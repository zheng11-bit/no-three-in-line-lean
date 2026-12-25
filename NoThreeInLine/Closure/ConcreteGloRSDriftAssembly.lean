import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloRSTailHelpers

/-!
# Concrete `I_glo` Linear-Reference Increments & Assembled 1-Step Normalized Drifts (`ConcreteGloRSDriftAssembly`)

Completes the exact deterministic/one-step probabilistic inputs required by
`concretePaperSpecFull_prodMetzler_truncated_firstFailure_tail_var` for all four `I_glo`
Band-3 triple processes (`R_k, R̂_k, S_k, Ŝ_k`) with **ZERO `sorry`, ZERO `native_decide`,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Step-Ratio & Worst-Case Polynomial Bounds (`hRawAbs`)**:
   - `concreteQSlHatGen_step_ratio_le`, `_prod2_`, `_prod3_`: exact `exp(±Δ)` ratio bounds;
   - `abs_egloROpenWt_le`, `abs_egloSOpenWt_le`, `abs_egloTR_le`, `abs_egloTRHat_le`,
     `abs_egloTSClean_le`, `abs_egloTSHat_le`.
2. **Linear-Reference Affected-Set (`B_norm`) & Conditional-`L¹` (`A_step`) Bounds**:
   - Unified single-factor helpers `egloNormFactor_abs_le`, `egloNormFactor_step_diff_le`,
     `egloNormFactor_condExp_abs_diff_le`;
   - Complete `B_norm` and `A_step` bounds for `egloTR`, `egloTRHat`, `egloTSClean`, `egloTSHat`.
3. **Assembled 1-Step Normalized Drift Bounds (`hStepDrift`)**:
   - `weightedSum_egloWeightedDelta_norm_oneStep_drift`;
   - `egloR_stepDrift_le`, `egloRHat_stepDrift_le`, `egloS_stepDrift_le`, `egloSHat_stepDrift_le`.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. `qSl` Step-Ratio Bounds, Conservation Identities & Worst-Case Bounds (`hRawAbs`) -/

private lemma exp_step_ratio_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (0 ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x) ∧
    (1 ≤ Real.exp x ∧ Real.exp x - 1 ≤ 2 * x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp (-x) ≤ 1 := by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hx0)
  have h3 : 1 ≤ Real.exp x := Real.one_le_exp hx0
  have hB := Real.exp_bound (x := x) (n := 2) (by rwa [abs_of_nonneg hx0]) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat, abs_of_nonneg hx0] at hB
  have hHi := (abs_le.mp hB).2
  exact ⟨⟨by linarith, by linarith⟩, ⟨h3, by nlinarith⟩⟩

/-- Exact one-step `qSl` ratio bounds given `Δexact ≤ 1`. -/
lemma concreteQSlHatGen_step_ratio_le {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (j : ℕ) (c : PaperRefinedCell R0)
    (hΔLe1 :
      let hn : 0 < n := by omega
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ) ≤ 1) :
    let hn : 0 < n := by omega
    let qSl : ℕ → ℝ := fun t => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let Δexact : ℝ := (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ)
    0 ≤ Δexact ∧
    qSl (j + 1) ≤ qSl j ∧
    0 ≤ 1 - qSl (j + 1) / qSl j ∧ 1 - qSl (j + 1) / qSl j ≤ Δexact ∧
    1 ≤ qSl j / qSl (j + 1) ∧ qSl j / qSl (j + 1) - 1 ≤ 2 * Δexact := by
  intro hn qSl Δexact
  have hQuad := concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) j c
  have hLeftNN : 0 ≤ concreteHLowMax C0 uMax eta1 n j +
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ)) := by
    unfold concreteHLowMax
    have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hBarNN := concreteAlphaDiscDerivBarGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c
    positivity
  have hΔ0 : 0 ≤ Δexact := by linarith [hQuad.1, hLeftNN]
  have hExp := exp_step_ratio_bounds hΔ0 hΔLe1
  have hQPos : ∀ t, 0 < qSl t := fun _ => Real.exp_pos _
  have hR1 : qSl (j + 1) / qSl j = Real.exp (-Δexact) := by
    dsimp only [qSl, Δexact]; unfold concreteQSlHatGen; rw [← Real.exp_sub]; congr 1; ring
  have hR2 : qSl j / qSl (j + 1) = Real.exp Δexact := by
    dsimp only [qSl, Δexact]; unfold concreteQSlHatGen; rw [← Real.exp_sub]; congr 1; ring
  have hLe : qSl (j + 1) ≤ qSl j := by
    have : qSl (j + 1) / qSl j ≤ 1 := by rw [hR1]; linarith [hExp.1.1]
    exact (div_le_one (hQPos j)).mp this
  rw [hR1, hR2]
  exact ⟨hΔ0, hLe, hExp.1.1, hExp.1.2, hExp.2.1, hExp.2.2⟩

/-- Exact one-step `qDen₂` ratio bounds given `Δ₂ + Δ₃ ≤ 1`. -/
lemma concreteQSlHatGen_prod2_ratio_le {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (j : ℕ) (c₂ c₃ : PaperRefinedCell R0)
    (hΔLe1 :
      let hn : 0 < n := by omega
      let d := fun c => (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
          concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ)
      d c₂ + d c₃ ≤ 1) :
    let hn : 0 < n := by omega
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₂ * qSl t c₃
    let d : PaperRefinedCell R0 → ℝ := fun c =>
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ)
    0 ≤ d c₂ + d c₃ ∧
    0 ≤ 1 - qDen (j + 1) / qDen j ∧ 1 - qDen (j + 1) / qDen j ≤ d c₂ + d c₃ ∧
    1 ≤ qDen j / qDen (j + 1) ∧ qDen j / qDen (j + 1) - 1 ≤ 2 * (d c₂ + d c₃) := by
  intro hn qSl qDen d
  have hNN : ∀ c, 0 ≤ d c := fun c => by
    have hQuad := concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) j c
    have hLeftNN : 0 ≤ concreteHLowMax C0 uMax eta1 n j +
        concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ)) := by
      unfold concreteHLowMax
      have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hBarNN := concreteAlphaDiscDerivBarGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c
      positivity
    linarith [hQuad.1, hLeftNN]
  have hS0 : 0 ≤ d c₂ + d c₃ := add_nonneg (hNN c₂) (hNN c₃)
  have hExp := exp_step_ratio_bounds hS0 hΔLe1
  have hR1 : qDen (j + 1) / qDen j = Real.exp (-(d c₂ + d c₃)) := by
    dsimp only [qDen, qSl, d]; unfold concreteQSlHatGen
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  have hR2 : qDen j / qDen (j + 1) = Real.exp (d c₂ + d c₃) := by
    dsimp only [qDen, qSl, d]; unfold concreteQSlHatGen
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  rw [hR1, hR2]
  exact ⟨hS0, hExp.1.1, hExp.1.2, hExp.2.1, hExp.2.2⟩

/-- Exact one-step `qDen₃` ratio bounds given `Δ₁ + Δ₂ + Δ₃ ≤ 1`. -/
lemma concreteQSlHatGen_prod3_ratio_le {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (j : ℕ) (c₁ c₂ c₃ : PaperRefinedCell R0)
    (hΔLe1 :
      let hn : 0 < n := by omega
      let d := fun c => (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
          concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ)
      d c₁ + d c₂ + d c₃ ≤ 1) :
    let hn : 0 < n := by omega
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₁ * qSl t c₂ * qSl t c₃
    let d : PaperRefinedCell R0 → ℝ := fun c =>
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ)
    0 ≤ d c₁ + d c₂ + d c₃ ∧
    0 ≤ 1 - qDen (j + 1) / qDen j ∧ 1 - qDen (j + 1) / qDen j ≤ d c₁ + d c₂ + d c₃ ∧
    1 ≤ qDen j / qDen (j + 1) ∧ qDen j / qDen (j + 1) - 1 ≤ 2 * (d c₁ + d c₂ + d c₃) := by
  intro hn qSl qDen d
  have hNN : ∀ c, 0 ≤ d c := fun c => by
    have hQuad := concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) j c
    have hLeftNN : 0 ≤ concreteHLowMax C0 uMax eta1 n j +
        concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ)) := by
      unfold concreteHLowMax
      have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hBarNN := concreteAlphaDiscDerivBarGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c
      positivity
    linarith [hQuad.1, hLeftNN]
  have hS0 : 0 ≤ d c₁ + d c₂ + d c₃ := add_nonneg (add_nonneg (hNN c₁) (hNN c₂)) (hNN c₃)
  have hExp := exp_step_ratio_bounds hS0 hΔLe1
  have hR1 : qDen (j + 1) / qDen j = Real.exp (-(d c₁ + d c₂ + d c₃)) := by
    dsimp only [qDen, qSl, d]; unfold concreteQSlHatGen
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  have hR2 : qDen j / qDen (j + 1) = Real.exp (d c₁ + d c₂ + d c₃) := by
    dsimp only [qDen, qSl, d]; unfold concreteQSlHatGen
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  rw [hR1, hR2]
  exact ⟨hS0, hExp.1.1, hExp.1.2, hExp.2.1, hExp.2.2⟩

/-- Exact micro-cell partition conservation for `egloT1`. -/
lemma sum_egloT1_mul_card_eq_egloBTrip {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    (∑ ij : Fin m × Fin m,
      egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) =
    egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
  have hEach : ∀ ij : Fin m × Fin m,
      egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) =
      ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
        (band3CollinearPairs RB2 v
          (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩)
          (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) := by
    intro ij
    unfold egloT1
    by_cases h0 : ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) = 0
    · simp only [h0, ↓reduceIte, zero_mul]
      have hEmp : microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩ = ∅ :=
        Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp h0)
      symm
      refine Finset.sum_eq_zero fun v _ => ?_
      unfold band3CollinearPairs; rw [hEmp, Finset.empty_product]; simp
    · simp only [h0, ↓reduceIte, div_mul_cancel₀ _ h0]
  rw [Finset.sum_congr rfl fun ij _ => hEach ij, Finset.sum_comm]
  unfold egloBTrip
  refine Finset.sum_congr rfl fun v _ => ?_
  have hDisj : ((Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).PairwiseDisjoint
      (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) := fun a _ b _ hNe => by
    apply microSubCellPts_disjoint hn R0 M_dir hm
    intro hEq
    exact hNe (Prod.ext (congrArg MicroSubCell.ix hEq) (congrArg MicroSubCell.iy hEq))
  have hBi := biUnion_microSubCellPts_eq_cell hn R0 M_dir hm c₁
  have hSing : (({0} : Finset (Fin 1)).biUnion (fun _ => paperRefinedCellPts hn R0 M_dir c₂)) =
      paperRefinedCellPts hn R0 M_dir c₂ := by simp
  have hSplit := band3CollinearPairs_biUnion RB2 v
    (Finset.univ : Finset (Fin m × Fin m)) (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) hDisj
    ({0} : Finset (Fin 1)) (fun _ => paperRefinedCellPts hn R0 M_dir c₂) (by simp)
  rw [hBi, hSing] at hSplit
  simp only [Finset.sum_singleton] at hSplit
  exact hSplit.symm

lemma egloT2_nonneg {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (c₁ : PaperRefinedCell R0) (B₂ B₃ : MicroSubCell R0 m) :
    0 ≤ egloT2 hn R0 M_dir RB2 hm c₁ B₂ B₃ := by
  unfold egloT2; dsimp only; split_ifs
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma egloT1_nonneg {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (B₁ : MicroSubCell R0 m) (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    0 ≤ egloT1 hn R0 M_dir RB2 hm B₁ c₂ B₃ := by
  unfold egloT1; dsimp only; split_ifs
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma abs_egloT1Hat_le_egloT1 {n R0 M_dir RB2 D₀ m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : NonTrivCharIdx D₀) (isIm : Bool) (B₁ : MicroSubCell R0 m) (c₂ : PaperRefinedCell R0)
    (B₃ : MicroSubCell R0 m) :
    |egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm B₁ c₂ B₃| ≤ egloT1 hn R0 M_dir RB2 hm B₁ c₂ B₃ := by
  unfold egloT1Hat egloT1; dsimp only; split_ifs with h0
  · rw [abs_zero]
  · have hPos : 0 < ((microSubCellPts hn R0 M_dir hm B₁).card : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
    rw [abs_div, abs_of_pos hPos]
    exact div_le_div_of_nonneg_right
      (le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum fun v _ => abs_band3CollinearPairsCos_le D₀ a RB2 v _ _ true))
      hPos.le

lemma egloT1_le_box_bound {n R0 M_dir RB2 m : ℕ} (hn2 : 2 ≤ n) (hRB2 : 1 ≤ RB2) (hm : 0 < m)
    (B₁ : MicroSubCell R0 m) (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    egloT1 (by omega : 0 < n) R0 M_dir RB2 hm B₁ c₂ B₃ ≤
      8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 := by
  have hEq : egloT1 (by omega : 0 < n) R0 M_dir RB2 hm B₁ c₂ B₃ =
      ∑ c ∈ ({c₂} : Finset (PaperRefinedCell R0)), egloT1 (by omega : 0 < n) R0 M_dir RB2 hm B₁ c B₃ := by
    rw [Finset.sum_singleton]
  rw [hEq]
  exact sum_egloT1_le_box_bound hn2 R0 M_dir RB2 hRB2 hm {c₂} B₁ B₃

private lemma finset_card_le_n_sq {n : ℕ} (S : Finset (Fin n × Fin n)) :
    (S.card : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h : S.card ≤ n * n := by
    calc S.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n * n := by simp [Fintype.card_prod, Fintype.card_fin]
  have hR : (S.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h
  simpa [Nat.cast_mul, sq] using hR

private lemma band3CollinearPairs_le_n_pow4 {n RB2 : ℕ} (v : Fin n × Fin n)
    (S₁ S₂ : Finset (Fin n × Fin n)) :
    (band3CollinearPairs RB2 v S₁ S₂ : ℝ) ≤ (n : ℝ) ^ 4 := by
  have hNat : band3CollinearPairs RB2 v S₁ S₂ ≤ S₁.card * S₂.card := by
    unfold band3CollinearPairs
    exact (Finset.card_filter_le (S₁ ×ˢ S₂) _).trans (le_of_eq (Finset.card_product S₁ S₂))
  have h1 : (band3CollinearPairs RB2 v S₁ S₂ : ℝ) ≤ (S₁.card : ℝ) * (S₂.card : ℝ) := by
    exact_mod_cast hNat
  have h2 := finset_card_le_n_sq S₁
  have h3 := finset_card_le_n_sq S₂
  have hSq : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
  calc _ ≤ (S₁.card : ℝ) * (S₂.card : ℝ) := h1
    _ ≤ ((n : ℝ) ^ 2) * ((n : ℝ) ^ 2) := mul_le_mul h2 h3 (Nat.cast_nonneg _) hSq
    _ = (n : ℝ) ^ 4 := by ring

lemma egloBTrip_le_n_pow6 {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ ≤ (n : ℝ) ^ 6 := by
  unfold egloBTrip
  calc ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, _
      ≤ ∑ _v ∈ microSubCellPts hn R0 M_dir hm B₃, ((n : ℝ) ^ 4) :=
        Finset.sum_le_sum fun v _ => band3CollinearPairs_le_n_pow4 v _ _
    _ = ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * (n : ℝ) ^ 4 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) ^ 2) * (n : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right (finset_card_le_n_sq _) (pow_nonneg (Nat.cast_nonneg _) 4)
    _ = (n : ℝ) ^ 6 := by ring

lemma abs_egloROpenWt_le {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ : Fin 3 × PaperBand1DirIdx R0 → Bool) :
    |egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ| ≤ (n : ℝ) ^ 6 := by
  unfold egloROpenWt
  calc |∑ v ∈ _, _| ≤ ∑ v ∈ _, |wt v * _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (2, d)), ((n : ℝ) ^ 4) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        calc |wt v| * _ ≤ 1 * (n : ℝ) ^ 4 :=
              mul_le_mul (hwt v) (band3CollinearPairs_le_n_pow4 (RB2 := RB2) v _ _) (Nat.cast_nonneg _) zero_le_one
          _ = (n : ℝ) ^ 4 := one_mul _
    _ = ((stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (2, d))).card : ℝ) * (n : ℝ) ^ 4 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) ^ 2) * (n : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right (finset_card_le_n_sq _) (pow_nonneg (Nat.cast_nonneg _) 4)
    _ = (n : ℝ) ^ 6 := by ring

lemma abs_egloSOpenWt_le {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ : Fin 2 × PaperBand1DirIdx R0 → Bool) :
    |egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ| ≤ (n : ℝ) ^ 6 := by
  unfold egloSOpenWt
  calc |∑ v ∈ _, _| ≤ ∑ v ∈ _, |wt v * _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (1, d)), ((n : ℝ) ^ 4) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        calc |wt v| * _ ≤ 1 * (n : ℝ) ^ 4 :=
              mul_le_mul (hwt v) (band3CollinearPairs_le_n_pow4 (RB2 := RB2) v _ _) (Nat.cast_nonneg _) zero_le_one
          _ = (n : ℝ) ^ 4 := one_mul _
    _ = ((stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) (fun d => σ (1, d))).card : ℝ) * (n : ℝ) ^ 4 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) ^ 2) * (n : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right (finset_card_le_n_sq _) (pow_nonneg (Nat.cast_nonneg _) 4)
    _ = (n : ℝ) ^ 6 := by ring

private lemma concreteQSlHatGen_le_one_da {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (k : ℕ) (c : PaperRefinedCell R0) :
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c ≤ 1 := by
  have hn : 0 < n := by omega
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hA0 : ∀ t : ℕ, 0 ≤ concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c := by
    intro t; induction t with
    | zero => unfold concreteAlphaTotGen; simp
    | succ j ih =>
      have hQ := concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) j c
      have hLeftNN : 0 ≤ concreteHLowMax C0 uMax eta1 n j +
          concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold concreteHLowMax
        have hBarNN := concreteAlphaDiscDerivBarGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c
        positivity
      have hMulNN : 0 ≤ (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
        concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ) := by linarith [hQ.1, hLeftNN]
      have hSubNN : 0 ≤ concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
        concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c :=
        nonneg_of_mul_nonneg_left hMulNN hLogPos
      linarith
  unfold concreteQSlHatGen
  apply Real.exp_le_one_iff.mpr
  nlinarith [hA0 k, hLogPos]

private lemma abs_egloDeltaQ_le_card {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (B : MicroSubCell R0 m) (σ : Band1StateSig R0) :
    |egloDeltaQ (by omega : 0 < n) R0 M_dir RB2 hm C0 uMax eta1 k st B σ| ≤
      ((microSubCellPts (by omega : 0 < n) R0 M_dir hm B).card : ℝ) := by
  unfold egloDeltaQ egloQOpen
  have hOpenLe : ((stateLabeledOpenSet st (microSubCellPts (by omega : 0 < n) R0 M_dir hm B) σ).card : ℝ) ≤
      ((microSubCellPts (by omega : 0 < n) R0 M_dir hm B).card : ℝ) := by
    exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.inter_subset_right)
  have hb := band1SigProbStep_bounds (M_dir := M_dir) (n := n) (k := k) B.cell σ
  have hq0 : 0 ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B.cell :=
    (Real.exp_pos _).le
  have hq1 := concreteQSlHatGen_le_one_da hn3 R0 M_dir RB2 hC0 huMax heta1 k B.cell
  have hProd : 0 ≤ band1SigProbStep M_dir n k B.cell σ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B.cell ∧
      band1SigProbStep M_dir n k B.cell σ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B.cell ≤ 1 :=
    ⟨mul_nonneg hb.1 hq0, (mul_le_mul hb.2 hq1 hq0 zero_le_one).trans (le_of_eq (one_mul 1))⟩
  have hC0' : (0 : ℝ) ≤ ((microSubCellPts (by omega : 0 < n) R0 M_dir hm B).card : ℝ) := Nat.cast_nonneg _
  have hO0 : (0 : ℝ) ≤ ((stateLabeledOpenSet st (microSubCellPts (by omega : 0 < n) R0 M_dir hm B) σ).card : ℝ) :=
    Nat.cast_nonneg _
  rw [abs_le]; constructor <;> nlinarith

private lemma abs_egloQHat_le_card {n : ℕ} (hn : 0 < n) (R0 M_dir D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (B : MicroSubCell R0 m) (σ : Band1StateSig R0) (a : NonTrivCharIdx D₀) (isIm : Bool) :
    |egloQHat hn R0 M_dir hm D₀ st B σ a isIm| ≤
      ((microSubCellPts hn R0 M_dir hm B).card : ℝ) := by
  unfold egloQHat
  calc |∑ v ∈ _, _| ≤ ∑ v ∈ _, |egloCharWeight D₀ a isIm v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B) σ, (1 : ℝ) :=
        Finset.sum_le_sum fun v _ => egloCharWeight_abs_le_one D₀ a isIm v
    _ = ((stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B) σ).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((microSubCellPts hn R0 M_dir hm B).card : ℝ) := by
        exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.inter_subset_right)

lemma abs_egloTR_le {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ₁ σ₂ σ₃ : Band1StateSig R0) :
    |egloTR (by omega : 0 < n) R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃| ≤
      4 * (n : ℝ) ^ 6 := by
  have hn : 0 < n := by omega
  unfold egloTR; dsimp only
  have hqB : ∀ (c : PaperRefinedCell R0) (σ : Band1StateSig R0),
      0 ≤ band1SigProbStep M_dir n k c σ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c ∧
      band1SigProbStep M_dir n k c σ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c ≤ 1 := fun c σ =>
    ⟨mul_nonneg (band1SigProbStep_bounds c σ).1 (Real.exp_pos _).le,
     (mul_le_mul (band1SigProbStep_bounds c σ).2 (concreteQSlHatGen_le_one_da hn3 R0 M_dir RB2 hC0 huMax heta1 k c)
       (Real.exp_pos _).le zero_le_one).trans (le_of_eq (one_mul 1))⟩
  set q1 := band1SigProbStep M_dir n k c₁ σ₁ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁
  set q2 := band1SigProbStep M_dir n k c₂ σ₂ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂
  set q3 := band1SigProbStep M_dir n k B₃.cell σ₃ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell
  have h1 := hqB c₁ σ₁; have h2 := hqB c₂ σ₂; have h3 := hqB B₃.cell σ₃
  have hB0 : 0 ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hBLe := egloBTrip_le_n_pow6 hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hT3NN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    unfold egloT3; dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg hB0 (Nat.cast_nonneg _)
  have h10 := h1.1; have h11 := h1.2; have h20 := h2.1; have h21 := h2.2; have h30 := h3.1; have h31 := h3.2
  have hTerm0 : |egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * q1 * q2 * q3| ≤ (n : ℝ) ^ 6 := by
    rw [abs_of_nonneg (by positivity)]
    have hq12 : q1 * q2 ≤ 1 := by nlinarith
    have hq123 : q1 * q2 * q3 ≤ 1 := by nlinarith
    calc _ = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (q1 * q2 * q3) := by ring
      _ ≤ (n : ℝ) ^ 6 * 1 := mul_le_mul hBLe hq123 (by positivity) (pow_nonneg (Nat.cast_nonneg _) 6)
      _ = (n : ℝ) ^ 6 := mul_one _
  have hTerm3 : |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
      egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st B₃ σ₃ * q1 * q2| ≤ (n : ℝ) ^ 6 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hT3NN, abs_of_nonneg h10, abs_of_nonneg h20]
    have hq12 : q1 * q2 ≤ 1 := by nlinarith
    calc _ = (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * |egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st B₃ σ₃|) * (q1 * q2) := by ring
      _ ≤ (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_egloDeltaQ_le_card hn3 R0 M_dir RB2 hm hC0 huMax heta1 k st B₃ σ₃) hT3NN)
            hq12 (by positivity) (mul_nonneg hT3NN (Nat.cast_nonneg _))
      _ = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by rw [mul_one, egloT3_mul_card_eq_egloBTrip]
      _ ≤ (n : ℝ) ^ 6 := hBLe
  have hTerm2 : |(∑ ij : Fin m × Fin m,
      egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂) * q1 * q3| ≤ (n : ℝ) ^ 6 := by
    rw [abs_mul, abs_mul, abs_of_nonneg h10, abs_of_nonneg h30]
    have hS : |∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂| ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      calc _ ≤ ∑ ij : Fin m × Fin m, |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := by
            refine Finset.sum_le_sum fun ij _ => ?_
            rw [abs_mul, abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)]
            exact mul_le_mul_of_nonneg_left (abs_egloDeltaQ_le_card hn3 R0 M_dir RB2 hm hC0 huMax heta1 k st _ σ₂)
              (egloT2_nonneg hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
        _ = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := sum_egloT2_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
    have hq13 : q1 * q3 ≤ 1 := by nlinarith
    calc _ = |∑ ij : Fin m × Fin m, _| * (q1 * q3) := by ring
      _ ≤ (n : ℝ) ^ 6 * 1 := mul_le_mul (hS.trans hBLe) hq13 (by positivity) (pow_nonneg (Nat.cast_nonneg _) 6)
      _ = (n : ℝ) ^ 6 := mul_one _
  have hTerm1 : |(∑ ij : Fin m × Fin m,
      egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₁, ij.1, ij.2⟩ σ₁) * q2 * q3| ≤ (n : ℝ) ^ 6 := by
    rw [abs_mul, abs_mul, abs_of_nonneg h20, abs_of_nonneg h30]
    have hS : |∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₁, ij.1, ij.2⟩ σ₁| ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      calc _ ≤ ∑ ij : Fin m × Fin m, |egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
              egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₁, ij.1, ij.2⟩ σ₁| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
              ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
            refine Finset.sum_le_sum fun ij _ => ?_
            rw [abs_mul, abs_of_nonneg (egloT1_nonneg hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃)]
            exact mul_le_mul_of_nonneg_left (abs_egloDeltaQ_le_card hn3 R0 M_dir RB2 hm hC0 huMax heta1 k st _ σ₁)
              (egloT1_nonneg hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃)
        _ = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := sum_egloT1_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
    have hq23 : q2 * q3 ≤ 1 := by nlinarith
    calc _ = |∑ ij : Fin m × Fin m, _| * (q2 * q3) := by ring
      _ ≤ (n : ℝ) ^ 6 * 1 := mul_le_mul (hS.trans hBLe) hq23 (by positivity) (pow_nonneg (Nat.cast_nonneg _) 6)
      _ = (n : ℝ) ^ 6 := mul_one _
  have hTri := abs_add_le
    ((egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * q1 * q2 * q3 +
      egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st B₃ σ₃ * q1 * q2) +
     (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
       egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂) * q1 * q3)
    ((∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
       egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₁, ij.1, ij.2⟩ σ₁) * q2 * q3)
  have hTri2 := abs_add_le
    (egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * q1 * q2 * q3 +
      egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st B₃ σ₃ * q1 * q2)
    ((∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
       egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂) * q1 * q3)
  have hTri3 := abs_add_le
    (egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * q1 * q2 * q3)
    (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st B₃ σ₃ * q1 * q2)
  linarith

lemma abs_egloTRHat_le {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ₁ σ₂ σ₃ : Band1StateSig R0) (a : NonTrivCharIdx D₀) (isIm : Bool) :
    |egloTRHat (by omega : 0 < n) R0 M_dir RB2 D₀ hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm| ≤
      3 * (n : ℝ) ^ 6 := by
  have hn : 0 < n := by omega
  unfold egloTRHat; dsimp only
  have hqB : ∀ (c : PaperRefinedCell R0) (σ : Band1StateSig R0),
      0 ≤ band1SigProbStep M_dir n k c σ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c ∧
      band1SigProbStep M_dir n k c σ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c ≤ 1 := fun c σ =>
    ⟨mul_nonneg (band1SigProbStep_bounds c σ).1 (Real.exp_pos _).le,
     (mul_le_mul (band1SigProbStep_bounds c σ).2 (concreteQSlHatGen_le_one_da hn3 R0 M_dir RB2 hC0 huMax heta1 k c)
       (Real.exp_pos _).le zero_le_one).trans (le_of_eq (one_mul 1))⟩
  set q1 := band1SigProbStep M_dir n k c₁ σ₁ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁
  set q2 := band1SigProbStep M_dir n k c₂ σ₂ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂
  set q3 := band1SigProbStep M_dir n k B₃.cell σ₃ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell
  have h1 := hqB c₁ σ₁; have h2 := hqB c₂ σ₂; have h3 := hqB B₃.cell σ₃
  have hB0 : 0 ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hBLe := egloBTrip_le_n_pow6 hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hT3NN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    unfold egloT3; dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg hB0 (Nat.cast_nonneg _)
  have h10 := h1.1; have h11 := h1.2; have h20 := h2.1; have h21 := h2.2; have h30 := h3.1; have h31 := h3.2
  have hTerm3 : |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
      egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm * q1 * q2| ≤ (n : ℝ) ^ 6 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hT3NN, abs_of_nonneg h10, abs_of_nonneg h20]
    have hq12 : q1 * q2 ≤ 1 := by nlinarith
    calc _ = (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * |egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm|) * (q1 * q2) := by ring
      _ ≤ (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_egloQHat_le_card hn R0 M_dir D₀ hm st B₃ σ₃ a isIm) hT3NN)
            hq12 (by positivity) (mul_nonneg hT3NN (Nat.cast_nonneg _))
      _ = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by rw [mul_one, egloT3_mul_card_eq_egloBTrip]
      _ ≤ (n : ℝ) ^ 6 := hBLe
  have hTerm2 : |(∑ ij : Fin m × Fin m,
      egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm) * q1 * q3| ≤ (n : ℝ) ^ 6 := by
    rw [abs_mul, abs_mul, abs_of_nonneg h10, abs_of_nonneg h30]
    have hS : |∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm| ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      calc _ ≤ ∑ ij : Fin m × Fin m, |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := by
            refine Finset.sum_le_sum fun ij _ => ?_
            rw [abs_mul]
            exact mul_le_mul (abs_egloT2Hat_le_egloT2 hn hm a isIm c₁ _ B₃)
              (abs_egloQHat_le_card hn R0 M_dir D₀ hm st _ σ₂ a isIm) (abs_nonneg _)
              (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)
        _ = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := sum_egloT2_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
    have hq13 : q1 * q3 ≤ 1 := by nlinarith
    calc _ = |∑ ij : Fin m × Fin m, _| * (q1 * q3) := by ring
      _ ≤ (n : ℝ) ^ 6 * 1 := mul_le_mul (hS.trans hBLe) hq13 (by positivity) (pow_nonneg (Nat.cast_nonneg _) 6)
      _ = (n : ℝ) ^ 6 := mul_one _
  have hTerm1 : |(∑ ij : Fin m × Fin m,
      egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        egloQHat hn R0 M_dir hm D₀ st ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm) * q2 * q3| ≤ (n : ℝ) ^ 6 := by
    rw [abs_mul, abs_mul, abs_of_nonneg h20, abs_of_nonneg h30]
    have hS : |∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        egloQHat hn R0 M_dir hm D₀ st ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm| ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      calc _ ≤ ∑ ij : Fin m × Fin m, |egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
              egloQHat hn R0 M_dir hm D₀ st ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
              ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
            refine Finset.sum_le_sum fun ij _ => ?_
            rw [abs_mul]
            exact mul_le_mul (abs_egloT1Hat_le_egloT1 hn hm a isIm _ c₂ B₃)
              (abs_egloQHat_le_card hn R0 M_dir D₀ hm st _ σ₁ a isIm) (abs_nonneg _)
              (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)
        _ = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := sum_egloT1_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
    have hq23 : q2 * q3 ≤ 1 := by nlinarith
    calc _ = |∑ ij : Fin m × Fin m, _| * (q2 * q3) := by ring
      _ ≤ (n : ℝ) ^ 6 * 1 := mul_le_mul (hS.trans hBLe) hq23 (by positivity) (pow_nonneg (Nat.cast_nonneg _) 6)
      _ = (n : ℝ) ^ 6 := mul_one _
  have hTri := abs_add_le
    (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm * q1 * q2 +
     (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
       egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm) * q1 * q3)
    ((∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
       egloQHat hn R0 M_dir hm D₀ st ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm) * q2 * q3)
  have hTri2 := abs_add_le
    (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm * q1 * q2)
    ((∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
       egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm) * q1 * q3)
  linarith

lemma abs_egloTSClean_le {n N : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    {C0 uMax eta1 ρ_max : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1) (hρMax : 0 ≤ ρ_max)
    (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (hρLe : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k.1 c₁ ≤ ρ_max)
    (σ₂ σ₃ : Band1StateSig R0) :
    |egloTSClean (N := N) (by omega : 0 < n) R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃| ≤
      (2 * (N : ℝ) + 2 * ρ_max) * (n : ℝ) ^ 6 := by
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  unfold egloTSClean; dsimp only
  set spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  set st := pref (Fin.last k.1)
  set wh := egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃
  set ρ1 := unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)
  set q2 := band1SigProbStep M_dir n k.1 c₂ σ₂ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
  set q3 := band1SigProbStep M_dir n k.1 B₃.cell σ₃ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 B₃.cell
  have hqB : ∀ (c : PaperRefinedCell R0) (σ : Band1StateSig R0),
      0 ≤ band1SigProbStep M_dir n k.1 c σ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c ∧
      band1SigProbStep M_dir n k.1 c σ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c ≤ 1 := fun c σ =>
    ⟨mul_nonneg (band1SigProbStep_bounds c σ).1 (Real.exp_pos _).le,
     (mul_le_mul (band1SigProbStep_bounds c σ).2 (concreteQSlHatGen_le_one_da hn3 R0 M_dir RB2 hC0 huMax heta1 k.1 c)
       (Real.exp_pos _).le zero_le_one).trans (le_of_eq (one_mul 1))⟩
  have h2 := hqB c₂ σ₂; have h3 := hqB B₃.cell σ₃
  have hB0 : 0 ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hBLe := egloBTrip_le_n_pow6 hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hWh : |wh| ≤ 2 * (N : ℝ) * (n : ℝ) ^ 6 := by
    dsimp only [wh]; unfold egloWhRho
    calc |∑ j : Fin k.1, _|
        ≤ ∑ j : Fin k.1, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k.1, (2 * (n : ℝ) ^ 6) := by
          refine Finset.sum_le_sum fun j _ => ?_
          dsimp only; split_ifs with hA hQ0
          · rw [abs_zero]; positivity
          · have hpLe1 : spec.pCell j.1 c₁ ≤ 1 := by
              have hS := spec.hpSum j.1
              calc spec.pCell j.1 c₁ ≤ ∑ c' ∈ spec.A_cur j.1, spec.pCell j.1 c' :=
                    Finset.single_le_sum (fun c' hc' => spec.hp0 j.1 c' hc') hA
                _ ≤ 1 := le_of_eq hS
            have hQGe1 : (1 : ℝ) ≤ (((pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩).openSet ∩
                paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) := by
              have hNe : ((pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩).openSet ∩
                  paperRefinedCellPts hn R0 M_dir c₁).card ≠ 0 := fun h => hQ0 (by exact_mod_cast h)
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr hNe
            have hPick0 : 0 ≤ spec.pCell j.1 c₁ / (((pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩).openSet ∩
                paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) :=
              div_nonneg (spec.hp0 j.1 c₁ hA) (by linarith)
            have hPick1 : spec.pCell j.1 c₁ / (((pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩).openSet ∩
                paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) ≤ 1 :=
              (div_le_one (by linarith)).mpr (le_trans hpLe1 hQGe1)
            have hqHat1 : 0 ≤ concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j.1 c₁ ∧
                concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j.1 c₁ ≤ 1 := by
              unfold concreteQHatGen
              have hP0 : 0 ≤ ∏ d : PaperBand1DirIdx R0, band1BetaTotStep M_dir n j.1 d.1 (c₁.band1Band d) := by
                rw [← sum_band1SigProbStep_eq_prod]
                exact Finset.sum_nonneg fun σ _ => (band1SigProbStep_bounds c₁ σ).1
              have hP1 : (∏ d : PaperBand1DirIdx R0, band1BetaTotStep M_dir n j.1 d.1 (c₁.band1Band d)) ≤ 1 := by
                rw [← sum_band1SigProbStep_eq_prod]; exact sum_band1SigProbStep_le_one c₁
              have hQ0' : 0 ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j.1 c₁ := (Real.exp_pos _).le
              have hQ1' := concreteQSlHatGen_le_one_da hn3 R0 M_dir RB2 hC0 huMax heta1 j.1 c₁
              exact ⟨mul_nonneg hP0 hQ0', (mul_le_mul hP1 hQ1' hQ0' zero_le_one).trans (le_of_eq (one_mul 1))⟩
            have hDTot : ∀ ij : Fin m × Fin m,
                |egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 j.1 (pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ⟨c₁, ij.1, ij.2⟩| ≤
                  ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := fun ij => by
              unfold egloDeltaQTot egloDeltaQ egloQOpen
              rw [Finset.sum_sub_distrib]
              have hS1 : (∑ σ : Band1StateSig R0,
                  ((stateLabeledOpenSet (pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
                    (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ).card : ℝ)) =
                  (((pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩).openSet ∩
                    microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
                exact_mod_cast sum_stateLabeledOpenSet_card _ _
              have hS2 : (∑ σ : Band1StateSig R0,
                  ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) *
                    band1SigProbStep M_dir n j.1 c₁ σ *
                    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j.1 c₁) =
                  ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) *
                    concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j.1 c₁ := by
                unfold concreteQHatGen
                change _ = ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) *
                  ((∏ d : PaperBand1DirIdx R0, band1BetaTotStep M_dir n j.1 d.1 (c₁.band1Band d)) *
                    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j.1 c₁)
                rw [← sum_band1SigProbStep_eq_prod, ← Finset.sum_mul, ← Finset.mul_sum]; ring
              rw [hS1, hS2]
              have hO0 : (0 : ℝ) ≤ (((pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩).openSet ∩
                  microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := Nat.cast_nonneg _
              have hOLe : (((pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩).openSet ∩
                  microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) ≤
                  ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
                exact_mod_cast Finset.card_le_card Finset.inter_subset_right
              have hC0' : (0 : ℝ) ≤ ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := Nat.cast_nonneg _
              rw [abs_le]; constructor <;> nlinarith
            have hSum1 : |∑ ij : Fin m × Fin m,
                egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                  egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 j.1 (pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ⟨c₁, ij.1, ij.2⟩| ≤
                (n : ℝ) ^ 6 := by
              calc _ ≤ ∑ ij : Fin m × Fin m,
                    egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                      ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
                    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => ?_)
                    rw [abs_mul, abs_of_nonneg (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)]
                    exact mul_le_mul_of_nonneg_left (hDTot ij) (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)
                _ = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := sum_egloT1_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
                _ ≤ (n : ℝ) ^ 6 := hBLe
            rw [abs_mul, abs_of_nonneg hPick0]
            have hA1 : |egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ *
                concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j.1 c₁| ≤ (n : ℝ) ^ 6 := by
              rw [abs_of_nonneg (mul_nonneg hB0 hqHat1.1)]
              calc _ ≤ (n : ℝ) ^ 6 * 1 := mul_le_mul hBLe hqHat1.2 hqHat1.1 (pow_nonneg (Nat.cast_nonneg _) 6)
                _ = (n : ℝ) ^ 6 := mul_one _
            have hIn : |egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ *
                concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j.1 c₁ +
                ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                  egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 j.1 (pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ⟨c₁, ij.1, ij.2⟩| ≤
                2 * (n : ℝ) ^ 6 := by
              have hT := abs_add_le (egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ *
                concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j.1 c₁)
                (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                  egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 j.1 (pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ⟨c₁, ij.1, ij.2⟩)
              linarith
            calc _ ≤ 1 * (2 * (n : ℝ) ^ 6) := mul_le_mul hPick1 hIn (abs_nonneg _) zero_le_one
              _ = 2 * (n : ℝ) ^ 6 := one_mul _
          · rw [abs_zero]; positivity
      _ = (k.1 : ℝ) * (2 * (n : ℝ) ^ 6) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (2 * (n : ℝ) ^ 6) := by
          have hkLe : (k.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.2
          exact mul_le_mul_of_nonneg_right hkLe (by positivity)
      _ = 2 * (N : ℝ) * (n : ℝ) ^ 6 := by ring
  have hρ0 : 0 ≤ ρ1 := div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ n k.1 c₁) hnPos.le
  have hρ1Le : ρ1 ≤ ρ_max := by
    calc ρ1 ≤ ρ_max / (n : ℝ) := div_le_div_of_nonneg_right hρLe hnPos.le
      _ ≤ ρ_max := div_le_self hρMax hnGe1
  have hT3NN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    unfold egloT3; dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg hB0 (Nat.cast_nonneg _)
  have h20 := h2.1; have h21 := h2.2; have h30 := h3.1; have h31 := h3.2
  have hA0 : |wh * q2 * q3| ≤ 2 * (N : ℝ) * (n : ℝ) ^ 6 := by
    rw [abs_mul, abs_mul, abs_of_nonneg h20, abs_of_nonneg h30]
    have hq23 : q2 * q3 ≤ 1 := by nlinarith
    calc _ = |wh| * (q2 * q3) := by ring
      _ ≤ (2 * (N : ℝ) * (n : ℝ) ^ 6) * 1 := mul_le_mul hWh hq23 (by positivity) (by positivity)
      _ = 2 * (N : ℝ) * (n : ℝ) ^ 6 := mul_one _
  have hA3 : |ρ1 * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
      egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st B₃ σ₃ * q2)| ≤ ρ_max * (n : ℝ) ^ 6 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hρ0, abs_of_nonneg hT3NN, abs_of_nonneg h20]
    have hIn : egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * |egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st B₃ σ₃| * q2 ≤
        (n : ℝ) ^ 6 := by
      calc _ ≤ (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (abs_egloDeltaQ_le_card hn3 R0 M_dir RB2 hm hC0 huMax heta1 k.1 st B₃ σ₃) hT3NN)
              h21 h20 (mul_nonneg hT3NN (Nat.cast_nonneg _))
        _ = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by rw [mul_one, egloT3_mul_card_eq_egloBTrip]
        _ ≤ (n : ℝ) ^ 6 := hBLe
    exact mul_le_mul hρ1Le hIn (by positivity) hρMax
  have hA2 : |ρ1 * ((∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ σ₂) * q3)| ≤ ρ_max * (n : ℝ) ^ 6 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ0, abs_of_nonneg h30]
    have hS : |∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ σ₂| ≤ (n : ℝ) ^ 6 := by
      calc _ ≤ ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => ?_)
            rw [abs_mul, abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)]
            exact mul_le_mul_of_nonneg_left (abs_egloDeltaQ_le_card hn3 R0 M_dir RB2 hm hC0 huMax heta1 k.1 st _ σ₂)
              (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)
        _ = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := sum_egloT2_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
        _ ≤ (n : ℝ) ^ 6 := hBLe
    have hIn : |∑ ij : Fin m × Fin m, _| * q3 ≤ (n : ℝ) ^ 6 :=
      (mul_le_mul hS h31 h30 (pow_nonneg (Nat.cast_nonneg _) 6)).trans (le_of_eq (mul_one _))
    exact mul_le_mul hρ1Le hIn (by positivity) hρMax
  have hTri := abs_add_le
    (wh * q2 * q3 + ρ1 * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
      egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st B₃ σ₃ * q2))
    (ρ1 * ((∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ σ₂) * q3))
  have hTri2 := abs_add_le (wh * q2 * q3)
    (ρ1 * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
      egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st B₃ σ₃ * q2))
  linarith

lemma abs_egloTSHat_le {n N : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    {C0 uMax eta1 ρ_max : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1) (hρMax : 0 ≤ ρ_max)
    (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (hρLe : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k.1 c₁ ≤ ρ_max)
    (σ₂ σ₃ : Band1StateSig R0) (a : NonTrivCharIdx D₀) (isIm : Bool) :
    |egloTSHat (N := N) (by omega : 0 < n) R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm| ≤
      ((N : ℝ) + 2 * ρ_max) * (n : ℝ) ^ 6 := by
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  unfold egloTSHat; dsimp only
  set spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  set st := pref (Fin.last k.1)
  set wh := egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm
  set ρ1 := unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)
  set q2 := band1SigProbStep M_dir n k.1 c₂ σ₂ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
  set q3 := band1SigProbStep M_dir n k.1 B₃.cell σ₃ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 B₃.cell
  have hqB : ∀ (c : PaperRefinedCell R0) (σ : Band1StateSig R0),
      0 ≤ band1SigProbStep M_dir n k.1 c σ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c ∧
      band1SigProbStep M_dir n k.1 c σ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c ≤ 1 := fun c σ =>
    ⟨mul_nonneg (band1SigProbStep_bounds c σ).1 (Real.exp_pos _).le,
     (mul_le_mul (band1SigProbStep_bounds c σ).2 (concreteQSlHatGen_le_one_da hn3 R0 M_dir RB2 hC0 huMax heta1 k.1 c)
       (Real.exp_pos _).le zero_le_one).trans (le_of_eq (one_mul 1))⟩
  have h2 := hqB c₂ σ₂; have h3 := hqB B₃.cell σ₃
  have hB0 : 0 ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hBLe := egloBTrip_le_n_pow6 hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hWh : |wh| ≤ (N : ℝ) * (n : ℝ) ^ 6 := by
    dsimp only [wh]; unfold egloWhRhoHat
    calc |∑ j : Fin k.1, _|
        ≤ ∑ j : Fin k.1, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k.1, ((n : ℝ) ^ 6) := by
          refine Finset.sum_le_sum fun j _ => ?_
          dsimp only; split_ifs with hA hQ0
          · rw [abs_zero]; positivity
          · have hpLe1 : spec.pCell j.1 c₁ ≤ 1 := by
              have hS := spec.hpSum j.1
              calc spec.pCell j.1 c₁ ≤ ∑ c' ∈ spec.A_cur j.1, spec.pCell j.1 c' :=
                    Finset.single_le_sum (fun c' hc' => spec.hp0 j.1 c' hc') hA
                _ ≤ 1 := le_of_eq hS
            have hQGe1 : (1 : ℝ) ≤ (((pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩).openSet ∩
                paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) := by
              have hNe : ((pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩).openSet ∩
                  paperRefinedCellPts hn R0 M_dir c₁).card ≠ 0 := fun h => hQ0 (by exact_mod_cast h)
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr hNe
            have hPick0 : 0 ≤ spec.pCell j.1 c₁ / (((pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩).openSet ∩
                paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) :=
              div_nonneg (spec.hp0 j.1 c₁ hA) (by linarith)
            have hPick1 : spec.pCell j.1 c₁ / (((pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩).openSet ∩
                paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) ≤ 1 :=
              (div_le_one (by linarith)).mpr (le_trans hpLe1 hQGe1)
            have hQHSum : ∀ ij : Fin m × Fin m,
                |∑ σ₁ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ (pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm| ≤
                  ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := fun ij => by
              calc _ ≤ ∑ σ₁ : Band1StateSig R0, |egloQHat hn R0 M_dir hm D₀ (pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ σ₁ : Band1StateSig R0, ((stateLabeledOpenSet (pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
                      (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁).card : ℝ) := by
                    refine Finset.sum_le_sum fun σ₁ _ => ?_
                    unfold egloQHat
                    calc _ ≤ ∑ _v ∈ stateLabeledOpenSet _ _ σ₁, (1 : ℝ) :=
                          le_trans (Finset.abs_sum_le_sum_abs _ _)
                            (Finset.sum_le_sum fun v _ => egloCharWeight_abs_le_one D₀ a isIm v)
                      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                _ = (((pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩).openSet ∩
                      microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
                    exact_mod_cast sum_stateLabeledOpenSet_card _ _
                _ ≤ ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
                    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
            have hSum1 : |∑ ij : Fin m × Fin m,
                egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                  (∑ σ₁ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ (pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm)| ≤
                (n : ℝ) ^ 6 := by
              calc _ ≤ ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                      ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
                    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => ?_)
                    rw [abs_mul]
                    exact mul_le_mul (abs_egloT1Hat_le_egloT1 hn hm a isIm _ c₂ B₃) (hQHSum ij)
                      (abs_nonneg _) (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)
                _ = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := sum_egloT1_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
                _ ≤ (n : ℝ) ^ 6 := hBLe
            rw [abs_mul, abs_of_nonneg hPick0]
            calc _ ≤ 1 * (n : ℝ) ^ 6 := mul_le_mul hPick1 hSum1 (abs_nonneg _) zero_le_one
              _ = (n : ℝ) ^ 6 := one_mul _
          · rw [abs_zero]; positivity
      _ = (k.1 : ℝ) * (n : ℝ) ^ 6 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (n : ℝ) ^ 6 := by
          have hkLe : (k.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.2
          exact mul_le_mul_of_nonneg_right hkLe (pow_nonneg (Nat.cast_nonneg _) 6)
  have hρ0 : 0 ≤ ρ1 := div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ n k.1 c₁) hnPos.le
  have hρ1Le : ρ1 ≤ ρ_max := by
    calc ρ1 ≤ ρ_max / (n : ℝ) := div_le_div_of_nonneg_right hρLe hnPos.le
      _ ≤ ρ_max := div_le_self hρMax hnGe1
  have hT3NN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    unfold egloT3; dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg hB0 (Nat.cast_nonneg _)
  have h20 := h2.1; have h21 := h2.2; have h30 := h3.1; have h31 := h3.2
  have hA0 : |wh * q2 * q3| ≤ (N : ℝ) * (n : ℝ) ^ 6 := by
    rw [abs_mul, abs_mul, abs_of_nonneg h20, abs_of_nonneg h30]
    have hq23 : q2 * q3 ≤ 1 := by nlinarith
    calc _ = |wh| * (q2 * q3) := by ring
      _ ≤ ((N : ℝ) * (n : ℝ) ^ 6) * 1 := mul_le_mul hWh hq23 (by positivity) (by positivity)
      _ = (N : ℝ) * (n : ℝ) ^ 6 := mul_one _
  have hA3 : |ρ1 * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
      egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm * q2)| ≤ ρ_max * (n : ℝ) ^ 6 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hρ0, abs_of_nonneg hT3NN, abs_of_nonneg h20]
    have hIn : egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * |egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm| * q2 ≤
        (n : ℝ) ^ 6 := by
      calc _ ≤ (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (abs_egloQHat_le_card hn R0 M_dir D₀ hm st B₃ σ₃ a isIm) hT3NN)
              h21 h20 (mul_nonneg hT3NN (Nat.cast_nonneg _))
        _ = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by rw [mul_one, egloT3_mul_card_eq_egloBTrip]
        _ ≤ (n : ℝ) ^ 6 := hBLe
    exact mul_le_mul hρ1Le hIn (by positivity) hρMax
  have hA2 : |ρ1 * ((∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm) * q3)| ≤ ρ_max * (n : ℝ) ^ 6 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ0, abs_of_nonneg h30]
    have hS : |∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm| ≤ (n : ℝ) ^ 6 := by
      calc _ ≤ ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (abs_egloT2Hat_le_egloT2 hn hm a isIm c₁ _ B₃)
              (abs_egloQHat_le_card hn R0 M_dir D₀ hm st _ σ₂ a isIm) (abs_nonneg _)
              (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)
        _ = egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := sum_egloT2_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
        _ ≤ (n : ℝ) ^ 6 := hBLe
    have hIn : |∑ ij : Fin m × Fin m, _| * q3 ≤ (n : ℝ) ^ 6 :=
      (mul_le_mul hS h31 h30 (pow_nonneg (Nat.cast_nonneg _) 6)).trans (le_of_eq (mul_one _))
    exact mul_le_mul hρ1Le hIn (by positivity) hρMax
  have hTri := abs_add_le
    (wh * q2 * q3 + ρ1 * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
      egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm * q2))
    (ρ1 * ((∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm) * q3))
  have hTri2 := abs_add_le (wh * q2 * q3)
    (ρ1 * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
      egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm * q2))
  linarith

/-! ### 2. Linear-Reference Affected-Set (`B_norm`) & Conditional-`L¹` (`A_step`) Bounds -/

/-- Exact single-factor normalized step-difference bound (pointwise in `cellAffectedSet`). -/
lemma egloNormFactor_step_diff_le {n k R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1) (subBase : Bool)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (st st' : FullProcessState n (PaperBand1LineIdx n R0)) (hSubOpen : st'.openSet ⊆ st.openSet)
    {Δ_max varB : ℝ}
    (hΔLe :
      let hn : 0 < n := by omega
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (hΔ1 : Δ_max ≤ 1)
    (σ : Band1StateSig R0)
    (hVar : |band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ| ≤ varB) :
    let hn : 0 < n := by omega
    let qSl : ℕ → ℝ := fun t => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let U : ℕ → FullProcessState n (PaperBand1LineIdx n R0) → ℝ := fun t s =>
      weightedStateOpenCount wt s A σ / qSl t -
      (if subBase then (A.card : ℝ) * band1SigProbStep M_dir n t c σ else 0)
    |U (k + 1) st' - U k st| ≤
      ((cellAffectedSet st st' A).card : ℝ) / qSl (k + 1) +
      (2 * Δ_max) * (((st.openSet ∩ A).card : ℝ) / qSl k) +
      (if subBase then (A.card : ℝ) * varB else 0) := by
  intro hn qSl U
  have hQPos : ∀ t, 0 < qSl t := fun _ => Real.exp_pos _
  have hRat := concreteQSlHatGen_step_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c (le_trans hΔLe hΔ1)
  dsimp only at hRat
  have hWCard : |weightedStateOpenCount wt st A σ| ≤ ((st.openSet ∩ A).card : ℝ) := by
    unfold weightedStateOpenCount
    calc _ ≤ ∑ _u ∈ stateLabeledOpenSet st A σ, (1 : ℝ) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun u _ => hwt u)
      _ = ((stateLabeledOpenSet st A σ).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((st.openSet ∩ A).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hInvDiff : |1 / qSl (k + 1) - 1 / qSl k| ≤ (2 * Δ_max) / qSl k := by
    have hEq : 1 / qSl (k + 1) - 1 / qSl k = (qSl k / qSl (k + 1) - 1) / qSl k := by
      field_simp [(hQPos k).ne', (hQPos (k + 1)).ne']
    rw [hEq, abs_div, abs_of_pos (hQPos k), abs_of_nonneg (by linarith [hRat.2.2.2.2.1])]
    exact div_le_div_of_nonneg_right (by linarith [hRat.2.2.2.2.2, hΔLe]) (hQPos k).le
  have hId : U (k + 1) st' - U k st =
      (weightedStateOpenCount wt st' A σ - weightedStateOpenCount wt st A σ) / qSl (k + 1) +
      (1 / qSl (k + 1) - 1 / qSl k) * weightedStateOpenCount wt st A σ -
      (if subBase then (A.card : ℝ) * (band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ) else 0) := by
    dsimp only [U]; split_ifs <;> ring
  rw [hId]
  have hT1 : |(weightedStateOpenCount wt st' A σ - weightedStateOpenCount wt st A σ) / qSl (k + 1)| ≤
      ((cellAffectedSet st st' A).card : ℝ) / qSl (k + 1) := by
    rw [abs_div, abs_of_pos (hQPos (k + 1))]
    exact div_le_div_of_nonneg_right
      (weightedStateOpenCount_step_diff_le_affected wt hwt st st' hSubOpen A σ) (hQPos (k + 1)).le
  have hT2 : |(1 / qSl (k + 1) - 1 / qSl k) * weightedStateOpenCount wt st A σ| ≤
      (2 * Δ_max) * (((st.openSet ∩ A).card : ℝ) / qSl k) := by
    rw [abs_mul]
    calc _ ≤ ((2 * Δ_max) / qSl k) * ((st.openSet ∩ A).card : ℝ) :=
          mul_le_mul hInvDiff hWCard (abs_nonneg _) (div_nonneg (by linarith [hRat.1, hΔLe]) (hQPos k).le)
      _ = (2 * Δ_max) * (((st.openSet ∩ A).card : ℝ) / qSl k) := by ring
  have hT3 : |(if subBase then (A.card : ℝ) * (band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ) else 0)| ≤
      (if subBase then (A.card : ℝ) * varB else 0) := by
    split_ifs
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left hVar (Nat.cast_nonneg _)
    · rw [abs_zero]
  have hTri1 := abs_sub
    ((weightedStateOpenCount wt st' A σ - weightedStateOpenCount wt st A σ) / qSl (k + 1) +
     (1 / qSl (k + 1) - 1 / qSl k) * weightedStateOpenCount wt st A σ)
    (if subBase then (A.card : ℝ) * (band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ) else 0)
  have hTri2 := abs_add_le
    ((weightedStateOpenCount wt st' A σ - weightedStateOpenCount wt st A σ) / qSl (k + 1))
    ((1 / qSl (k + 1) - 1 / qSl k) * weightedStateOpenCount wt st A σ)
  linarith

/-- Exact single-factor conditional-`L¹` step-difference bound. -/
lemma egloNormFactor_condExp_abs_diff_le {n N k R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (hR0 : 0 < R0)
    (hR0RB2 : R0 ≤ RB2) (hk : k < N)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1) (subBase : Bool)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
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
    {R1_max H_sl_max P_thin_max Δ_max varB : ℝ}
    (hR1 : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1_max)
    (hSl : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ A,
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st u + band3DelProb spec k st u ≤ H_sl_max ∧
      pThinOfState spec k st u ≤ P_thin_max)
    (hΔLe :
      let hn : 0 < n := by omega
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (hΔ1 : Δ_max ≤ 1)
    (σ : Band1StateSig R0)
    (hVar : |band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ| ≤ varB) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let qSl : ℕ → ℝ := fun t => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let U : ℕ → FullProcessState n (PaperBand1LineIdx n R0) → ℝ := fun t s =>
      weightedStateOpenCount wt s A σ / qSl t -
      (if subBase then (A.card : ℝ) * band1SigProbStep M_dir n t c σ else 0)
    μ.condExp ℱ k (fun ω' => |U (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) - U k st|) ω ≤
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) *
        (((st.openSet ∩ A).card : ℝ) / qSl (k + 1)) +
      (2 * Δ_max) * (((st.openSet ∩ A).card : ℝ) / qSl k) +
      (if subBase then (A.card : ℝ) * varB else 0) := by
  intro hn spec μ ℱ st qSl U
  have hFib : μ.fiberProb ℱ k ω ≠ 0 := by
    have hLe : μ.prob ω ≤ μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      have hT : μ.prob ω = if ℱ.hist k ω = ℱ.hist k ω then μ.prob ω else 0 := by simp
      rw [hT]; exact Finset.single_le_sum (f := fun ω' => if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
    linarith
  have hQPos : ∀ t, 0 < qSl t := fun _ => Real.exp_pos _
  have hRat := concreteQSlHatGen_step_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c (le_trans hΔLe hΔ1)
  dsimp only at hRat
  have hWCard : |weightedStateOpenCount wt st A σ| ≤ ((st.openSet ∩ A).card : ℝ) := by
    unfold weightedStateOpenCount
    calc _ ≤ ∑ _u ∈ stateLabeledOpenSet st A σ, (1 : ℝ) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun u _ => hwt u)
      _ = ((stateLabeledOpenSet st A σ).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((st.openSet ∩ A).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hInvDiff : |1 / qSl (k + 1) - 1 / qSl k| ≤ (2 * Δ_max) / qSl k := by
    have hEq : 1 / qSl (k + 1) - 1 / qSl k = (qSl k / qSl (k + 1) - 1) / qSl k := by
      field_simp [(hQPos k).ne', (hQPos (k + 1)).ne']
    rw [hEq, abs_div, abs_of_pos (hQPos k), abs_of_nonneg (by linarith [hRat.2.2.2.2.1])]
    exact div_le_div_of_nonneg_right (by linarith [hRat.2.2.2.2.2, hΔLe]) (hQPos k).le
  set C_det : ℝ := (2 * Δ_max) * (((st.openSet ∩ A).card : ℝ) / qSl k) +
    (if subBase then (A.card : ℝ) * varB else 0)
  have hPt : ∀ ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0),
      |U (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) - U k st| ≤
        (1 / qSl (k + 1)) * |weightedStateOpenCount wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ -
          weightedStateOpenCount wt st A σ| + C_det := by
    intro ω'
    set st' := ω' ⟨k + 1, Nat.succ_lt_succ hk⟩
    have hId : U (k + 1) st' - U k st =
        (weightedStateOpenCount wt st' A σ - weightedStateOpenCount wt st A σ) / qSl (k + 1) +
        (1 / qSl (k + 1) - 1 / qSl k) * weightedStateOpenCount wt st A σ -
        (if subBase then (A.card : ℝ) * (band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ) else 0) := by
      dsimp only [U]; split_ifs <;> ring
    rw [hId]
    have hT1 : |(weightedStateOpenCount wt st' A σ - weightedStateOpenCount wt st A σ) / qSl (k + 1)| =
        (1 / qSl (k + 1)) * |weightedStateOpenCount wt st' A σ - weightedStateOpenCount wt st A σ| := by
      rw [abs_div, abs_of_pos (hQPos (k + 1))]; ring
    have hT2 : |(1 / qSl (k + 1) - 1 / qSl k) * weightedStateOpenCount wt st A σ| ≤
        (2 * Δ_max) * (((st.openSet ∩ A).card : ℝ) / qSl k) := by
      rw [abs_mul]
      calc _ ≤ ((2 * Δ_max) / qSl k) * ((st.openSet ∩ A).card : ℝ) :=
            mul_le_mul hInvDiff hWCard (abs_nonneg _) (div_nonneg (by linarith [hRat.1, hΔLe]) (hQPos k).le)
        _ = (2 * Δ_max) * (((st.openSet ∩ A).card : ℝ) / qSl k) := by ring
    have hT3 : |(if subBase then (A.card : ℝ) * (band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ) else 0)| ≤
        (if subBase then (A.card : ℝ) * varB else 0) := by
      split_ifs
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left hVar (Nat.cast_nonneg _)
      · rw [abs_zero]
    have hTri1 := abs_sub
      ((weightedStateOpenCount wt st' A σ - weightedStateOpenCount wt st A σ) / qSl (k + 1) +
       (1 / qSl (k + 1) - 1 / qSl k) * weightedStateOpenCount wt st A σ)
      (if subBase then (A.card : ℝ) * (band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ) else 0)
    have hTri2 := abs_add_le
      ((weightedStateOpenCount wt st' A σ - weightedStateOpenCount wt st A σ) / qSl (k + 1))
      ((1 / qSl (k + 1) - 1 / qSl k) * weightedStateOpenCount wt st A σ)
    dsimp only [C_det]; linarith
  have hMono := μ.condExp_mono ℱ k hPt ω
  rw [μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k, μ.condExp_const ℱ k C_det ω hFib] at hMono
  have hCondW := weightedStateOpenCount_condExp_abs_diff_le hn hR0 hR0RB2 hk C0 uMax eta1 wt hwt A ω
    hProb hNotAb hNonempty hSlackAll hR1 hSl σ
  dsimp only at hCondW
  have hMul := mul_le_mul_of_nonneg_left hCondW (one_div_nonneg.mpr (hQPos (k + 1)).le)
  have hEq : (1 / qSl (k + 1)) *
      (((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) *
        ((st.openSet ∩ A).card : ℝ)) =
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) *
        (((st.openSet ∩ A).card : ℝ) / qSl (k + 1)) := by ring
  dsimp only [C_det] at hMono; linarith

/-- Helper: `|(1 / qDen(k+1)) * (X(k+1) - X(k))| ≤ |X(k+1)/qDen(k+1) - X(k)/qDen(k)| + |1 - qDen(k)/qDen(k+1)| * |X(k)/qDen(k)|`. -/
private lemma inv_qDen_step_diff_le {q0 q1 x0 x1 : ℝ} (hq0 : 0 < q0) (hq1 : 0 < q1) :
    |(1 / q1) * (x1 - x0)| ≤ |x1 / q1 - x0 / q0| + |q0 / q1 - 1| * |x0 / q0| := by
  have hId : (1 / q1) * (x1 - x0) = (x1 / q1 - x0 / q0) - (q0 / q1 - 1) * (x0 / q0) := by
    field_simp [hq0.ne', hq1.ne']; ring
  rw [hId]
  calc _ ≤ |x1 / q1 - x0 / q0| + |(q0 / q1 - 1) * (x0 / q0)| := abs_sub _ _
    _ = _ := by rw [abs_mul]

/-- Exact helper for `|f1 * g1 - f0 * g0| ≤ |f1 - f0| * |g0| + |f1| * |g1 - g0|` with `|f1| ≤ M_f`. -/
private lemma abs_mul_step_diff_le {f0 f1 g0 g1 : ℝ} :
    |f1 * g1 - f0 * g0| ≤ |f1| * |g1 - g0| + |f1 - f0| * |g0| := by
  have hId : f1 * g1 - f0 * g0 = f1 * (g1 - g0) + (f1 - f0) * g0 := by ring
  rw [hId]
  calc _ ≤ |f1 * (g1 - g0)| + |(f1 - f0) * g0| := abs_add_le _ _
    _ = |f1| * |g1 - g0| + |f1 - f0| * |g0| := by rw [abs_mul, abs_mul]

private lemma condExp_finset_sum {Ω ι : Type*} [Fintype Ω] (μ : FinProbSpace Ω)
    (ℱ : FinFiltration Ω) (k : ℕ) (s : Finset ι) (f : ι → Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ k (fun ω' => ∑ i ∈ s, f i ω') ω = ∑ i ∈ s, μ.condExp ℱ k (f i) ω := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    unfold FinProbSpace.condExp; split_ifs <;> simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    rw [μ.condExp_add ℱ k, ih]

private lemma mul_le_one_of_bounds {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := (mul_le_mul ha1 hb1 hb0 zero_le_one).trans (le_of_eq (one_mul 1))

private lemma prod2_sig_step_diff_le {a0 a1 b0 b1 varB : ℝ}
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

private lemma prod3_sig_step_diff_le {a0 a1 b0 b1 c0 c1 varB : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : a0 ≤ 1) (hb0 : 0 ≤ b0) (hb1 : b0 ≤ 1)
    (hb0' : 0 ≤ b1) (hb1' : b1 ≤ 1) (hc0' : 0 ≤ c1) (hc1' : c1 ≤ 1)
    (hVa : |a1 - a0| ≤ varB) (hVb : |b1 - b0| ≤ varB) (hVc : |c1 - c0| ≤ varB) :
    |a1 * b1 * c1 - a0 * b0 * c0| ≤ 3 * varB := by
  have hV0 : 0 ≤ varB := le_trans (abs_nonneg _) hVa
  have hId : a1 * b1 * c1 - a0 * b0 * c0 =
      (a1 - a0) * (b1 * c1) + (a0 * c1) * (b1 - b0) + (a0 * b0) * (c1 - c0) := by ring
  rw [hId]
  have hbc : 0 ≤ b1 * c1 ∧ b1 * c1 ≤ 1 := ⟨mul_nonneg hb0' hc0', by nlinarith⟩
  have hac : 0 ≤ a0 * c1 ∧ a0 * c1 ≤ 1 := ⟨mul_nonneg ha0 hc0', by nlinarith⟩
  have hab : 0 ≤ a0 * b0 ∧ a0 * b0 ≤ 1 := ⟨mul_nonneg ha0 hb0, by nlinarith⟩
  have t1 : |(a1 - a0) * (b1 * c1)| ≤ varB := by
    rw [abs_mul, abs_of_nonneg hbc.1]
    exact (mul_le_mul hVa hbc.2 hbc.1 hV0).trans (le_of_eq (mul_one _))
  have t2 : |(a0 * c1) * (b1 - b0)| ≤ varB := by
    rw [abs_mul, abs_of_nonneg hac.1]
    exact (mul_le_mul hac.2 hVb (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  have t3 : |(a0 * b0) * (c1 - c0)| ≤ varB := by
    rw [abs_mul, abs_of_nonneg hab.1]
    exact (mul_le_mul hab.2 hVc (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  linarith [abs_add_le ((a1 - a0) * (b1 * c1) + (a0 * c1) * (b1 - b0)) ((a0 * b0) * (c1 - c0)),
    abs_add_le ((a1 - a0) * (b1 * c1)) ((a0 * c1) * (b1 - b0))]

private lemma sum_microSubCellPts_affected_eq_cell {n R0 M_dir m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (st st' : FullProcessState n (PaperBand1LineIdx n R0)) (c : PaperRefinedCell R0) :
    (∑ ij : Fin m × Fin m, ((cellAffectedSet st st' (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩)).card : ℝ)) =
      ((cellAffectedSet st st' (paperRefinedCellPts hn R0 M_dir c)).card : ℝ) := by
  have hDisj : ((Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).PairwiseDisjoint
      (fun ij => cellAffectedSet st st' (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩)) := fun a _ b _ hNe => by
    rw [Function.onFun, Finset.disjoint_left]; intro u ha hb
    have ha' := (Finset.mem_inter.mp (Finset.mem_filter.mp ha).1).2
    have hb' := (Finset.mem_inter.mp (Finset.mem_filter.mp hb).1).2
    exact Finset.disjoint_left.mp (microSubCellPts_disjoint hn R0 M_dir hm
      (fun hEq => hNe (Prod.ext (congrArg MicroSubCell.ix hEq) (congrArg MicroSubCell.iy hEq)))) ha' hb'
  have hBi : (Finset.univ : Finset (Fin m × Fin m)).biUnion
      (fun ij => cellAffectedSet st st' (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩)) =
      cellAffectedSet st st' (paperRefinedCellPts hn R0 M_dir c) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cellAffectedSet, Finset.mem_filter, Finset.mem_inter]
    rw [← biUnion_microSubCellPts_eq_cell hn R0 M_dir hm c]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ij, ⟨huO, huB⟩, hAff⟩; exact ⟨⟨huO, ij, huB⟩, hAff⟩
    · rintro ⟨⟨huO, ij, huB⟩, hAff⟩; exact ⟨ij, ⟨huO, huB⟩, hAff⟩
  have hCard := Finset.card_biUnion hDisj
  rw [hBi] at hCard
  exact_mod_cast hCard.symm

/-- **UNIFIED `TR` / `TRHat` NORMALIZED AFFECTED-SET INCREMENT BOUND (`B_norm` FOR `R_k / R̂_k`)**:
    Bounds `|(1 / qDen₃(k+1)) * (TR(k+1, st') - TR(k, st))|` purely in terms of `|aff(c)| / qSl(k+1, c)`,
    `Δ_max`, `varB`, and `egloBTrip` (ZERO `1 / qSl` blow-up!). -/
lemma egloTR_norm_step_diff_le {n k R0 M_dir RB2 m : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (st st' : FullProcessState n (PaperBand1LineIdx n R0)) (hSubOpen : st'.openSet ⊆ st.openSet)
    {B_aff T_max Δ_max varB : ℝ}
    (hBaff0 : 0 ≤ B_aff) (hTmax0 : 0 ≤ T_max) (hΔ1 : 3 * Δ_max ≤ 1)
    (hAff1 : ((cellAffectedSet st st' (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁)).card : ℝ) /
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c₁ ≤ B_aff)
    (hAff2 : ((cellAffectedSet st st' (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂)).card : ℝ) /
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂ ≤ B_aff)
    (hAff3 : ((cellAffectedSet st st' (paperRefinedCellPts (by omega : 0 < n) R0 M_dir B₃.cell)).card : ℝ) /
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) B₃.cell ≤ B_aff)
    (hOpenB3 : ((st.openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃).card : ℝ) ≤
      2 * ((microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃).card : ℝ) *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpen2 : ∀ ij : Fin m × Fin m,
      ((st.openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) ≤
      2 * ((microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOpen1 : ∀ ij : Fin m × Fin m,
      ((st.openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) ≤
      2 * ((microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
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
      3 * T_max * B_aff + (72 * Δ_max + 24 * varB) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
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
  -- Normalized form `TR(t, s) / qDen(t)`:
  let b1 := fun t => band1SigProbStep M_dir n t c₁ σ₁
  let b2 := fun t => band1SigProbStep M_dir n t c₂ σ₂
  let b3 := fun t => band1SigProbStep M_dir n t B₃.cell σ₃
  have hb1 : ∀ t, 0 ≤ b1 t ∧ b1 t ≤ 1 := fun _ => band1SigProbStep_bounds c₁ σ₁
  have hb2 : ∀ t, 0 ≤ b2 t ∧ b2 t ≤ 1 := fun _ => band1SigProbStep_bounds c₂ σ₂
  have hb3 : ∀ t, 0 ≤ b3 t ∧ b3 t ≤ 1 := fun _ => band1SigProbStep_bounds B₃.cell σ₃
  let U : (c : PaperRefinedCell R0) → (A : Finset (Fin n × Fin n)) → (σ : Band1StateSig R0) →
      ℕ → FullProcessState n (PaperBand1LineIdx n R0) → ℝ := fun c A σ t s =>
    weightedStateOpenCount (fun _ => 1) s A σ / qSl t c - (A.card : ℝ) * band1SigProbStep M_dir n t c σ
  have hW1 : ∀ (s : FullProcessState n (PaperBand1LineIdx n R0)) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0),
      weightedStateOpenCount (fun _ => 1) s A σ = ((stateLabeledOpenSet s A σ).card : ℝ) := fun s A σ => by
    unfold weightedStateOpenCount; rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hNormEq : ∀ t s,
      egloTR hn R0 M_dir RB2 hm C0 uMax eta1 t s c₁ c₂ B₃ σ₁ σ₂ σ₃ / qDen t =
      egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 t * b2 t * b3 t) +
      (b1 t * b2 t) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ t s) +
      (b1 t * b3 t) * (∑ ij : Fin m × Fin m,
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ t s) +
      (b2 t * b3 t) * (∑ ij : Fin m × Fin m,
        egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ t s) := by
    intro t s
    have hDQ : ∀ (B : MicroSubCell R0 m) (σ : Band1StateSig R0),
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t s B σ / qSl t B.cell =
          U B.cell (microSubCellPts hn R0 M_dir hm B) σ t s := fun B σ => by
      unfold egloDeltaQ egloQOpen; dsimp only [U, qSl]; rw [hW1]
      set qB := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t B.cell
      have hqB : qB ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hqB]
    unfold egloTR; dsimp only [qDen, qSl, b1, b2, b3]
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
    rw [← hS2, ← hS1, hDQ3]
    field_simp [hq1, hq2, hq3]
  -- Bounds on `|U(k, st)|`:
  have hUAbs : ∀ (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0),
      ((st.openSet ∩ A).card : ℝ) ≤ 2 * (A.card : ℝ) * qSl k c → |U c A σ k st| ≤ 3 * (A.card : ℝ) := by
    intro c A σ hO
    dsimp only [U]; rw [hW1]
    have h1 : ((stateLabeledOpenSet st A σ).card : ℝ) / qSl k c ≤ 2 * (A.card : ℝ) := by
      rw [div_le_iff₀ (hQPos k c)]
      have hSub : ((stateLabeledOpenSet st A σ).card : ℝ) ≤ ((st.openSet ∩ A).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      linarith
    have h2 : (A.card : ℝ) * band1SigProbStep M_dir n k c σ ≤ (A.card : ℝ) := by
      calc _ ≤ (A.card : ℝ) * 1 := mul_le_mul_of_nonneg_left (band1SigProbStep_bounds c σ).2 (Nat.cast_nonneg _)
        _ = (A.card : ℝ) := mul_one _
    have h10 : 0 ≤ ((stateLabeledOpenSet st A σ).card : ℝ) / qSl k c := div_nonneg (Nat.cast_nonneg _) (hQPos k c).le
    have h20 : 0 ≤ (A.card : ℝ) * band1SigProbStep M_dir n k c σ :=
      mul_nonneg (Nat.cast_nonneg _) (band1SigProbStep_bounds c σ).1
    rw [abs_le]; constructor <;> linarith
  have hT3NN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    unfold egloT3; dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg hB0 (Nat.cast_nonneg _)
  have hU3Abs : |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st| ≤
      3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    rw [abs_mul, abs_of_nonneg hT3NN]
    calc _ ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (3 * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) :=
          mul_le_mul_of_nonneg_left (hUAbs B₃.cell _ σ₃ hOpenB3) hT3NN
      _ = 3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by rw [← mul_assoc, mul_comm _ (3 : ℝ), mul_assoc, egloT3_mul_card_eq_egloBTrip]
  have hU2Abs : |∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st| ≤
      3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    calc _ ≤ ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            (3 * ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => ?_)
          rw [abs_mul, abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)]
          exact mul_le_mul_of_nonneg_left (hUAbs c₂ _ σ₂ (hOpen2 ij)) (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)
      _ = 3 * ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ij _ => by ring
      _ = 3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by rw [sum_egloT2_mul_card_eq_egloBTrip]
  have hU1Abs : |∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
      U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st| ≤
      3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    calc _ ≤ ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
            (3 * ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => ?_)
          rw [abs_mul, abs_of_nonneg (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)]
          exact mul_le_mul_of_nonneg_left (hUAbs c₁ _ σ₁ (hOpen1 ij)) (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)
      _ = 3 * ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
            ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ij _ => by ring
      _ = 3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by rw [sum_egloT1_mul_card_eq_egloBTrip]
  -- Bound on `|TR(k, st) / qDen(k)| ≤ 10 * egloBTrip`:
  have hNormCur : |egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ / qDen k| ≤
      10 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    rw [hNormEq k st]
    set z0 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 k * b2 k * b3 k)
    set z3 := (b1 k * b2 k) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)
    set z2 := (b1 k * b3 k) * (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)
    set z1 := (b2 k * b3 k) * (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st)
    have hP0 : |z0| ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      have hbc : 0 ≤ b1 k * b2 k * b3 k ∧ b1 k * b2 k * b3 k ≤ 1 :=
        ⟨mul_nonneg (mul_nonneg (hb1 k).1 (hb2 k).1) (hb3 k).1,
         mul_le_one_of_bounds (mul_le_one_of_bounds (hb1 k).2 (hb2 k).1 (hb2 k).2) (hb3 k).1 (hb3 k).2⟩
      dsimp only [z0]; rw [abs_of_nonneg (mul_nonneg hB0 hbc.1)]
      exact (mul_le_mul_of_nonneg_left hbc.2 hB0).trans (le_of_eq (mul_one _))
    have hP3 : |z3| ≤ 3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      dsimp only [z3]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb1 k).1 (hb2 k).1)]
      exact (mul_le_mul (mul_le_one_of_bounds (hb1 k).2 (hb2 k).1 (hb2 k).2) hU3Abs (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    have hP2 : |z2| ≤ 3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      dsimp only [z2]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb1 k).1 (hb3 k).1)]
      exact (mul_le_mul (mul_le_one_of_bounds (hb1 k).2 (hb3 k).1 (hb3 k).2) hU2Abs (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    have hP1 : |z1| ≤ 3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      dsimp only [z1]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb2 k).1 (hb3 k).1)]
      exact (mul_le_mul (mul_le_one_of_bounds (hb2 k).2 (hb3 k).1 (hb3 k).2) hU1Abs (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    linarith [abs_add_le ((z0 + z3) + z2) z1, abs_add_le (z0 + z3) z2, abs_add_le z0 z3]
  -- Step difference of each of the 4 normalized terms:
  have hDiff0 : |egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 (k + 1) * b2 (k + 1) * b3 (k + 1)) -
      egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 k * b2 k * b3 k)| ≤
      3 * varB * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hB0]
    have hP := prod3_sig_step_diff_le (hb1 k).1 (hb1 k).2 (hb2 k).1 (hb2 k).2
      (hb2 (k + 1)).1 (hb2 (k + 1)).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar1 hVar2 hVar3
    calc _ ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (3 * varB) := mul_le_mul_of_nonneg_left hP hB0
      _ = _ := by ring
  have hU3Diff : |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st' -
      egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st| ≤
      T_max * B_aff + (4 * Δ_max + varB) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hT3NN]
    have hF := egloNormFactor_step_diff_le hn3 hC0 huMax heta1 (fun _ => 1) (fun _ => by norm_num) true
      B₃.cell (microSubCellPts hn R0 M_dir hm B₃) st st' hSubOpen (hΔLe B₃.cell (by simp)) hΔEach1 σ₃ hVar3
    dsimp only at hF; simp only [↓reduceIte] at hF
    have hAffB3 : ((cellAffectedSet st st' (microSubCellPts hn R0 M_dir hm B₃)).card : ℝ) / qSl (k + 1) B₃.cell ≤ B_aff := by
      refine le_trans (div_le_div_of_nonneg_right ?_ (hQPos (k + 1) B₃.cell).le) hAff3
      exact_mod_cast Finset.card_le_card (cellAffectedSet_mono st st' (microSubCellPts_subset_cell hn R0 M_dir hm B₃))
    have hO3 : ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ) / qSl k B₃.cell ≤
        2 * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) :=
      (div_le_iff₀ (hQPos k B₃.cell)).mpr hOpenB3
    have hStep : |U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st' -
        U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st| ≤
        B_aff + (4 * Δ_max + varB) * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left hO3 (by linarith : 0 ≤ 2 * Δ_max)
      linarith
    calc _ ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
            (B_aff + (4 * Δ_max + varB) * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hStep hT3NN
      _ = egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * B_aff +
          (4 * Δ_max + varB) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) := by ring
      _ ≤ T_max * B_aff + (4 * Δ_max + varB) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
          rw [egloT3_mul_card_eq_egloBTrip]
          exact add_le_add (mul_le_mul_of_nonneg_right hT3Le hBaff0) le_rfl
  have hU2Diff : |(∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
      (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)| ≤
      T_max * B_aff + (4 * Δ_max + varB) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    rw [← Finset.sum_sub_distrib]
    have hEach : ∀ ij : Fin m × Fin m,
        |egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st' -
         egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st| ≤
        T_max * (((cellAffectedSet st st' (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩)).card : ℝ) / qSl (k + 1) c₂) +
        (4 * Δ_max + varB) * (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) := fun ij => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)]
      have hF := egloNormFactor_step_diff_le hn3 hC0 huMax heta1 (fun _ => 1) (fun _ => by norm_num) true
        c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) st st' hSubOpen (hΔLe c₂ (by simp)) hΔEach1 σ₂ hVar2
      dsimp only at hF; simp only [↓reduceIte] at hF
      have hO : ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) / qSl k c₂ ≤
          2 * ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) :=
        (div_le_iff₀ (hQPos k c₂)).mpr (hOpen2 ij)
      have hStep : |U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st' -
          U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st| ≤
          ((cellAffectedSet st st' (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩)).card : ℝ) / qSl (k + 1) c₂ +
          (4 * Δ_max + varB) * ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_left hO (by linarith : 0 ≤ 2 * Δ_max)
        linarith
      calc _ ≤ egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (((cellAffectedSet st st' (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩)).card : ℝ) / qSl (k + 1) c₂ +
              (4 * Δ_max + varB) * ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hStep (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)
        _ = egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (((cellAffectedSet st st' (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩)).card : ℝ) / qSl (k + 1) c₂) +
            (4 * Δ_max + varB) * (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (hT2Le ij) (div_nonneg (Nat.cast_nonneg _) (hQPos (k + 1) c₂).le)) le_rfl
    calc _ ≤ ∑ ij : Fin m × Fin m, _ := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => hEach ij)
      _ = T_max * ((∑ ij : Fin m × Fin m, ((cellAffectedSet st st' (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩)).card : ℝ)) / qSl (k + 1) c₂) +
          (4 * Δ_max + varB) * (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_div]
      _ = T_max * (((cellAffectedSet st st' (paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) / qSl (k + 1) c₂) +
          (4 * Δ_max + varB) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
          rw [sum_microSubCellPts_affected_eq_cell hn hm st st' c₂, sum_egloT2_mul_card_eq_egloBTrip]
      _ ≤ T_max * B_aff + (4 * Δ_max + varB) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ :=
          add_le_add (mul_le_mul_of_nonneg_left hAff2 hTmax0) le_rfl
  have hU1Diff : |(∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st') -
      (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st)| ≤
      T_max * B_aff + (4 * Δ_max + varB) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    rw [← Finset.sum_sub_distrib]
    have hEach : ∀ ij : Fin m × Fin m,
        |egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
            U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st' -
         egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
            U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st| ≤
        T_max * (((cellAffectedSet st st' (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩)).card : ℝ) / qSl (k + 1) c₁) +
        (4 * Δ_max + varB) * (egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) := fun ij => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)]
      have hF := egloNormFactor_step_diff_le hn3 hC0 huMax heta1 (fun _ => 1) (fun _ => by norm_num) true
        c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) st st' hSubOpen (hΔLe c₁ (by simp)) hΔEach1 σ₁ hVar1
      dsimp only at hF; simp only [↓reduceIte] at hF
      have hO : ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) / qSl k c₁ ≤
          2 * ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) :=
        (div_le_iff₀ (hQPos k c₁)).mpr (hOpen1 ij)
      have hStep : |U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st' -
          U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st| ≤
          ((cellAffectedSet st st' (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩)).card : ℝ) / qSl (k + 1) c₁ +
          (4 * Δ_max + varB) * ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_left hO (by linarith : 0 ≤ 2 * Δ_max)
        linarith
      calc _ ≤ egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
              (((cellAffectedSet st st' (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩)).card : ℝ) / qSl (k + 1) c₁ +
              (4 * Δ_max + varB) * ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hStep (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)
        _ = egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
              (((cellAffectedSet st st' (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩)).card : ℝ) / qSl (k + 1) c₁) +
            (4 * Δ_max + varB) * (egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
              ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (hT1Le ij) (div_nonneg (Nat.cast_nonneg _) (hQPos (k + 1) c₁).le)) le_rfl
    calc _ ≤ ∑ ij : Fin m × Fin m, _ := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => hEach ij)
      _ = T_max * ((∑ ij : Fin m × Fin m, ((cellAffectedSet st st' (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩)).card : ℝ)) / qSl (k + 1) c₁) +
          (4 * Δ_max + varB) * (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
            ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_div]
      _ = T_max * (((cellAffectedSet st st' (paperRefinedCellPts hn R0 M_dir c₁)).card : ℝ) / qSl (k + 1) c₁) +
          (4 * Δ_max + varB) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
          rw [sum_microSubCellPts_affected_eq_cell hn hm st st' c₁, sum_egloT1_mul_card_eq_egloBTrip]
      _ ≤ T_max * B_aff + (4 * Δ_max + varB) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ :=
          add_le_add (mul_le_mul_of_nonneg_left hAff1 hTmax0) le_rfl
  -- Combine via `abs_mul_step_diff_le` + `inv_qDen_step_diff_le`:
  have hD3 : |(b1 (k + 1) * b2 (k + 1)) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st') -
      (b1 k * b2 k) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)| ≤
      T_max * B_aff + (4 * Δ_max + 7 * varB) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    have hM := abs_mul_step_diff_le (f0 := b1 k * b2 k) (f1 := b1 (k + 1) * b2 (k + 1))
      (g0 := egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)
      (g1 := egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st')
    have hf1 : |b1 (k + 1) * b2 (k + 1)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (hb1 (k + 1)).1 (hb2 (k + 1)).1)]
      exact mul_le_one_of_bounds (hb1 (k + 1)).2 (hb2 (k + 1)).1 (hb2 (k + 1)).2
    have hfd := prod2_sig_step_diff_le (hb1 k).1 (hb1 k).2 (hb2 (k + 1)).1 (hb2 (k + 1)).2 hVar1 hVar2
    have t1 : |b1 (k + 1) * b2 (k + 1)| * _ ≤ T_max * B_aff + (4 * Δ_max + varB) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ :=
      (mul_le_mul hf1 hU3Diff (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    have t2 : |b1 (k + 1) * b2 (k + 1) - b1 k * b2 k| * _ ≤ (2 * varB) * (3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) :=
      mul_le_mul hfd hU3Abs (abs_nonneg _) (by linarith)
    linarith
  have hD2 : |(b1 (k + 1) * b3 (k + 1)) * (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
      (b1 k * b3 k) * (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)| ≤
      T_max * B_aff + (4 * Δ_max + 7 * varB) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    have hM := abs_mul_step_diff_le (f0 := b1 k * b3 k) (f1 := b1 (k + 1) * b3 (k + 1))
      (g0 := ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)
      (g1 := ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st')
    have hf1 : |b1 (k + 1) * b3 (k + 1)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (hb1 (k + 1)).1 (hb3 (k + 1)).1)]
      exact mul_le_one_of_bounds (hb1 (k + 1)).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2
    have hfd := prod2_sig_step_diff_le (hb1 k).1 (hb1 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar1 hVar3
    have t1 : |b1 (k + 1) * b3 (k + 1)| * _ ≤ T_max * B_aff + (4 * Δ_max + varB) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ :=
      (mul_le_mul hf1 hU2Diff (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    have t2 : |b1 (k + 1) * b3 (k + 1) - b1 k * b3 k| * _ ≤ (2 * varB) * (3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) :=
      mul_le_mul hfd hU2Abs (abs_nonneg _) (by linarith)
    linarith
  have hD1 : |(b2 (k + 1) * b3 (k + 1)) * (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st') -
      (b2 k * b3 k) * (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st)| ≤
      T_max * B_aff + (4 * Δ_max + 7 * varB) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    have hM := abs_mul_step_diff_le (f0 := b2 k * b3 k) (f1 := b2 (k + 1) * b3 (k + 1))
      (g0 := ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st)
      (g1 := ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st')
    have hf1 : |b2 (k + 1) * b3 (k + 1)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (hb2 (k + 1)).1 (hb3 (k + 1)).1)]
      exact mul_le_one_of_bounds (hb2 (k + 1)).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2
    have hfd := prod2_sig_step_diff_le (hb2 k).1 (hb2 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar2 hVar3
    have t1 : |b2 (k + 1) * b3 (k + 1)| * _ ≤ T_max * B_aff + (4 * Δ_max + varB) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ :=
      (mul_le_mul hf1 hU1Diff (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    have t2 : |b2 (k + 1) * b3 (k + 1) - b2 k * b3 k| * _ ≤ (2 * varB) * (3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) :=
      mul_le_mul hfd hU1Abs (abs_nonneg _) (by linarith)
    linarith
  have hNormDiff : |egloTR hn R0 M_dir RB2 hm C0 uMax eta1 (k + 1) st' c₁ c₂ B₃ σ₁ σ₂ σ₃ / qDen (k + 1) -
      egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ / qDen k| ≤
      3 * T_max * B_aff + (12 * Δ_max + 24 * varB) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    rw [hNormEq (k + 1) st', hNormEq k st]
    set A1 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 (k + 1) * b2 (k + 1) * b3 (k + 1)) -
      egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 k * b2 k * b3 k)
    set A2 := (b1 (k + 1) * b2 (k + 1)) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st') -
      (b1 k * b2 k) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)
    set A3 := (b1 (k + 1) * b3 (k + 1)) * (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
      (b1 k * b3 k) * (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)
    set A4 := (b2 (k + 1) * b3 (k + 1)) * (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st') -
      (b2 k * b3 k) * (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st)
    refine le_trans (b := |(A1 + A2) + (A3 + A4)|) (le_of_eq (congrArg abs (by dsimp only [A1, A2, A3, A4]; ring))) ?_
    linarith [abs_add_le (A1 + A2) (A3 + A4), abs_add_le A1 A2, abs_add_le A3 A4]
  have hSplit := inv_qDen_step_diff_le (hQDenPos k) (hQDenPos (k + 1))
    (x0 := egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃)
    (x1 := egloTR hn R0 M_dir RB2 hm C0 uMax eta1 (k + 1) st' c₁ c₂ B₃ σ₁ σ₂ σ₃)
  have hRatDiff : |qDen k / qDen (k + 1) - 1| ≤ 6 * Δ_max := by
    rw [abs_of_nonneg (by linarith [hRat3.2.2.2.1])]
    linarith [hRat3.2.2.2.2, hΔLe c₁ (by simp), hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
  have hRem : |qDen k / qDen (k + 1) - 1| * |egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ / qDen k| ≤
      (6 * Δ_max) * (10 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) :=
    mul_le_mul hRatDiff hNormCur (abs_nonneg _) (by linarith)
  linarith

set_option maxHeartbeats 600000 in
/-- **EXACT `TR` CONDITIONAL-`L¹` STEP-DIFFERENCE BOUND (`A_step` FOR `R_k`)**! -/
lemma egloTR_norm_condExp_abs_diff_le {n N k R0 M_dir RB2 m : ℕ} (hn3 : 3 ≤ n) (hR0 : 0 < R0)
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
    {R1_max H_sl_max P_thin_max Δ_max varB : ℝ}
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
    (hOpenB3 : (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃).card : ℝ) ≤
      2 * ((microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃).card : ℝ) *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hOpen2 : ∀ ij : Fin m × Fin m,
      (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) ≤
      2 * ((microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hOpen1 : ∀ ij : Fin m × Fin m,
      (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) ≤
      2 * ((microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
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
       72 * Δ_max + 24 * varB) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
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
  have hRatC : ∀ c ∈ ({c₁, c₂, B₃.cell} : Finset (PaperRefinedCell R0)), qSl k c / qSl (k + 1) c ≤ 3 := fun c hc => by
    have hR := concreteQSlHatGen_step_ratio_le hn3 R0 M_dir RB2 hC0 huMax heta1 k c (le_trans (hΔLe c hc) hΔEach1)
    dsimp only at hR; linarith [hR.2.2.2.2.2, hΔLe c hc, hΔEach1]
  let b1 := fun t => band1SigProbStep M_dir n t c₁ σ₁
  let b2 := fun t => band1SigProbStep M_dir n t c₂ σ₂
  let b3 := fun t => band1SigProbStep M_dir n t B₃.cell σ₃
  have hb1 : ∀ t, 0 ≤ b1 t ∧ b1 t ≤ 1 := fun _ => band1SigProbStep_bounds c₁ σ₁
  have hb2 : ∀ t, 0 ≤ b2 t ∧ b2 t ≤ 1 := fun _ => band1SigProbStep_bounds c₂ σ₂
  have hb3 : ∀ t, 0 ≤ b3 t ∧ b3 t ≤ 1 := fun _ => band1SigProbStep_bounds B₃.cell σ₃
  let U : (c : PaperRefinedCell R0) → (A : Finset (Fin n × Fin n)) → (σ : Band1StateSig R0) →
      ℕ → FullProcessState n (PaperBand1LineIdx n R0) → ℝ := fun c A σ t s =>
    weightedStateOpenCount (fun _ => 1) s A σ / qSl t c - (A.card : ℝ) * band1SigProbStep M_dir n t c σ
  have hW1 : ∀ (s : FullProcessState n (PaperBand1LineIdx n R0)) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0),
      weightedStateOpenCount (fun _ => 1) s A σ = ((stateLabeledOpenSet s A σ).card : ℝ) := fun s A σ => by
    unfold weightedStateOpenCount; rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hNormEq : ∀ t s,
      egloTR hn R0 M_dir RB2 hm C0 uMax eta1 t s c₁ c₂ B₃ σ₁ σ₂ σ₃ / qDen t =
      egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 t * b2 t * b3 t) +
      (b1 t * b2 t) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ t s) +
      (b1 t * b3 t) * (∑ ij : Fin m × Fin m,
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ t s) +
      (b2 t * b3 t) * (∑ ij : Fin m × Fin m,
        egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ t s) := by
    intro t s
    have hDQ : ∀ (B : MicroSubCell R0 m) (σ : Band1StateSig R0),
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 t s B σ / qSl t B.cell =
          U B.cell (microSubCellPts hn R0 M_dir hm B) σ t s := fun B σ => by
      unfold egloDeltaQ egloQOpen; dsimp only [U, qSl]; rw [hW1]
      set qB := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t B.cell
      have hqB : qB ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hqB]
    unfold egloTR; dsimp only [qDen, qSl, b1, b2, b3]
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
  have hUAbs : ∀ (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0),
      ((st.openSet ∩ A).card : ℝ) ≤ 2 * (A.card : ℝ) * qSl k c → |U c A σ k st| ≤ 3 * (A.card : ℝ) := by
    intro c A σ hO; dsimp only [U]; rw [hW1]
    have h1 : ((stateLabeledOpenSet st A σ).card : ℝ) / qSl k c ≤ 2 * (A.card : ℝ) := by
      rw [div_le_iff₀ (hQPos k c)]
      have hSub : ((stateLabeledOpenSet st A σ).card : ℝ) ≤ ((st.openSet ∩ A).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      linarith
    have h2 : (A.card : ℝ) * band1SigProbStep M_dir n k c σ ≤ (A.card : ℝ) :=
      (mul_le_mul_of_nonneg_left (band1SigProbStep_bounds c σ).2 (Nat.cast_nonneg _)).trans (le_of_eq (mul_one _))
    have h10 : 0 ≤ ((stateLabeledOpenSet st A σ).card : ℝ) / qSl k c := div_nonneg (Nat.cast_nonneg _) (hQPos k c).le
    have h20 : 0 ≤ (A.card : ℝ) * band1SigProbStep M_dir n k c σ :=
      mul_nonneg (Nat.cast_nonneg _) (band1SigProbStep_bounds c σ).1
    rw [abs_le]; constructor <;> linarith
  -- Pointwise domination by a deterministic constant plus the 3 linear combinations of `|U(k+1) - U(k)|`:
  set C_det : ℝ := (60 * Δ_max + 21 * varB) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
  have hPt : ∀ ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0),
      |(1 / qDen (k + 1)) *
        (egloTR hn R0 M_dir RB2 hm C0 uMax eta1 (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ₁ σ₂ σ₃ -
         egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃)| ≤
      egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
        |U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) -
         U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st| +
      (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        |U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) -
         U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st|) +
      (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        |U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) -
         U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st|) +
      C_det := by
    intro ω'
    set st' := ω' ⟨k + 1, Nat.succ_lt_succ hk⟩
    have hSplit := inv_qDen_step_diff_le (hQDenPos k) (hQDenPos (k + 1))
      (x0 := egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃)
      (x1 := egloTR hn R0 M_dir RB2 hm C0 uMax eta1 (k + 1) st' c₁ c₂ B₃ σ₁ σ₂ σ₃)
    have hU3A : |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st| ≤
        3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      rw [abs_mul, abs_of_nonneg hT3NN]
      calc _ ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * (3 * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) :=
            mul_le_mul_of_nonneg_left (hUAbs B₃.cell _ σ₃ hOpenB3) hT3NN
        _ = 3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by rw [← mul_assoc, mul_comm _ (3 : ℝ), mul_assoc, egloT3_mul_card_eq_egloBTrip]
    have hU2A : |∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st| ≤
        3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      calc _ ≤ ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (3 * ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => ?_)
            rw [abs_mul, abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)]
            exact mul_le_mul_of_nonneg_left (hUAbs c₂ _ σ₂ (hOpen2 ij)) (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)
        _ = 3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
            rw [← sum_egloT2_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ij _ => by ring
    have hU1A : |∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st| ≤
        3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      calc _ ≤ ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
              (3 * ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => ?_)
            rw [abs_mul, abs_of_nonneg (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)]
            exact mul_le_mul_of_nonneg_left (hUAbs c₁ _ σ₁ (hOpen1 ij)) (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)
        _ = 3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
            rw [← sum_egloT1_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ij _ => by ring
    have hCur : |egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ / qDen k| ≤
        10 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      rw [hNormEq k st]
      set z0 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 k * b2 k * b3 k)
      set z3 := (b1 k * b2 k) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)
      set z2 := (b1 k * b3 k) * (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)
      set z1 := (b2 k * b3 k) * (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ * U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st)
      have hP0 : |z0| ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
        have hbc : 0 ≤ b1 k * b2 k * b3 k ∧ b1 k * b2 k * b3 k ≤ 1 :=
          ⟨mul_nonneg (mul_nonneg (hb1 k).1 (hb2 k).1) (hb3 k).1,
           mul_le_one_of_bounds (mul_le_one_of_bounds (hb1 k).2 (hb2 k).1 (hb2 k).2) (hb3 k).1 (hb3 k).2⟩
        dsimp only [z0]; rw [abs_of_nonneg (mul_nonneg hB0 hbc.1)]
        exact (mul_le_mul_of_nonneg_left hbc.2 hB0).trans (le_of_eq (mul_one _))
      have hP3 : |z3| ≤ 3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
        dsimp only [z3]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb1 k).1 (hb2 k).1)]
        exact (mul_le_mul (mul_le_one_of_bounds (hb1 k).2 (hb2 k).1 (hb2 k).2) hU3A (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      have hP2 : |z2| ≤ 3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
        dsimp only [z2]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb1 k).1 (hb3 k).1)]
        exact (mul_le_mul (mul_le_one_of_bounds (hb1 k).2 (hb3 k).1 (hb3 k).2) hU2A (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      have hP1 : |z1| ≤ 3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
        dsimp only [z1]; rw [abs_mul, abs_of_nonneg (mul_nonneg (hb2 k).1 (hb3 k).1)]
        exact (mul_le_mul (mul_le_one_of_bounds (hb2 k).2 (hb3 k).1 (hb3 k).2) hU1A (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      linarith [abs_add_le ((z0 + z3) + z2) z1, abs_add_le (z0 + z3) z2, abs_add_le z0 z3]
    have hRatDiff : |qDen k / qDen (k + 1) - 1| ≤ 6 * Δ_max := by
      rw [abs_of_nonneg (by linarith [hRat3.2.2.2.1])]
      linarith [hRat3.2.2.2.2, hΔLe c₁ (by simp), hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
    have hRem : |qDen k / qDen (k + 1) - 1| * |egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ / qDen k| ≤
        (6 * Δ_max) * (10 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) :=
      mul_le_mul hRatDiff hCur (abs_nonneg _) (by linarith)
    -- Bound `|TR(k+1)/qDen(k+1) - TR(k)/qDen(k)|`:
    have hND : |egloTR hn R0 M_dir RB2 hm C0 uMax eta1 (k + 1) st' c₁ c₂ B₃ σ₁ σ₂ σ₃ / qDen (k + 1) -
        egloTR hn R0 M_dir RB2 hm C0 uMax eta1 k st c₁ c₂ B₃ σ₁ σ₂ σ₃ / qDen k| ≤
        egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * |U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st' -
          U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st| +
        (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          |U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st' -
           U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st|) +
        (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          |U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st' -
           U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st|) +
        21 * varB * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      rw [hNormEq (k + 1) st', hNormEq k st]
      set A1 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 (k + 1) * b2 (k + 1) * b3 (k + 1)) -
        egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (b1 k * b2 k * b3 k)
      set A2 := (b1 (k + 1) * b2 (k + 1)) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st') -
        (b1 k * b2 k) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)
      set A3 := (b1 (k + 1) * b3 (k + 1)) * (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
        (b1 k * b3 k) * (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)
      set A4 := (b2 (k + 1) * b3 (k + 1)) * (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st') -
        (b2 k * b3 k) * (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st)
      have hA1 : |A1| ≤ 3 * varB * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
        dsimp only [A1]; rw [← mul_sub, abs_mul, abs_of_nonneg hB0]
        have hP := prod3_sig_step_diff_le (hb1 k).1 (hb1 k).2 (hb2 k).1 (hb2 k).2
          (hb2 (k + 1)).1 (hb2 (k + 1)).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar1 hVar2 hVar3
        calc _ ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * (3 * varB) := mul_le_mul_of_nonneg_left hP hB0
          _ = _ := by ring
      have hA2 : |A2| ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * |U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st' -
          U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st| + 6 * varB * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
        have hM := abs_mul_step_diff_le (f0 := b1 k * b2 k) (f1 := b1 (k + 1) * b2 (k + 1))
          (g0 := egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st)
          (g1 := egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st')
        have hf1 : |b1 (k + 1) * b2 (k + 1)| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg (hb1 (k + 1)).1 (hb2 (k + 1)).1)]
          exact mul_le_one_of_bounds (hb1 (k + 1)).2 (hb2 (k + 1)).1 (hb2 (k + 1)).2
        have hfd := prod2_sig_step_diff_le (hb1 k).1 (hb1 k).2 (hb2 (k + 1)).1 (hb2 (k + 1)).2 hVar1 hVar2
        have t1 : |b1 (k + 1) * b2 (k + 1)| * |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st' -
            egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st| ≤
            egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * |U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st' -
              U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st| := by
          have hD : |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st' -
              egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st| =
              egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * |U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) st' -
                U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hT3NN]
          rw [hD]
          exact (mul_le_mul_of_nonneg_right hf1 (mul_nonneg hT3NN (abs_nonneg _))).trans (le_of_eq (one_mul _))
        have t2 : |b1 (k + 1) * b2 (k + 1) - b1 k * b2 k| * _ ≤ (2 * varB) * (3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) :=
          mul_le_mul hfd hU3A (abs_nonneg _) (by linarith)
        dsimp only [A2]; linarith
      have hA3 : |A3| ≤ (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          |U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st' -
           U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st|) +
          6 * varB * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
        have hM := abs_mul_step_diff_le (f0 := b1 k * b3 k) (f1 := b1 (k + 1) * b3 (k + 1))
          (g0 := ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)
          (g1 := ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st')
        have hf1 : |b1 (k + 1) * b3 (k + 1)| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg (hb1 (k + 1)).1 (hb3 (k + 1)).1)]
          exact mul_le_one_of_bounds (hb1 (k + 1)).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2
        have hfd := prod2_sig_step_diff_le (hb1 k).1 (hb1 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar1 hVar3
        have hSumD : |(∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st') -
            (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st)| ≤
            ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              |U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) st' -
               U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st| := by
          rw [← Finset.sum_sub_distrib]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)]
        have t1 := (mul_le_mul hf1 hSumD (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
        have t2 : |b1 (k + 1) * b3 (k + 1) - b1 k * b3 k| * _ ≤ (2 * varB) * (3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) :=
          mul_le_mul hfd hU2A (abs_nonneg _) (by linarith)
        dsimp only [A3]; linarith
      have hA4 : |A4| ≤ (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
          |U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st' -
           U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st|) +
          6 * varB * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
        have hM := abs_mul_step_diff_le (f0 := b2 k * b3 k) (f1 := b2 (k + 1) * b3 (k + 1))
          (g0 := ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
            U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st)
          (g1 := ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
            U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st')
        have hf1 : |b2 (k + 1) * b3 (k + 1)| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg (hb2 (k + 1)).1 (hb3 (k + 1)).1)]
          exact mul_le_one_of_bounds (hb2 (k + 1)).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2
        have hfd := prod2_sig_step_diff_le (hb2 k).1 (hb2 k).2 (hb3 (k + 1)).1 (hb3 (k + 1)).2 hVar2 hVar3
        have hSumD : |(∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
              U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st') -
            (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
              U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st)| ≤
            ∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
              |U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) st' -
               U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st| := by
          rw [← Finset.sum_sub_distrib]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)]
        have t1 := (mul_le_mul hf1 hSumD (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
        have t2 : |b2 (k + 1) * b3 (k + 1) - b2 k * b3 k| * _ ≤ (2 * varB) * (3 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) :=
          mul_le_mul hfd hU1A (abs_nonneg _) (by linarith)
        dsimp only [A4]; linarith
      refine le_trans (b := |(A1 + A2) + (A3 + A4)|) (le_of_eq (congrArg abs (by dsimp only [A1, A2, A3, A4]; ring))) ?_
      linarith [abs_add_le (A1 + A2) (A3 + A4), abs_add_le A1 A2, abs_add_le A3 A4]
    dsimp only [C_det]; linarith
  -- Take `condExp ℱ k` of `hPt` and apply `egloNormFactor_condExp_abs_diff_le`!
  have hMono := μ.condExp_mono ℱ k hPt ω
  rw [μ.condExp_add ℱ k, μ.condExp_add ℱ k, μ.condExp_add ℱ k,
      μ.condExp_const_mul ℱ k, condExp_finset_sum, condExp_finset_sum,
      μ.condExp_const ℱ k C_det ω hFib] at hMono
  have hCond3 : egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
      μ.condExp ℱ k (fun ω' => |U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) -
        U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st|) ω ≤
      (6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
        egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    have hF := egloNormFactor_condExp_abs_diff_le hn3 hR0 hR0RB2 hk hC0 huMax heta1 (fun _ => 1)
      (fun _ => by norm_num) true B₃.cell (microSubCellPts hn R0 M_dir hm B₃) ω hProb hNotAb hNonempty
      hSlackAll hR1 (fun u hu => hSl u (Finset.mem_inter.mp hu).1 (Or.inr (Or.inr (Finset.mem_inter.mp hu).2)))
      (hΔLe B₃.cell (by simp)) hΔEach1 σ₃ hVar3
    dsimp only at hF; simp only [↓reduceIte] at hF
    have hO3k : ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ) / qSl k B₃.cell ≤
        2 * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) := (div_le_iff₀ (hQPos k B₃.cell)).mpr hOpenB3
    have hO3n : ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ) / qSl (k + 1) B₃.cell ≤
        6 * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) := by
      have hEq : ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ) / qSl (k + 1) B₃.cell =
          (((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ) / qSl k B₃.cell) * (qSl k B₃.cell / qSl (k + 1) B₃.cell) := by
        field_simp [(hQPos k B₃.cell).ne', (hQPos (k + 1) B₃.cell).ne']
      rw [hEq]
      calc _ ≤ (2 * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) * 3 :=
            mul_le_mul hO3k (hRatC B₃.cell (by simp)) (div_nonneg (hQPos k B₃.cell).le (hQPos (k + 1) B₃.cell).le) (by positivity)
        _ = _ := by ring
    have hIn : μ.condExp ℱ k (fun ω' => |U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) -
        U B₃.cell (microSubCellPts hn R0 M_dir hm B₃) σ₃ k st|) ω ≤
        (6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
          ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) := by
      have t1 := mul_le_mul_of_nonneg_left hO3n hRate0
      have t2 := mul_le_mul_of_nonneg_left hO3k (by linarith : 0 ≤ 2 * Δ_max)
      linarith
    calc _ ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
            ((6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
              ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) := mul_le_mul_of_nonneg_left hIn hT3NN
      _ = (6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
            (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)) := by ring
      _ = _ := by rw [egloT3_mul_card_eq_egloBTrip]
  have hCond2 : (∑ ij : Fin m × Fin m, μ.condExp ℱ k (fun ω' =>
      egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      |U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) -
       U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st|) ω) ≤
      (6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
        egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    calc _ ≤ ∑ ij : Fin m × Fin m,
            (6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
              (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) := by
          refine Finset.sum_le_sum fun ij _ => ?_
          rw [μ.condExp_const_mul ℱ k]
          have hF := egloNormFactor_condExp_abs_diff_le hn3 hR0 hR0RB2 hk hC0 huMax heta1 (fun _ => 1)
            (fun _ => by norm_num) true c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) ω hProb hNotAb hNonempty
            hSlackAll hR1 (fun u hu => hSl u (Finset.mem_inter.mp hu).1
              (Or.inr (Or.inl (microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ (Finset.mem_inter.mp hu).2))))
            (hΔLe c₂ (by simp)) hΔEach1 σ₂ hVar2
          dsimp only at hF; simp only [↓reduceIte] at hF
          have hOk : ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) / qSl k c₂ ≤
              2 * ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := (div_le_iff₀ (hQPos k c₂)).mpr (hOpen2 ij)
          have hOn : ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) / qSl (k + 1) c₂ ≤
              6 * ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := by
            have hEq : ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) / qSl (k + 1) c₂ =
                (((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) / qSl k c₂) * (qSl k c₂ / qSl (k + 1) c₂) := by
              field_simp [(hQPos k c₂).ne', (hQPos (k + 1) c₂).ne']
            rw [hEq]
            calc _ ≤ (2 * ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) * 3 :=
                  mul_le_mul hOk (hRatC c₂ (by simp)) (div_nonneg (hQPos k c₂).le (hQPos (k + 1) c₂).le) (by positivity)
              _ = _ := by ring
          have hIn : μ.condExp ℱ k (fun ω' =>
              |U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) -
               U c₂ (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) σ₂ k st|) ω ≤
              (6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
                ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := by
            have t1 := mul_le_mul_of_nonneg_left hOn hRate0
            have t2 := mul_le_mul_of_nonneg_left hOk (by linarith : 0 ≤ 2 * Δ_max)
            linarith
          calc _ ≤ egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                  ((6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
                    ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hIn (egloT2_nonneg hn R0 M_dir RB2 hm c₁ _ B₃)
            _ = _ := by ring
      _ = (6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
            (∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) := by rw [← Finset.mul_sum]
      _ = _ := by rw [sum_egloT2_mul_card_eq_egloBTrip]
  have hCond1 : (∑ ij : Fin m × Fin m, μ.condExp ℱ k (fun ω' =>
      egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
      |U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) -
       U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st|) ω) ≤
      (6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
        egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
    calc _ ≤ ∑ ij : Fin m × Fin m,
            (6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
              (egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) := by
          refine Finset.sum_le_sum fun ij _ => ?_
          rw [μ.condExp_const_mul ℱ k]
          have hF := egloNormFactor_condExp_abs_diff_le hn3 hR0 hR0RB2 hk hC0 huMax heta1 (fun _ => 1)
            (fun _ => by norm_num) true c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) ω hProb hNotAb hNonempty
            hSlackAll hR1 (fun u hu => hSl u (Finset.mem_inter.mp hu).1
              (Or.inl (microSubCellPts_subset_cell hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩ (Finset.mem_inter.mp hu).2)))
            (hΔLe c₁ (by simp)) hΔEach1 σ₁ hVar1
          dsimp only at hF; simp only [↓reduceIte] at hF
          have hOk : ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) / qSl k c₁ ≤
              2 * ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := (div_le_iff₀ (hQPos k c₁)).mpr (hOpen1 ij)
          have hOn : ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) / qSl (k + 1) c₁ ≤
              6 * ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
            have hEq : ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) / qSl (k + 1) c₁ =
                (((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) / qSl k c₁) * (qSl k c₁ / qSl (k + 1) c₁) := by
              field_simp [(hQPos k c₁).ne', (hQPos (k + 1) c₁).ne']
            rw [hEq]
            calc _ ≤ (2 * ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) * 3 :=
                  mul_le_mul hOk (hRatC c₁ (by simp)) (div_nonneg (hQPos k c₁).le (hQPos (k + 1) c₁).le) (by positivity)
              _ = _ := by ring
          have hIn : μ.condExp ℱ k (fun ω' =>
              |U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ (k + 1) (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) -
               U c₁ (microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩) σ₁ k st|) ω ≤
              (6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
                ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
            have t1 := mul_le_mul_of_nonneg_left hOn hRate0
            have t2 := mul_le_mul_of_nonneg_left hOk (by linarith : 0 ≤ 2 * Δ_max)
            linarith
          calc _ ≤ egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                  ((6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
                    ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hIn (egloT1_nonneg hn R0 M_dir RB2 hm _ c₂ B₃)
            _ = _ := by ring
      _ = (6 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) + 4 * Δ_max + varB) *
            (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
              ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) := by rw [← Finset.mul_sum]
      _ = _ := by rw [sum_egloT1_mul_card_eq_egloBTrip]
  dsimp only [C_det] at hMono; linarith

end NoThreeInLine.Closure
