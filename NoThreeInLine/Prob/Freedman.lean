import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Probability Spaces, Filtrations, and Freedman's Supermartingale Inequality (Lemma 8.1)

Formalizes the finite-horizon discrete probability framework and **Lemma 8.1** (Freedman 1975):
- `FinProbSpace Ω`: finite probability space with `prob ≥ 0` and `∑ ω, prob ω = 1`;
- `probOf`, `expect`, pigeonhole (`exists_of_probOf_not_lt_one`), Markov's inequality, union bound;
- `FinFiltration`: discrete filtration with exact fiber-average conditional expectation `condExp`,
  exact tower property `expect_mul_condExp`, and adapted stopping times;
- Sharp one-sided Freedman exponential moment bound:
  `exp(λ x) ≤ 1 + λ x + ((exp(λ B) - 1 - λ B) / B²) * x²` for all `x ≤ B`, `λ > 0`, `B > 0`;
- **Lemma 8.1 (`freedman_supermartingale`)**:
  ```
    P(∃ k ≤ N, X_k ≥ a ∧ ∑_{j < k} E[(ΔX_j)² | ℱ_j] ≤ ν) ≤ exp(-a² / (2 (ν + a B / 3)))
  ```
  for every supermartingale `X` with `X_0 = 0` and one-sided upward jumps `ΔX_j ≤ B`!
- **Bennett / Exponential Supermartingale Tail (`bennett_nonneg_supermartingale`)** for nonnegative
  increments `0 ≤ ΔX_j ≤ B` (used directly in Lemmas 4.5 and 4.6).
-/

namespace NoThreeInLine.Prob

open scoped BigOperators
open Classical

/-! ### 1. Finite Probability Spaces -/

/-- A finite discrete probability space `(Ω, P)`. Every finite-horizon discrete random process
    on `[0, n)²` lives on an exact `FinProbSpace Ω`. -/
structure FinProbSpace (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  sum_prob : ∑ ω, prob ω = 1

namespace FinProbSpace

variable {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω)

/-- Probability of an event `E : Ω → Prop`. -/
noncomputable def probOf (E : Ω → Prop) : ℝ :=
  ∑ ω, if E ω then μ.prob ω else 0

/-- Expectation of a real random variable `X : Ω → ℝ`. -/
noncomputable def expect (X : Ω → ℝ) : ℝ :=
  ∑ ω, μ.prob ω * X ω

lemma probOf_nonneg (E : Ω → Prop) : 0 ≤ μ.probOf E :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact μ.prob_nonneg ω; exact le_rfl]

lemma probOf_le_one (E : Ω → Prop) : μ.probOf E ≤ 1 := by
  unfold probOf
  calc ∑ ω, (if E ω then μ.prob ω else 0)
      ≤ ∑ ω, μ.prob ω := Finset.sum_le_sum fun ω _ => by split_ifs <;> [exact le_rfl; exact μ.prob_nonneg ω]
    _ = 1 := μ.sum_prob

lemma probOf_mono {E₁ E₂ : Ω → Prop} (h : ∀ ω, E₁ ω → E₂ ω) :
    μ.probOf E₁ ≤ μ.probOf E₂ := by
  unfold probOf
  apply Finset.sum_le_sum
  intro ω _
  by_cases h1 : E₁ ω
  · simp [h1, h ω h1]
  · simp only [h1, ↓reduceIte]; split_ifs <;> [exact μ.prob_nonneg ω; exact le_rfl]

lemma probOf_add_compl (E : Ω → Prop) :
    μ.probOf E + μ.probOf (fun ω => ¬ E ω) = 1 := by
  unfold probOf
  rw [← Finset.sum_add_distrib]
  dsimp only
  trans (∑ ω : Ω, μ.prob ω)
  · refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> ring
  · exact μ.sum_prob

/-- Probabilistic method pigeonhole principle: if `P(¬ E) < 1`, then `∃ ω, E ω`. -/
theorem exists_of_probOf_not_lt_one {E : Ω → Prop}
    (h : μ.probOf (fun ω => ¬ E ω) < 1) : ∃ ω : Ω, E ω := by
  by_contra hAll
  push Not at hAll
  have hEq : μ.probOf (fun ω => ¬ E ω) = 1 := by
    unfold probOf
    dsimp only
    trans (∑ ω : Ω, μ.prob ω)
    · refine Finset.sum_congr rfl fun ω _ => ?_
      have := hAll ω
      split_ifs
      rfl
    · exact μ.sum_prob
  linarith

/-- Union bound over a finite index set `s`. -/
theorem probOf_exists_le {ι : Type*} (s : Finset ι) (E : ι → Ω → Prop) :
    μ.probOf (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, μ.probOf (E i) := by
  unfold probOf
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  dsimp only
  split_ifs with hEx
  · rcases hEx with ⟨i₀, hi₀, hE₀⟩
    have hGe : (if E i₀ ω then μ.prob ω else 0) ≤ ∑ i ∈ s, (if E i ω then μ.prob ω else 0) :=
      Finset.single_le_sum (f := fun i => if E i ω then μ.prob ω else 0)
        (fun i _ => by split_ifs <;> [exact μ.prob_nonneg ω; exact le_rfl]) hi₀
    have hEq : (if E i₀ ω then μ.prob ω else 0) = μ.prob ω := by split_ifs; rfl
    linarith
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact μ.prob_nonneg ω; exact le_rfl]

lemma probOf_or_le (E₁ E₂ : Ω → Prop) :
    μ.probOf (fun ω => E₁ ω ∨ E₂ ω) ≤ μ.probOf E₁ + μ.probOf E₂ := by
  unfold probOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h1 : E₁ ω <;> by_cases h2 : E₂ ω <;>
    simp [h1, h2, μ.prob_nonneg ω]

theorem probOf_exists_univ_le {ι : Type*} [Fintype ι] (E : ι → Ω → Prop) :
    μ.probOf (fun ω => ∃ i : ι, E i ω) ≤ ∑ i : ι, μ.probOf (E i) := by
  have hEq : (fun ω => ∃ i : ι, E i ω) = fun ω => ∃ i ∈ (Finset.univ : Finset ι), E i ω := by
    funext ω; exact propext ⟨fun ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩
  rw [hEq]
  exact μ.probOf_exists_le Finset.univ E

/-- Markov's inequality on `FinProbSpace Ω`. -/
theorem markov_ineq {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) {a : ℝ} (ha : 0 < a) :
    μ.probOf (fun ω => a ≤ X ω) ≤ μ.expect X / a := by
  rw [le_div_iff₀ ha]
  unfold probOf expect
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω _
  by_cases h : a ≤ X ω
  · rw [if_pos h]; exact mul_le_mul_of_nonneg_left h (μ.prob_nonneg ω)
  · rw [if_neg h, zero_mul]; exact mul_nonneg (μ.prob_nonneg ω) (hX ω)

lemma expect_const (c : ℝ) : μ.expect (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, μ.sum_prob, one_mul]

lemma expect_add (X Y : Ω → ℝ) :
    μ.expect (fun ω => X ω + Y ω) = μ.expect X + μ.expect Y := by
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma expect_mono {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) :
    μ.expect X ≤ μ.expect Y :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.prob_nonneg ω)

/-! ### 2. Discrete Filtrations & Exact Fiber Conditional Expectation -/

/-- A discrete filtration on `Ω` represented by history projections `hist k : Ω → Hist k`
    refining monotonically (`hist (k + 1) ω₁ = hist (k + 1) ω₂ → hist k ω₁ = hist k ω₂`). -/
structure FinFiltration (Ω : Type*) where
  Hist : ℕ → Type*
  hist : (k : ℕ) → Ω → Hist k
  refine : ∀ k ω₁ ω₂, hist (k + 1) ω₁ = hist (k + 1) ω₂ → hist k ω₁ = hist k ω₂

/-- A random variable `X` is `ℱ_k`-measurable iff it depends only on `ℱ.hist k`. -/
def IsMeasurable (ℱ : FinFiltration Ω) (k : ℕ) {α : Type*} (X : Ω → α) : Prop :=
  ∀ ω₁ ω₂, ℱ.hist k ω₁ = ℱ.hist k ω₂ → X ω₁ = X ω₂

lemma isMeasurable_mono {ℱ : FinFiltration Ω} {k j : ℕ} (hkj : k ≤ j) {α : Type*} {X : Ω → α}
    (hX : IsMeasurable ℱ k X) : IsMeasurable ℱ j X := by
  induction hkj with
  | refl => exact hX
  | step _ ih =>
    intro ω₁ ω₂ hEq
    exact ih ω₁ ω₂ (ℱ.refine _ ω₁ ω₂ hEq)

/-- Fiber probability `P(hist k = hist k ω)`. -/
noncomputable def fiberProb (ℱ : FinFiltration Ω) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ ω', if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' else 0

/-- Exact conditional expectation `E[X | ℱ_k](ω)` as the fiber average over `{ω' | hist k ω' = hist k ω}`. -/
noncomputable def condExp (ℱ : FinFiltration Ω) (k : ℕ) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  if μ.fiberProb ℱ k ω = 0 then 0
  else (∑ ω', if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' * X ω' else 0) / μ.fiberProb ℱ k ω

lemma condExp_isMeasurable (ℱ : FinFiltration Ω) (k : ℕ) (X : Ω → ℝ) :
    IsMeasurable ℱ k (μ.condExp ℱ k X) := by
  intro ω₁ ω₂ hEq
  unfold condExp fiberProb
  simp [hEq]

lemma condExp_const (ℱ : FinFiltration Ω) (k : ℕ) (c : ℝ) (ω : Ω)
    (hPos : μ.fiberProb ℱ k ω ≠ 0) :
    μ.condExp ℱ k (fun _ => c) ω = c := by
  unfold condExp
  rw [if_neg hPos]
  have hNum : (∑ ω', if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' * c else 0) =
      μ.fiberProb ℱ k ω * c := by
    unfold fiberProb
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    split_ifs <;> ring
  rw [hNum, mul_div_cancel_left₀ c hPos]

lemma condExp_add (ℱ : FinFiltration Ω) (k : ℕ) (X Y : Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ k (fun ω' => X ω' + Y ω') ω = μ.condExp ℱ k X ω + μ.condExp ℱ k Y ω := by
  unfold condExp
  split_ifs with h
  · simp
  · rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ω' _ => ?_
    split_ifs <;> ring

lemma condExp_const_mul (ℱ : FinFiltration Ω) (k : ℕ) (c : ℝ) (X : Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ k (fun ω' => c * X ω') ω = c * μ.condExp ℱ k X ω := by
  unfold condExp
  split_ifs with h
  · simp
  · have hNum : (∑ ω', if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' * (c * X ω') else 0) =
        c * ∑ ω', if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' * X ω' else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      split_ifs <;> ring
    rw [hNum, mul_div_assoc]

lemma condExp_mono (ℱ : FinFiltration Ω) (k : ℕ) {X Y : Ω → ℝ}
    (hXY : ∀ ω, X ω ≤ Y ω) (ω : Ω) :
    μ.condExp ℱ k X ω ≤ μ.condExp ℱ k Y ω := by
  unfold condExp
  split_ifs with h
  · exact le_rfl
  · have hNN : 0 ≤ μ.fiberProb ℱ k ω :=
      Finset.sum_nonneg fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]
    apply div_le_div_of_nonneg_right _ hNN
    apply Finset.sum_le_sum
    intro ω' _
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hXY ω') (μ.prob_nonneg ω')
    · exact le_rfl

lemma condExp_nonneg (ℱ : FinFiltration Ω) (k : ℕ) {X : Ω → ℝ}
    (hX : ∀ ω, 0 ≤ X ω) (ω : Ω) : 0 ≤ μ.condExp ℱ k X ω := by
  have h0 : μ.condExp ℱ k (fun _ => 0) ω = 0 := by unfold condExp; simp
  rw [← h0]; exact μ.condExp_mono ℱ k hX ω

lemma condExp_mul_of_measurable (ℱ : FinFiltration Ω) (k : ℕ) {Y : Ω → ℝ}
    (hY : IsMeasurable ℱ k Y) (X : Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ k (fun ω' => Y ω' * X ω') ω = Y ω * μ.condExp ℱ k X ω := by
  unfold condExp
  split_ifs with h
  · simp
  · have hNum :
        (∑ ω', if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' * (Y ω' * X ω') else 0) =
        Y ω * ∑ ω', if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' * X ω' else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      by_cases hEq : ℱ.hist k ω' = ℱ.hist k ω
      · rw [if_pos hEq, if_pos hEq, hY ω' ω hEq]; ring
      · rw [if_neg hEq, if_neg hEq, mul_zero]
    rw [hNum, mul_div_assoc]

/-- **Exact Tower Property**: `E[E[X | ℱ_k]] = E[X]`. -/
theorem expect_condExp (ℱ : FinFiltration Ω) (k : ℕ) (X : Ω → ℝ) :
    μ.expect (μ.condExp ℱ k X) = μ.expect X := by
  unfold expect
  let imgs := Finset.univ.image (ℱ.hist k)
  have hPart : (Finset.univ : Finset Ω) = imgs.biUnion (fun h => Finset.univ.filter (fun ω => ℱ.hist k ω = h)) := by
    ext ω; simp [imgs]
  have hDisj : (imgs : Set (ℱ.Hist k)).PairwiseDisjoint (fun h => Finset.univ.filter (fun ω => ℱ.hist k ω = h)) := by
    intro h₁ _ h₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro ω h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  conv_lhs => rw [hPart, Finset.sum_biUnion hDisj]
  conv_rhs => rw [hPart, Finset.sum_biUnion hDisj]
  refine Finset.sum_congr rfl fun h _ => ?_
  set F := Finset.univ.filter (fun ω => ℱ.hist k ω = h)
  have hFiberEq : ∀ ω ∈ F, μ.fiberProb ℱ k ω = ∑ ω' ∈ F, μ.prob ω' := by
    intro ω hω
    have hEq : ℱ.hist k ω = h := (Finset.mem_filter.mp hω).2
    unfold fiberProb
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ω'; simp [F, hEq]
  have hNumEq : ∀ ω ∈ F,
      (∑ ω', if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' * X ω' else 0) =
      ∑ ω' ∈ F, μ.prob ω' * X ω' := by
    intro ω hω
    have hEq : ℱ.hist k ω = h := (Finset.mem_filter.mp hω).2
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ω'; simp [F, hEq]
  by_cases hP : ∑ ω ∈ F, μ.prob ω = 0
  · have hZero : ∀ ω ∈ F, μ.prob ω = 0 := by
      intro ω hω
      by_contra hne
      have hpos : 0 < μ.prob ω := lt_of_le_of_ne (μ.prob_nonneg ω) (Ne.symm hne)
      have hle : μ.prob ω ≤ ∑ ω' ∈ F, μ.prob ω' :=
        Finset.single_le_sum (fun x _ => μ.prob_nonneg x) hω
      linarith
    have hL : ∑ ω ∈ F, μ.prob ω * μ.condExp ℱ k X ω = 0 :=
      Finset.sum_eq_zero fun ω hω => by rw [hZero ω hω, zero_mul]
    have hR : ∑ ω ∈ F, μ.prob ω * X ω = 0 :=
      Finset.sum_eq_zero fun ω hω => by rw [hZero ω hω, zero_mul]
    rw [hL, hR]
  · have hConst : ∀ ω ∈ F, μ.condExp ℱ k X ω = (∑ ω' ∈ F, μ.prob ω' * X ω') / (∑ ω' ∈ F, μ.prob ω') := by
      intro ω hω
      unfold condExp
      rw [hFiberEq ω hω, hNumEq ω hω, if_neg hP]
    rw [Finset.sum_congr rfl fun ω hω => by rw [hConst ω hω]]
    rw [← Finset.sum_mul, mul_div_cancel₀ _ hP]

/-- **Tower Property with `ℱ_k`-Measurable Weight**: `E[Y · X] = E[Y · E[X | ℱ_k]]`. -/
theorem expect_mul_condExp (ℱ : FinFiltration Ω) (k : ℕ) {Y : Ω → ℝ}
    (hY : IsMeasurable ℱ k Y) (X : Ω → ℝ) :
    μ.expect (fun ω => Y ω * μ.condExp ℱ k X ω) = μ.expect (fun ω => Y ω * X ω) := by
  have hEq : (fun ω => Y ω * μ.condExp ℱ k X ω) = μ.condExp ℱ k (fun ω => Y ω * X ω) := by
    ext ω; exact (μ.condExp_mul_of_measurable ℱ k hY X ω).symm
  rw [hEq, μ.expect_condExp]

/-! ### 3. Elementary Analytic Inequalities for Freedman & Bennett -/

/-- Helper: if `f` is continuous on `[0, ∞)` and has nonnegative derivative on `(0, ∞)` with `f 0 = 0`,
    then `0 ≤ f x` for all `0 ≤ x`. -/
lemma nonneg_of_hasDerivAt_nonneg_Ici {f f' : ℝ → ℝ}
    (hCont : ContinuousOn f (Set.Ici 0))
    (hDeriv : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hNonneg : ∀ x, 0 < x → 0 ≤ f' x)
    (h0 : f 0 = 0) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hMon : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hCont
    · intro y hy
      have hyPos : 0 < y := by simpa [interior_Ici] using hy
      exact (hDeriv y hyPos).differentiableAt.differentiableWithinAt
    · intro y hy
      have hyPos : 0 < y := by simpa [interior_Ici] using hy
      rw [(hDeriv y hyPos).deriv]
      exact hNonneg y hyPos
  have := hMon (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  linarith

/-- Exact Freedman quadratic-exponential kernel `g(u) = (e^u - 1 - u) / u²` (`u > 0`). -/
noncomputable def freedmanPhi (u : ℝ) : ℝ :=
  (Real.exp u - 1 - u) / u ^ 2

/-- Key monotonicity inequality: for ALL `t ≤ u` with `u > 0`,
    `e^t ≤ 1 + t + ((e^u - 1 - u) / u²) * t²`! -/
theorem exp_le_one_add_add_freedmanPhi_mul_sq {t u : ℝ} (hu : 0 < u) (htu : t ≤ u) :
    Real.exp t ≤ 1 + t + freedmanPhi u * t ^ 2 := by
  have hAux_deriv_nonneg : ∀ s : ℝ, 0 ≤ (s - 1) * Real.exp s + 1 := by
    intro s
    have h1 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
    have h2 : (1 - s) * Real.exp s ≤ Real.exp (-s) * Real.exp s :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos s).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  have hAux_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ (s - 2) * Real.exp s + s + 2 := by
    intro s hs
    refine nonneg_of_hasDerivAt_nonneg_Ici
      (f := fun x : ℝ => (x - 2) * Real.exp x + x + 2)
      (f' := fun x : ℝ => (x - 1) * Real.exp x + 1) ?_ ?_ ?_ ?_ hs
    · exact (by fun_prop : Continuous fun x : ℝ => (x - 2) * Real.exp x + x + 2).continuousOn
    · intro x _
      have h1 : HasDerivAt (fun y : ℝ => y - 2) 1 x := (hasDerivAt_id x).sub_const 2
      have h2 : HasDerivAt (fun y : ℝ => (y - 2) * Real.exp y) (1 * Real.exp x + (x - 2) * Real.exp x) x :=
        h1.mul (Real.hasDerivAt_exp x)
      have h3 : HasDerivAt (fun y : ℝ => (y - 2) * Real.exp y + y + 2)
          ((1 * Real.exp x + (x - 2) * Real.exp x) + 1) x :=
        (h2.add (hasDerivAt_id x)).add_const 2
      convert h3 using 1; ring
    · intro x _; exact hAux_deriv_nonneg x
    · simp
  have hPhi_deriv : ∀ s : ℝ, s ≠ 0 →
      HasDerivAt freedmanPhi (((s - 2) * Real.exp s + s + 2) / s ^ 3) s := by
    intro s hs
    unfold freedmanPhi
    have hnum : HasDerivAt (fun x : ℝ => Real.exp x - 1 - x) (Real.exp s - 1) s :=
      ((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id s)
    have hden : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
      have h := hasDerivAt_pow 2 s
      convert h using 1; norm_num
    have hq := hnum.div hden (pow_ne_zero 2 hs)
    convert hq using 1
    field_simp [hs]; ring
  have hPhi_gt_half : ∀ s : ℝ, 0 < s → (1 / 2 : ℝ) ≤ freedmanPhi s := by
    intro s hs
    unfold freedmanPhi
    rw [le_div_iff₀ (sq_pos_of_pos hs)]
    have hGe : 0 ≤ Real.exp s - (1 + s + s ^ 2 / 2) := by
      refine nonneg_of_hasDerivAt_nonneg_Ici
        (f := fun x : ℝ => Real.exp x - (1 + x + x ^ 2 / 2))
        (f' := fun x : ℝ => Real.exp x - (1 + x)) ?_ ?_ ?_ ?_ hs.le
      · exact (by fun_prop : Continuous fun x : ℝ => Real.exp x - (1 + x + x ^ 2 / 2)).continuousOn
      · intro x _
        have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
          have h := (hasDerivAt_pow 2 x).div_const 2
          convert h using 1; ring
        have h1 : HasDerivAt (fun y : ℝ => 1 + y + y ^ 2 / 2) (0 + 1 + x) x :=
          ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add hsq
        convert (Real.hasDerivAt_exp x).sub h1 using 1; ring
      · intro x _; linarith [Real.add_one_le_exp x]
      · simp
    linarith
  have hPhi_lt_half : ∀ s : ℝ, s < 0 → freedmanPhi s ≤ (1 / 2 : ℝ) := by
    intro s hs
    unfold freedmanPhi
    rw [div_le_iff₀ (sq_pos_of_neg hs)]
    set r := -s
    have hr : 0 ≤ r := by linarith
    have hGe : 0 ≤ 1 - r + r ^ 2 / 2 - Real.exp (-r) := by
      refine nonneg_of_hasDerivAt_nonneg_Ici
        (f := fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x))
        (f' := fun x : ℝ => -1 + x + Real.exp (-x)) ?_ ?_ ?_ ?_ hr
      · exact (by fun_prop : Continuous fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x)).continuousOn
      · intro x _
        have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
          have h := (hasDerivAt_pow 2 x).div_const 2
          convert h using 1; ring
        have h1 : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2) (0 - 1 + x) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add hsq
        have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
          have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
          have hEqFun : (Real.exp ∘ fun y : ℝ => -y) = fun y : ℝ => Real.exp (-y) := rfl
          rw [hEqFun] at h
          convert h using 1; ring
        convert h1.sub h2 using 1; ring
      · intro x _; linarith [Real.add_one_le_exp (-x)]
      · simp
    have hEq : 1 - r + r ^ 2 / 2 - Real.exp (-r) = 1 + s + s ^ 2 / 2 - Real.exp s := by
      dsimp only [r]; rw [neg_neg]; ring
    linarith
  have hPhi_mono_pos : MonotoneOn freedmanPhi (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · intro x hx
      exact (hPhi_deriv x (ne_of_gt hx)).continuousAt.continuousWithinAt
    · intro x hx
      have hxPos : 0 < x := by simpa [interior_Ioi] using hx
      exact (hPhi_deriv x hxPos.ne').differentiableAt.differentiableWithinAt
    · intro x hx
      have hxPos : 0 < x := by simpa [interior_Ioi] using hx
      rw [(hPhi_deriv x hxPos.ne').deriv]
      exact div_nonneg (hAux_nonneg x hxPos.le) (by positivity)
  rcases lt_trichotomy t 0 with htNeg | rfl | htPos
  · have hLe : freedmanPhi t ≤ freedmanPhi u := le_trans (hPhi_lt_half t htNeg) (hPhi_gt_half u hu)
    unfold freedmanPhi at hLe
    have hMul := (div_le_iff₀ (sq_pos_of_neg htNeg)).mp hLe
    have hUnf : freedmanPhi u * t ^ 2 = (Real.exp u - 1 - u) / u ^ 2 * t ^ 2 := rfl
    linarith
  · simp
  · have hLe : freedmanPhi t ≤ freedmanPhi u := hPhi_mono_pos htPos hu htu
    unfold freedmanPhi at hLe
    have hMul := (div_le_iff₀ (sq_pos_of_pos htPos)).mp hLe
    have hUnf : freedmanPhi u * t ^ 2 = (Real.exp u - 1 - u) / u ^ 2 * t ^ 2 := rfl
    linarith

/-- Exact elementary optimization bound for Freedman:
    `(1 + t) * log(1 + t) - t ≥ t² / (2 * (1 + t / 3))` for all `t ≥ 0`! -/
theorem freedman_rate_func_ge {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 / (2 * (1 + t / 3)) ≤ (1 + t) * Real.log (1 + t) - t := by
  have hG'Nonneg : ∀ x : ℝ, 0 ≤ x →
      0 ≤ Real.log (1 + x) - (3 * x * (6 + x)) / (2 * (3 + x) ^ 2) := by
    intro x hx
    refine nonneg_of_hasDerivAt_nonneg_Ici
      (f := fun y : ℝ => Real.log (1 + y) - (3 * y * (6 + y)) / (2 * (3 + y) ^ 2))
      (f' := fun y : ℝ => (y ^ 2 * (y + 9)) / ((1 + y) * (3 + y) ^ 3)) ?_ ?_ ?_ ?_ hx
    · intro y hy
      have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
      have h1 : (1 + y) ≠ 0 := by linarith
      have h3 : (2 * (3 + y) ^ 2) ≠ 0 := by positivity
      have hc1 : ContinuousAt (fun z : ℝ => Real.log (1 + z)) y :=
        (Real.continuousAt_log h1).comp (continuousAt_const.add continuousAt_id)
      have hc2 : ContinuousAt (fun z : ℝ => (3 * z * (6 + z)) / (2 * (3 + z) ^ 2)) y :=
        ContinuousAt.div
          (((continuousAt_const.mul continuousAt_id).mul (continuousAt_const.add continuousAt_id)))
          (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).pow 2)) h3
      exact (hc1.sub hc2).continuousWithinAt
    · intro y hy0
      have h1 : (1 + y) ≠ 0 := by linarith
      have h3 : (3 + y) ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + y)) y := by
        have h : HasDerivAt (fun z : ℝ => Real.log (1 + z)) ((0 + 1) / (1 + y)) y :=
          ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).log h1
        convert h using 1; ring
      have hd2 : HasDerivAt (fun z : ℝ => (3 * z * (6 + z)) / (2 * (3 + z) ^ 2))
          (27 / (3 + y) ^ 3) y := by
        have hn : HasDerivAt (fun z : ℝ => 3 * z * (6 + z)) (18 + 6 * y) y := by
          have h3z : HasDerivAt (fun z : ℝ => 3 * z) (0 * y + 3 * 1) y :=
            (hasDerivAt_const y (3 : ℝ)).mul (hasDerivAt_id y)
          have h6z : HasDerivAt (fun z : ℝ => 6 + z) (0 + 1) y :=
            (hasDerivAt_const y (6 : ℝ)).add (hasDerivAt_id y)
          have h : HasDerivAt (fun z : ℝ => 3 * z * (6 + z))
              ((0 * y + 3 * 1) * (6 + y) + (3 * y) * (0 + 1)) y := h3z.mul h6z
          convert h using 1; ring
        have hd : HasDerivAt (fun z : ℝ => 2 * (3 + z) ^ 2) (4 * (3 + y)) y := by
          have h3z : HasDerivAt (fun z : ℝ => (3 + z) ^ 2) (2 * (3 + y) ^ (2 - 1) * (0 + 1)) y :=
            ((hasDerivAt_const y (3 : ℝ)).add (hasDerivAt_id y)).pow 2
          have h : HasDerivAt (fun z : ℝ => 2 * (3 + z) ^ 2)
              (0 * (3 + y) ^ 2 + 2 * (2 * (3 + y) ^ (2 - 1) * (0 + 1))) y :=
            (hasDerivAt_const y (2 : ℝ)).mul h3z
          convert h using 1; ring
        have hdiv := hn.div hd (by positivity)
        convert hdiv using 1
        field_simp [h3]; ring
      convert hd1.sub hd2 using 1
      field_simp [h1, h3]; ring
    · intro y hy0; positivity
    · simp
  have hGe : 0 ≤ (1 + t) * Real.log (1 + t) - t - t ^ 2 / (2 * (1 + t / 3)) := by
    refine nonneg_of_hasDerivAt_nonneg_Ici
      (f := fun y : ℝ => (1 + y) * Real.log (1 + y) - y - y ^ 2 / (2 * (1 + y / 3)))
      (f' := fun y : ℝ => Real.log (1 + y) - (3 * y * (6 + y)) / (2 * (3 + y) ^ 2)) ?_ ?_ ?_ ?_ ht
    · intro y hy
      have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
      have h1 : (1 + y) ≠ 0 := by linarith
      have h3 : (2 * (1 + y / 3)) ≠ 0 := by linarith
      have hc1 : ContinuousAt (fun z : ℝ => (1 + z) * Real.log (1 + z) - z) y :=
        ((continuousAt_const.add continuousAt_id).mul
          ((Real.continuousAt_log h1).comp (continuousAt_const.add continuousAt_id))).sub continuousAt_id
      have hc2 : ContinuousAt (fun z : ℝ => z ^ 2 / (2 * (1 + z / 3))) y :=
        ContinuousAt.div (continuousAt_id.pow 2)
          (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.div_const 3))) h3
      exact (hc1.sub hc2).continuousWithinAt
    · intro y hy0
      have h1 : (1 + y) ≠ 0 := by linarith
      have h3 : (1 + y / 3) ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun z : ℝ => (1 + z) * Real.log (1 + z) - z) (Real.log (1 + y)) y := by
        have h1z : HasDerivAt (fun z : ℝ => 1 + z) (0 + 1) y :=
          (hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)
        have hL : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + y)) y := by
          have h : HasDerivAt (fun z : ℝ => Real.log (1 + z)) ((0 + 1) / (1 + y)) y :=
            h1z.log h1
          convert h using 1; ring
        have hM : HasDerivAt (fun z : ℝ => (1 + z) * Real.log (1 + z))
            ((0 + 1) * Real.log (1 + y) + (1 + y) * (1 / (1 + y))) y := h1z.mul hL
        have hS : HasDerivAt (fun z : ℝ => (1 + z) * Real.log (1 + z) - z)
            ((0 + 1) * Real.log (1 + y) + (1 + y) * (1 / (1 + y)) - 1) y := hM.sub (hasDerivAt_id y)
        convert hS using 1
        field_simp [h1]; ring
      have hd2 : HasDerivAt (fun z : ℝ => z ^ 2 / (2 * (1 + z / 3)))
          ((3 * y * (6 + y)) / (2 * (3 + y) ^ 2)) y := by
        have hnum : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
          have h := hasDerivAt_pow 2 y
          convert h using 1; norm_num
        have hden : HasDerivAt (fun z : ℝ => 2 * (1 + z / 3)) (2 / 3) y := by
          have h13 : HasDerivAt (fun z : ℝ => 1 + z / 3) (0 + 1 / 3) y :=
            (hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_id y).div_const 3)
          have h := (hasDerivAt_const y (2 : ℝ)).mul h13
          convert h using 1; ring
        have hdiv := hnum.div hden (by positivity)
        convert hdiv using 1
        field_simp [h3, show (3 + y) ≠ 0 by linarith]; ring
      exact hd1.sub hd2
    · intro y hy0; exact hG'Nonneg y hy0.le
    · simp
  linarith

/-! ### 4. Lemma 8.1: Freedman's Supermartingale Inequality with Stopping Times -/

/-- **Lemma 8.1 (Freedman's Inequality — Exponential Supermartingale Form)**:
    Let `X : ℕ → Ω → ℝ` be an `ℱ`-adapted supermartingale (`X 0 = 0`, `E[ΔX_k | ℱ_k] ≤ 0`)
    with one-sided upward jumps `ΔX_k ≤ B` (`B > 0`), and conditional variance increments
    `V_k = E[(ΔX_k)² | ℱ_k]`. Then for EVERY `N : ℕ`, `a > 0`, `ν > 0`:
    ```
      P(∃ k ≤ N, X_k ≥ a ∧ ∑_{j < k} V_j ≤ ν) ≤ exp(-a² / (2 (ν + a B / 3))).
    ``` -/
theorem freedman_supermartingale (ℱ : FinFiltration Ω) (N : ℕ)
    (X : ℕ → Ω → ℝ)
    (hX0 : ∀ ω, X 0 ω = 0)
    (hAdapt : ∀ k ≤ N, IsMeasurable ℱ k (X k))
    {B : ℝ} (hB : 0 < B)
    (hJump : ∀ k < N, ∀ ω, X (k + 1) ω - X k ω ≤ B)
    (hSuper : ∀ k < N, ∀ ω, μ.condExp ℱ k (fun ω' => X (k + 1) ω' - X k ω') ω ≤ 0)
    {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) :
    let V : ℕ → Ω → ℝ := fun j => μ.condExp ℱ j (fun ω' => (X (j + 1) ω' - X j ω') ^ 2)
    μ.probOf (fun ω => ∃ k ≤ N, a ≤ X k ω ∧ ∑ j ∈ Finset.range k, V j ω ≤ ν) ≤
      Real.exp (-(a ^ 2 / (2 * (ν + a * B / 3)))) := by
  intro V
  let stopped (k : ℕ) (ω : Ω) : Prop := ∃ j ≤ k, a ≤ X j ω
  have hStopIff : ∀ k ≤ N, ∀ ω₁ ω₂, ℱ.hist k ω₁ = ℱ.hist k ω₂ → (stopped k ω₁ ↔ stopped k ω₂) := by
    intro k hk ω₁ ω₂ hEq
    unfold stopped
    constructor <;> rintro ⟨j, hj, hge⟩ <;> refine ⟨j, hj, ?_⟩
    · have := isMeasurable_mono hj (hAdapt j (le_trans hj hk)) ω₁ ω₂ hEq; linarith
    · have := isMeasurable_mono hj (hAdapt j (le_trans hj hk)) ω₁ ω₂ hEq; linarith
  let dY : ℕ → Ω → ℝ := fun k ω => if stopped k ω then 0 else X (k + 1) ω - X k ω
  let Y : ℕ → Ω → ℝ := fun k ω => ∑ j ∈ Finset.range k, dY j ω
  let W : ℕ → Ω → ℝ := fun k ω => ∑ j ∈ Finset.range k, (if stopped j ω then 0 else V j ω)
  let lam : ℝ := (1 / B) * Real.log (1 + a * B / ν)
  have hLamPos : 0 < lam := by
    have h1 : 1 < 1 + a * B / ν := by linarith [show 0 < a * B / ν by positivity]
    exact mul_pos (one_div_pos.mpr hB) (Real.log_pos h1)
  let psi : ℝ := freedmanPhi (lam * B) * lam ^ 2
  have hPsiEq : psi = (Real.exp (lam * B) - 1 - lam * B) / B ^ 2 := by
    dsimp only [psi, freedmanPhi]
    field_simp [hB.ne', hLamPos.ne']
  let M : ℕ → Ω → ℝ := fun k ω => Real.exp (lam * Y k ω - psi * W k ω)
  have hMMeas : ∀ k ≤ N, IsMeasurable ℱ k (M k) := by
    intro k hk ω₁ ω₂ hEq
    have hYeq : Y k ω₁ = Y k ω₂ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hj1 : j + 1 ≤ k := hjk
      have hHistJ : ℱ.hist j ω₁ = ℱ.hist j ω₂ :=
        isMeasurable_mono hjk.le (fun _ _ h => h) ω₁ ω₂ hEq
      have hSiff := hStopIff j (le_trans hjk.le hk) ω₁ ω₂ hHistJ
      have hXj := isMeasurable_mono hjk.le (hAdapt j (le_trans hjk.le hk)) ω₁ ω₂ hEq
      have hXj1 := isMeasurable_mono hj1 (hAdapt (j + 1) (le_trans hj1 hk)) ω₁ ω₂ hEq
      dsimp only [dY]; simp only [hSiff, hXj, hXj1]
    have hWeq : W k ω₁ = W k ω₂ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hHistJ : ℱ.hist j ω₁ = ℱ.hist j ω₂ :=
        isMeasurable_mono hjk.le (fun _ _ h => h) ω₁ ω₂ hEq
      have hSiff := hStopIff j (le_trans hjk.le hk) ω₁ ω₂ hHistJ
      have hVj : V j ω₁ = V j ω₂ :=
        isMeasurable_mono hjk.le (μ.condExp_isMeasurable ℱ j (fun ω' => (X (j + 1) ω' - X j ω') ^ 2)) ω₁ ω₂ hEq
      simp only [hSiff, hVj]
    dsimp only [M]; rw [hYeq, hWeq]
  have hStep : ∀ k < N, μ.expect (M (k + 1)) ≤ μ.expect (M k) := by
    intro k hk
    have hMk1 : ∀ ω, M (k + 1) ω =
        (M k ω * Real.exp (-psi * (if stopped k ω then 0 else V k ω))) *
        Real.exp (lam * dY k ω) := by
      intro ω
      dsimp only [M, Y, W]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hMeasPre : IsMeasurable ℱ k (fun ω => M k ω * Real.exp (-psi * (if stopped k ω then 0 else V k ω))) := by
      intro ω₁ ω₂ hEq
      dsimp only
      have h1 := hMMeas k hk.le ω₁ ω₂ hEq
      have hSiff := hStopIff k hk.le ω₁ ω₂ hEq
      have hV : V k ω₁ = V k ω₂ := μ.condExp_isMeasurable ℱ k (fun ω' => (X (k + 1) ω' - X k ω') ^ 2) ω₁ ω₂ hEq
      simp only [h1, hSiff, hV]
    have hCondBound : ∀ ω,
        μ.condExp ℱ k (fun ω' => Real.exp (lam * dY k ω')) ω ≤
        Real.exp (psi * (if stopped k ω then 0 else V k ω)) := by
      intro ω
      by_cases hF0 : μ.fiberProb ℱ k ω = 0
      · unfold condExp; rw [if_pos hF0]; exact (Real.exp_pos _).le
      · have hPt : ∀ ω', Real.exp (lam * dY k ω') ≤ 1 + lam * dY k ω' + psi * (dY k ω') ^ 2 := by
          intro ω'
          have hLe : lam * dY k ω' ≤ lam * B := by
            apply mul_le_mul_of_nonneg_left _ hLamPos.le
            dsimp only [dY]; split_ifs
            · exact hB.le
            · exact hJump k hk ω'
          have hE := exp_le_one_add_add_freedmanPhi_mul_sq (mul_pos hLamPos hB) hLe
          have hEq : freedmanPhi (lam * B) * (lam * dY k ω') ^ 2 = psi * (dY k ω') ^ 2 := by
            dsimp only [psi]; ring
          linarith
        have hC1 := μ.condExp_mono ℱ k hPt ω
        rw [μ.condExp_add, μ.condExp_add, μ.condExp_const ℱ k 1 ω hF0,
            μ.condExp_const_mul, μ.condExp_const_mul] at hC1
        have hIndMeas : IsMeasurable ℱ k (fun ω' => if stopped k ω' then (0 : ℝ) else 1) := by
          intro ω₁ ω₂ hEq; simp only [hStopIff k hk.le ω₁ ω₂ hEq]
        have hdY_eq : dY k =
            fun ω' => (if stopped k ω' then (0 : ℝ) else 1) * (X (k + 1) ω' - X k ω') := by
          ext ω'; dsimp only [dY]; split_ifs <;> ring
        have hdY_sq_eq : (fun ω' => (dY k ω') ^ 2) =
            fun ω' => (if stopped k ω' then (0 : ℝ) else 1) * (X (k + 1) ω' - X k ω') ^ 2 := by
          ext ω'; dsimp only [dY]; split_ifs <;> ring
        have hCdY : μ.condExp ℱ k (dY k) ω ≤ 0 := by
          rw [hdY_eq, μ.condExp_mul_of_measurable ℱ k hIndMeas]
          split_ifs
          · simp
          · rw [one_mul]; exact hSuper k hk ω
        have hCdYsq : μ.condExp ℱ k (fun ω' => (dY k ω') ^ 2) ω =
            if stopped k ω then 0 else V k ω := by
          rw [hdY_sq_eq, μ.condExp_mul_of_measurable ℱ k hIndMeas]
          split_ifs <;> simp [V]
        have h1Add : 1 + lam * μ.condExp ℱ k (dY k) ω + psi * μ.condExp ℱ k (fun ω' => (dY k ω') ^ 2) ω ≤
            1 + psi * (if stopped k ω then 0 else V k ω) := by
          rw [hCdYsq]
          nlinarith [hLamPos, hCdY]
        have hExpLe : 1 + psi * (if stopped k ω then 0 else V k ω) ≤
            Real.exp (psi * (if stopped k ω then 0 else V k ω)) := by
          linarith [Real.add_one_le_exp (psi * (if stopped k ω then 0 else V k ω))]
        linarith
    have hExpEq : μ.expect (M (k + 1)) =
        μ.expect (fun ω => (M k ω * Real.exp (-psi * (if stopped k ω then 0 else V k ω))) *
          μ.condExp ℱ k (fun ω' => Real.exp (lam * dY k ω')) ω) := by
      rw [show M (k + 1) = _ from funext hMk1]
      exact (μ.expect_mul_condExp ℱ k hMeasPre _).symm
    rw [hExpEq]
    apply μ.expect_mono
    intro ω
    have hPrePos : 0 ≤ M k ω * Real.exp (-psi * (if stopped k ω then 0 else V k ω)) := by
      dsimp only [M]; positivity
    calc (M k ω * Real.exp (-psi * (if stopped k ω then 0 else V k ω))) *
          μ.condExp ℱ k (fun ω' => Real.exp (lam * dY k ω')) ω
        ≤ (M k ω * Real.exp (-psi * (if stopped k ω then 0 else V k ω))) *
          Real.exp (psi * (if stopped k ω then 0 else V k ω)) :=
          mul_le_mul_of_nonneg_left (hCondBound ω) hPrePos
      _ = M k ω := by
          rw [mul_assoc, ← Real.exp_add]; split_ifs <;> simp
  have hMN : μ.expect (M N) ≤ 1 := by
    have hInd : ∀ k ≤ N, μ.expect (M k) ≤ 1 := by
      intro k hk
      induction k with
      | zero =>
        have hM0 : M 0 = fun _ => 1 := by ext ω; simp [M, Y, W]
        rw [hM0, μ.expect_const]
      | succ k ih =>
        exact le_trans (hStep k hk) (ih (Nat.le_of_succ_le hk))
    exact hInd N le_rfl
  have hPsiNonneg : 0 ≤ psi := by
    dsimp only [psi, freedmanPhi]
    have h1 : 0 ≤ Real.exp (lam * B) - 1 - lam * B := by linarith [Real.add_one_le_exp (lam * B)]
    positivity
  have hEventImp : ∀ ω, (∃ k ≤ N, a ≤ X k ω ∧ ∑ j ∈ Finset.range k, V j ω ≤ ν) →
      Real.exp (lam * a - psi * ν) ≤ M N ω := by
    intro ω ⟨k, hkN, hXk, hVk⟩
    have hExists : ∃ j, j ≤ N ∧ a ≤ X j ω := ⟨k, hkN, hXk⟩
    let kStar := Nat.find hExists
    have hkStarSpec : kStar ≤ N ∧ a ≤ X kStar ω := Nat.find_spec hExists
    have hkStarLe : kStar ≤ k := Nat.find_min' hExists ⟨hkN, hXk⟩
    have hNotStop : ∀ j < kStar, ¬ stopped j ω := by
      intro j hj ⟨i, hij, hXi⟩
      exact Nat.find_min hExists (lt_of_le_of_lt hij hj) ⟨le_trans (le_trans hij hj.le) hkStarSpec.1, hXi⟩
    have hIsStop : ∀ j, kStar ≤ j → stopped j ω := fun j hj => ⟨kStar, hj, hkStarSpec.2⟩
    have hYN : Y N ω = X kStar ω := by
      have hSplit : Y N ω = Y kStar ω + ∑ j ∈ Finset.Ico kStar N, dY j ω := by
        dsimp only [Y]
        rw [← Finset.sum_range_add_sum_Ico _ hkStarSpec.1]
      have hTail0 : ∑ j ∈ Finset.Ico kStar N, dY j ω = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        dsimp only [dY]
        rw [if_pos (hIsStop j (Finset.mem_Ico.mp hj).1)]
      have hHead : Y kStar ω = X kStar ω - X 0 ω := by
        have hEq : Y kStar ω = ∑ j ∈ Finset.range kStar, (X (j + 1) ω - X j ω) := by
          apply Finset.sum_congr rfl
          intro j hj
          dsimp only [dY]
          rw [if_neg (hNotStop j (Finset.mem_range.mp hj))]
        rw [hEq, Finset.sum_range_sub (fun j => X j ω) kStar]
      rw [hSplit, hTail0, add_zero, hHead, hX0 ω, sub_zero]
    have hWN : W N ω ≤ ν := by
      have hSplit : W N ω = W kStar ω + ∑ j ∈ Finset.Ico kStar N, (if stopped j ω then 0 else V j ω) := by
        dsimp only [W]
        rw [← Finset.sum_range_add_sum_Ico _ hkStarSpec.1]
      have hTail0 : ∑ j ∈ Finset.Ico kStar N, (if stopped j ω then 0 else V j ω) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [if_pos (hIsStop j (Finset.mem_Ico.mp hj).1)]
      have hHead : W kStar ω = ∑ j ∈ Finset.range kStar, V j ω := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_neg (hNotStop j (Finset.mem_range.mp hj))]
      have hSub : ∑ j ∈ Finset.range kStar, V j ω ≤ ∑ j ∈ Finset.range k, V j ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkStarLe)
          (fun j _ _ => μ.condExp_nonneg ℱ j (fun _ => sq_nonneg _) ω)
      linarith
    dsimp only [M]
    apply Real.exp_le_exp.mpr
    nlinarith [hkStarSpec.2, hYN, hWN, hLamPos, hPsiNonneg]
  have hMarkov : μ.probOf (fun ω => ∃ k ≤ N, a ≤ X k ω ∧ ∑ j ∈ Finset.range k, V j ω ≤ ν) ≤
      Real.exp (-(lam * a - psi * ν)) := by
    calc μ.probOf (fun ω => ∃ k ≤ N, a ≤ X k ω ∧ ∑ j ∈ Finset.range k, V j ω ≤ ν)
        ≤ μ.probOf (fun ω => Real.exp (lam * a - psi * ν) ≤ M N ω) := μ.probOf_mono hEventImp
      _ ≤ μ.expect (M N) / Real.exp (lam * a - psi * ν) :=
          μ.markov_ineq (fun ω => (Real.exp_pos _).le) (Real.exp_pos _)
      _ ≤ 1 / Real.exp (lam * a - psi * ν) :=
          div_le_div_of_nonneg_right hMN (Real.exp_pos _).le
      _ = Real.exp (-(lam * a - psi * ν)) := by rw [one_div, Real.exp_neg]
  set t := a * B / ν
  have htPos : 0 < t := by positivity
  have hLamB : lam * B = Real.log (1 + t) := by
    dsimp only [lam, t]; field_simp [hB.ne']
  have hExpLamB : Real.exp (lam * B) = 1 + t := by
    rw [hLamB, Real.exp_log (by linarith)]
  have hExponent : lam * a - psi * ν = (ν / B ^ 2) * ((1 + t) * Real.log (1 + t) - t) := by
    rw [hPsiEq, hExpLamB, hLamB]
    have hLamA : lam * a = (ν / B ^ 2) * (t * Real.log (1 + t)) := by
      dsimp only [lam, t]; field_simp [hB.ne', hν.ne']
    rw [hLamA]
    ring
  have hRate := freedman_rate_func_ge htPos.le
  have hLower : a ^ 2 / (2 * (ν + a * B / 3)) ≤ lam * a - psi * ν := by
    rw [hExponent]
    have hTarget : a ^ 2 / (2 * (ν + a * B / 3)) = (ν / B ^ 2) * (t ^ 2 / (2 * (1 + t / 3))) := by
      dsimp only [t]
      field_simp [hB.ne', hν.ne', show (ν + a * B / 3) ≠ 0 by positivity, show (1 + a * B / ν / 3) ≠ 0 by positivity]
    rw [hTarget]
    exact mul_le_mul_of_nonneg_left hRate (by positivity)
  calc μ.probOf (fun ω => ∃ k ≤ N, a ≤ X k ω ∧ ∑ j ∈ Finset.range k, V j ω ≤ ν)
      ≤ Real.exp (-(lam * a - psi * ν)) := hMarkov
    _ ≤ Real.exp (-(a ^ 2 / (2 * (ν + a * B / 3)))) := Real.exp_le_exp.mpr (by linarith)

/-- **Bennett Exponential Supermartingale Tail** (for nonnegative adapted increments `0 ≤ ΔX_k ≤ B`
    with cumulative conditional mean `∑ E[ΔX_k | ℱ_k] ≤ μ₀`, used in Lemmas 4.5 and 4.6):
    for any `L₀ > μ₀ > 0` and `B > 0`,
    ```
      P(X_N ≥ L₀ ∧ ∑_{k < N} E[ΔX_k | ℱ_k] ≤ μ₀) ≤ exp((L₀ / B) * (1 - log(L₀ / μ₀))).
    ``` -/
theorem bennett_nonneg_supermartingale (ℱ : FinFiltration Ω) (N : ℕ)
    (X : ℕ → Ω → ℝ)
    (hX0 : ∀ ω, X 0 ω = 0)
    (hAdapt : ∀ k ≤ N, IsMeasurable ℱ k (X k))
    {B : ℝ} (hB : 0 < B)
    (hInc0 : ∀ k < N, ∀ ω, 0 ≤ X (k + 1) ω - X k ω)
    (hIncB : ∀ k < N, ∀ ω, X (k + 1) ω - X k ω ≤ B)
    {μ₀ L₀ : ℝ} (hμ : 0 < μ₀) (hL : μ₀ < L₀) :
    let m : ℕ → Ω → ℝ := fun k => μ.condExp ℱ k (fun ω' => X (k + 1) ω' - X k ω')
    μ.probOf (fun ω => L₀ ≤ X N ω ∧ ∑ k ∈ Finset.range N, m k ω ≤ μ₀) ≤
      Real.exp ((L₀ / B) * (1 - Real.log (L₀ / μ₀))) := by
  intro m
  let lam : ℝ := (1 / B) * Real.log (L₀ / μ₀)
  have hRatio : 1 < L₀ / μ₀ := (one_lt_div hμ).mpr hL
  have hLamPos : 0 < lam := mul_pos (one_div_pos.mpr hB) (Real.log_pos hRatio)
  let c : ℝ := (Real.exp (lam * B) - 1) / B
  have hcEq : c = (L₀ / μ₀ - 1) / B := by
    dsimp only [c, lam]
    have hLB : (1 / B) * Real.log (L₀ / μ₀) * B = Real.log (L₀ / μ₀) := by field_simp [hB.ne']
    rw [hLB, Real.exp_log (lt_trans zero_lt_one hRatio)]
  have hcNN : 0 ≤ c := by
    rw [hcEq]
    have hPos : 0 ≤ L₀ / μ₀ - 1 := by linarith
    exact div_nonneg hPos hB.le
  let M : ℕ → Ω → ℝ := fun k ω =>
    Real.exp (lam * X k ω - c * ∑ j ∈ Finset.range k, m j ω)
  have hMMeas : ∀ k ≤ N, IsMeasurable ℱ k (M k) := by
    intro k hk ω₁ ω₂ hEq
    have hX := hAdapt k hk ω₁ ω₂ hEq
    have hS : ∑ j ∈ Finset.range k, m j ω₁ = ∑ j ∈ Finset.range k, m j ω₂ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjm : j < k := Finset.mem_range.mp hj
      exact isMeasurable_mono hjm.le (μ.condExp_isMeasurable ℱ j (fun ω' => X (j + 1) ω' - X j ω')) ω₁ ω₂ hEq
    dsimp only [M]; rw [hX, hS]
  have hConvexExp : ∀ x : ℝ, 0 ≤ x → x ≤ B → Real.exp (lam * x) ≤ 1 + c * x := by
    intro x hx0 hxB
    let t := x / B
    have ht0 : 0 ≤ t := div_nonneg hx0 hB.le
    have ht1 : t ≤ 1 := (div_le_one hB).mpr hxB
    have hConv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (lam * B))
      (sub_nonneg.mpr ht1) ht0 (by ring)
    have hArg : (1 - t) • (0 : ℝ) + t • (lam * B) = lam * x := by
      simp only [smul_eq_mul, mul_zero, zero_add]; dsimp only [t]; field_simp [hB.ne']
    rw [hArg, Real.exp_zero] at hConv
    simp only [smul_eq_mul, mul_one] at hConv
    have hRHS : (1 - t) + t * Real.exp (lam * B) = 1 + c * x := by
      dsimp only [t, c]; field_simp [hB.ne']; ring
    linarith
  have hStep : ∀ k < N, μ.expect (M (k + 1)) ≤ μ.expect (M k) := by
    intro k hk
    have hMk1 : ∀ ω, M (k + 1) ω =
        (M k ω * Real.exp (-c * m k ω)) * Real.exp (lam * (X (k + 1) ω - X k ω)) := by
      intro ω
      dsimp only [M]
      rw [Finset.sum_range_succ, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hMeasPre : IsMeasurable ℱ k (fun ω => M k ω * Real.exp (-c * m k ω)) := by
      intro ω₁ ω₂ hEq
      dsimp only
      have h1 := hMMeas k hk.le ω₁ ω₂ hEq
      have h2 : m k ω₁ = m k ω₂ := μ.condExp_isMeasurable ℱ k (fun ω' => X (k + 1) ω' - X k ω') ω₁ ω₂ hEq
      rw [h1, h2]
    have hCond : ∀ ω,
        μ.condExp ℱ k (fun ω' => Real.exp (lam * (X (k + 1) ω' - X k ω'))) ω ≤
        Real.exp (c * m k ω) := by
      intro ω
      by_cases hF0 : μ.fiberProb ℱ k ω = 0
      · unfold condExp; rw [if_pos hF0]; exact (Real.exp_pos _).le
      · have hC := μ.condExp_mono ℱ k (fun ω' => hConvexExp _ (hInc0 k hk ω') (hIncB k hk ω')) ω
        rw [μ.condExp_add, μ.condExp_const ℱ k 1 ω hF0, μ.condExp_const_mul] at hC
        have hE : 1 + c * m k ω ≤ Real.exp (c * m k ω) := by linarith [Real.add_one_le_exp (c * m k ω)]
        exact le_trans hC hE
    rw [show M (k + 1) = _ from funext hMk1, ← μ.expect_mul_condExp ℱ k hMeasPre]
    apply μ.expect_mono
    intro ω
    have hPreNN : 0 ≤ M k ω * Real.exp (-c * m k ω) := by dsimp only [M]; positivity
    calc (M k ω * Real.exp (-c * m k ω)) *
          μ.condExp ℱ k (fun ω' => Real.exp (lam * (X (k + 1) ω' - X k ω'))) ω
        ≤ (M k ω * Real.exp (-c * m k ω)) * Real.exp (c * m k ω) :=
          mul_le_mul_of_nonneg_left (hCond ω) hPreNN
      _ = M k ω := by rw [mul_assoc, ← Real.exp_add]; simp
  have hMN : μ.expect (M N) ≤ 1 := by
    have hInd : ∀ k ≤ N, μ.expect (M k) ≤ 1 := by
      intro k hk
      induction k with
      | zero =>
        have hM0 : M 0 = fun _ => 1 := by ext ω; simp [M, hX0 ω]
        rw [hM0, μ.expect_const]
      | succ k ih => exact le_trans (hStep k hk) (ih (Nat.le_of_succ_le hk))
    exact hInd N le_rfl
  have hImp : ∀ ω, (L₀ ≤ X N ω ∧ ∑ k ∈ Finset.range N, m k ω ≤ μ₀) →
      Real.exp (lam * L₀ - c * μ₀) ≤ M N ω := by
    intro ω ⟨h1, h2⟩
    dsimp only [M]
    exact Real.exp_le_exp.mpr (by nlinarith [hLamPos, hcNN])
  calc μ.probOf (fun ω => L₀ ≤ X N ω ∧ ∑ k ∈ Finset.range N, m k ω ≤ μ₀)
      ≤ μ.probOf (fun ω => Real.exp (lam * L₀ - c * μ₀) ≤ M N ω) := μ.probOf_mono hImp
    _ ≤ μ.expect (M N) / Real.exp (lam * L₀ - c * μ₀) :=
        μ.markov_ineq (fun ω => (Real.exp_pos _).le) (Real.exp_pos _)
    _ ≤ 1 / Real.exp (lam * L₀ - c * μ₀) :=
        div_le_div_of_nonneg_right hMN (Real.exp_pos _).le
    _ = Real.exp (-(lam * L₀ - c * μ₀)) := by rw [one_div, Real.exp_neg]
    _ ≤ Real.exp ((L₀ / B) * (1 - Real.log (L₀ / μ₀))) := by
        apply Real.exp_le_exp.mpr
        rw [hcEq]
        have hId : -(lam * L₀ - (L₀ / μ₀ - 1) / B * μ₀) =
            (L₀ / B) * (1 - Real.log (L₀ / μ₀)) - μ₀ / B := by
          dsimp only [lam]; field_simp [hB.ne', hμ.ne']; ring
        have hPos : 0 ≤ μ₀ / B := div_nonneg hμ.le hB.le
        linarith

end FinProbSpace

end NoThreeInLine.Prob
