import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Exact Discrete Blaschke–Petkantschin Positive-Semidefinite Identity (Section 7.2)

Formalizes the zero-approximation-error discrete positive-semidefinite identity powering
the stage-wise `2^D`-state `L²` character energy trend in Section 7.2 of the manuscript:

For any finite point set `P`, finite family of lines `Lines` with nonnegative weights `w L ≥ 0`,
real scalar function `F : P → ℝ`, and unit-modulus character `χ : P → ℂ` (`‖χ z‖ = 1`),
```
  ∑ z₂ ∈ P, ∑ z₃ ∈ P, F z₂ * F z₃ * (χ z₃ * star (χ z₂)).re * (∑ L ∈ Lines with z₂ ∈ L ∧ z₃ ∈ L ∧ z₂ ≠ z₃, w L)
    = ∑ L ∈ Lines, w L * ‖∑ z ∈ P with z ∈ L, (F z : ℂ) * χ z‖²
      - ∑ z ∈ P, (F z)² * (∑ L ∈ Lines with z ∈ L, w L)
    ≥ - ∑ z ∈ P, (F z)² * (∑ L ∈ Lines with z ∈ L, w L).
```
-/

namespace NoThreeInLine.DEM

open scoped BigOperators

lemma complex_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

/-- Expanding the squared norm `‖∑_{z ∈ S} (F z : ℂ) * χ z‖²` into off-diagonal real parts
    plus the diagonal `∑_{z ∈ S} (F z)²` when `‖χ z‖ = 1` for all `z ∈ S`. -/
theorem normSq_weighted_char_sum {α : Type*} [DecidableEq α]
    (S : Finset α) (F : α → ℝ) (χ : α → ℂ)
    (hUnit : ∀ z ∈ S, Complex.normSq (χ z) = 1) :
    Complex.normSq (∑ z ∈ S, (F z : ℂ) * χ z) =
      (∑ z₂ ∈ S, ∑ z₃ ∈ S, if z₂ = z₃ then 0 else F z₂ * F z₃ * (χ z₃ * starRingEnd ℂ (χ z₂)).re) +
      ∑ z ∈ S, (F z) ^ 2 := by
  have hRe : Complex.normSq (∑ z ∈ S, (F z : ℂ) * χ z) =
      ((∑ z₃ ∈ S, (F z₃ : ℂ) * χ z₃) * starRingEnd ℂ (∑ z₂ ∈ S, (F z₂ : ℂ) * χ z₂)).re := by
    rw [Complex.mul_conj]
    simp [Complex.ofReal_re]
  rw [hRe, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, complex_re_sum]
  rw [Finset.sum_comm]
  have hSplit :
      (∑ z₂ ∈ S, ∑ z₃ ∈ S, (((F z₃ : ℂ) * χ z₃) * starRingEnd ℂ ((F z₂ : ℂ) * χ z₂)).re) =
      (∑ z₂ ∈ S, ∑ z₃ ∈ S,
        if z₂ = z₃ then (F z₂) ^ 2 else F z₂ * F z₃ * (χ z₃ * starRingEnd ℂ (χ z₂)).re) := by
    refine Finset.sum_congr rfl fun z₂ hz₂ => Finset.sum_congr rfl fun z₃ hz₃ => ?_
    have hTerm : (((F z₃ : ℂ) * χ z₃) * starRingEnd ℂ ((F z₂ : ℂ) * χ z₂)).re =
        F z₂ * F z₃ * (χ z₃ * starRingEnd ℂ (χ z₂)).re := by
      rw [map_mul, Complex.conj_ofReal]
      have hMul : (F z₃ : ℂ) * χ z₃ * ((F z₂ : ℂ) * starRingEnd ℂ (χ z₂)) =
          ((F z₂ * F z₃ : ℝ) : ℂ) * (χ z₃ * starRingEnd ℂ (χ z₂)) := by
        push_cast; ring
      rw [hMul, Complex.re_ofReal_mul]
    rw [hTerm]
    by_cases hEq : z₂ = z₃
    · subst hEq
      simp only [↓reduceIte, Complex.mul_conj, Complex.ofReal_re, hUnit z₂ hz₂]
      ring
    · simp only [hEq, ↓reduceIte]
  rw [hSplit]
  have hAdd :
      (∑ z₂ ∈ S, ∑ z₃ ∈ S,
        if z₂ = z₃ then (F z₂) ^ 2 else F z₂ * F z₃ * (χ z₃ * starRingEnd ℂ (χ z₂)).re) =
      (∑ z₂ ∈ S, ∑ z₃ ∈ S, if z₂ = z₃ then 0 else F z₂ * F z₃ * (χ z₃ * starRingEnd ℂ (χ z₂)).re) +
      (∑ z₂ ∈ S, ∑ z₃ ∈ S, if z₂ = z₃ then (F z₂) ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z₃ _ => ?_
    split_ifs <;> ring
  rw [hAdd]
  congr 1
  refine Finset.sum_congr rfl fun z₂ hz₂ => ?_
  rw [Finset.sum_ite_eq S z₂ (fun _ => (F z₂) ^ 2)]
  simp [hz₂]

/-- **Exact Discrete Blaschke–Petkantschin Identity & Positive-Semidefinite Lower Bound**:
    Summing over all lines `L ∈ Lines` with weights `w L ≥ 0` expresses the exact off-diagonal
    bilinear form `∑_{z₂ ≠ z₃} F(z₂) F(z₃) Re(χ(z₃) χ̄(z₂)) ∑_{L ∋ z₂, z₃} w(L)` as a
    nonnegative sum of squared line-character norms minus the exact diagonal term! -/
theorem discrete_blaschke_petkantschin_identity {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (Lines : Finset β) (inc : α → β → Prop) [∀ z L, Decidable (inc z L)]
    (w : β → ℝ) (F : α → ℝ) (χ : α → ℂ)
    (hUnit : ∀ z ∈ P, Complex.normSq (χ z) = 1) :
    (∑ z₂ ∈ P, ∑ z₃ ∈ P,
      if z₂ = z₃ then 0
      else F z₂ * F z₃ * (χ z₃ * starRingEnd ℂ (χ z₂)).re *
        ∑ L ∈ Lines, if inc z₂ L ∧ inc z₃ L then w L else 0) =
    (∑ L ∈ Lines, w L * Complex.normSq (∑ z ∈ P.filter (fun z => inc z L), (F z : ℂ) * χ z)) -
    (∑ z ∈ P, (F z) ^ 2 * ∑ L ∈ Lines, if inc z L then w L else 0) := by
  have hLine : ∀ L ∈ Lines,
      w L * Complex.normSq (∑ z ∈ P.filter (fun z => inc z L), (F z : ℂ) * χ z) =
      (∑ z₂ ∈ P, ∑ z₃ ∈ P,
        if z₂ = z₃ then 0
        else if inc z₂ L ∧ inc z₃ L then
          F z₂ * F z₃ * (χ z₃ * starRingEnd ℂ (χ z₂)).re * w L
        else 0) +
      (∑ z ∈ P, if inc z L then (F z) ^ 2 * w L else 0) := by
    intro L _
    rw [normSq_weighted_char_sum _ F χ (fun z hz => hUnit z (Finset.mem_filter.mp hz).1), mul_add]
    congr 1
    · rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      by_cases h2 : inc z₂ L
      · simp only [h2, ↓reduceIte, true_and]
        refine Finset.sum_congr rfl fun z₃ _ => ?_
        split_ifs <;> ring
      · simp only [h2, ↓reduceIte, false_and]
        symm
        apply Finset.sum_eq_zero
        intro z₃ _
        split_ifs <;> rfl
    · rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
  rw [Finset.sum_congr rfl hLine, Finset.sum_add_distrib]
  -- Swap sum over L inside both terms
  have hSwap1 :
      (∑ L ∈ Lines, ∑ z₂ ∈ P, ∑ z₃ ∈ P,
        if z₂ = z₃ then 0
        else if inc z₂ L ∧ inc z₃ L then
          F z₂ * F z₃ * (χ z₃ * starRingEnd ℂ (χ z₂)).re * w L
        else 0) =
      (∑ z₂ ∈ P, ∑ z₃ ∈ P,
        if z₂ = z₃ then 0
        else F z₂ * F z₃ * (χ z₃ * starRingEnd ℂ (χ z₂)).re *
          ∑ L ∈ Lines, if inc z₂ L ∧ inc z₃ L then w L else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₃ _ => ?_
    by_cases hEq : z₂ = z₃
    · simp [hEq]
    · simp only [hEq, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      split_ifs <;> ring
  have hSwap2 :
      (∑ L ∈ Lines, ∑ z ∈ P, if inc z L then (F z) ^ 2 * w L else 0) =
      (∑ z ∈ P, (F z) ^ 2 * ∑ L ∈ Lines, if inc z L then w L else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    split_ifs <;> ring
  rw [hSwap1, hSwap2]
  ring

/-- Immediate positive-semidefinite lower bound: when `w L ≥ 0` for all `L ∈ Lines`,
    the exact off-diagonal bilinear form is bounded below by the negative diagonal sum! -/
theorem discrete_blaschke_petkantschin_ge {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (Lines : Finset β) (inc : α → β → Prop) [∀ z L, Decidable (inc z L)]
    (w : β → ℝ) (F : α → ℝ) (χ : α → ℂ)
    (hw : ∀ L ∈ Lines, 0 ≤ w L)
    (hUnit : ∀ z ∈ P, Complex.normSq (χ z) = 1) :
    -(∑ z ∈ P, (F z) ^ 2 * ∑ L ∈ Lines, if inc z L then w L else 0) ≤
    ∑ z₂ ∈ P, ∑ z₃ ∈ P,
      if z₂ = z₃ then 0
      else F z₂ * F z₃ * (χ z₃ * starRingEnd ℂ (χ z₂)).re *
        ∑ L ∈ Lines, if inc z₂ L ∧ inc z₃ L then w L else 0 := by
  rw [discrete_blaschke_petkantschin_identity P Lines inc w F χ hUnit]
  have hNN : 0 ≤ ∑ L ∈ Lines,
      w L * Complex.normSq (∑ z ∈ P.filter (fun z => inc z L), (F z : ℂ) * χ z) :=
    Finset.sum_nonneg fun L hL => mul_nonneg (hw L hL) (Complex.normSq_nonneg _)
  linarith

end NoThreeInLine.DEM
