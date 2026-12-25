import NoThreeInLine.Closure.ConcreteStkDevLateSpec

namespace NoThreeInLine.Closure

/-- Repeating any coordinate whose weight belongs to [0,1] only decreases the product. -/
lemma stkDev_prod_le_image {α β : Type} [DecidableEq β]
    (s : Finset α) (f : α → β) (p : β → ℝ) (hp : ∀ b, 0 ≤ p b) (hp' : ∀ b, p b ≤ 1) :
    (∏ i ∈ s, p (f i)) ≤ ∏ b ∈ s.image f, p b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.image_insert]
    by_cases h : f i ∈ s.image f
    · rw [Finset.insert_eq_of_mem h]
      exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => hp _) (hp' _)).trans ih
    · rw [Finset.prod_insert h]
      exact mul_le_mul_of_nonneg_left ih (hp _)

/-- A common halving estimate for the boundary join in both directions. -/
lemma stkDev_join_rescale {b c l v : ℝ} (hv : 0 < v)
    (h : 128 * b / c * l ≤ v) : (2 * b / c * l) / v ≤ 1 / 64 := by
  rw [div_le_iff₀ hv]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1/64))

end NoThreeInLine.Closure
