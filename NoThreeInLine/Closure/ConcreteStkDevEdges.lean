import NoThreeInLine.Closure.ConcreteStkDevParent

namespace NoThreeInLine.Closure

open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process
open NoThreeInLine.Analytic NoThreeInLine.DEM
open scoped BigOperators
attribute [local implicit_reducible] StkResIdx.pathLen stkResParentIdx
set_option maxHeartbeats 1450000
set_option maxRecDepth 131072
variable {n M R m d a b : ℕ}

/-- Changing the presentation of a filtered family and its edges preserves the partial sum. -/
lemma stkDev_edges_sum {α β : Type*} [DecidableEq β] (p : β → ℝ) (A : Finset β)
    {s t : Finset α} {f g : α → Finset β} (h : s = t) (he : ∀ x ∈ s, f x = g x) :
    (∑ x ∈ s.filter (fun x => A ⊆ f x), ∏ i ∈ f x \ A, p i) =
      ∑ x ∈ t.filter (fun x => A ⊆ g x), ∏ i ∈ g x \ A, p i := by
  subst t
  have ht : s.filter (fun x => A ⊆ f x) = s.filter (fun x => A ⊆ g x) :=
    Finset.filter_congr (fun x hx => by rw [he x hx])
  refine Finset.sum_congr ht fun x hx => ?_
  rw [he x (Finset.mem_filter.mp hx).1]

lemma stkDev_active_image {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (p : β → Prop) :
    (∀ u ∈ s.image f, p u) ↔ ∀ j ∈ s, p (f j) := by
  constructor
  · exact fun h j hj => h _ (Finset.mem_image_of_mem f hj)
  · intro h u hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
    exact h j hj

lemma stkDev_promote_bound {w v c d x y z : ℝ}
    (hw : 0 ≤ w) (ha : x ≤ w*y) (hb : y ≤ c*z*v) (hc : w*v ≤ d)
    (h0 : 0 ≤ c) (hz : 0 ≤ z) :
    x ≤ c*z*d := by
  refine ha.trans ((mul_le_mul_of_nonneg_left hb hw).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc (mul_nonneg h0 hz)

end NoThreeInLine.Closure
