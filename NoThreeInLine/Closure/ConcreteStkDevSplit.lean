import NoThreeInLine.Closure.ConcreteStkDevMixed

namespace NoThreeInLine.Closure

open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process
open NoThreeInLine.Analytic NoThreeInLine.DEM
open scoped BigOperators
attribute [local implicit_reducible] StkResIdx.pathLen stkResParentIdx
set_option maxHeartbeats 1450000
set_option maxRecDepth 131072
variable {n M R m d a b : ℕ}

attribute [local implicit_reducible] stkResPrefix

abbrev StkDevNew (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk) (a : ℕ) :=
  {j : Fin r.pathLen // j ∈ stkResPNew r a}

variable (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk) (h : 1 ≤ r.len.1)

def stkDevPre (j : Fin (stkResPrefix r h).pathLen) : Fin r.pathLen :=
  ⟨j.val, by have hj : j.val < r.len.1 - 1 + 1 := j.isLt; unfold StkResIdx.pathLen; omega⟩

def stkDevLast (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk) : Fin r.pathLen :=
  ⟨r.len.1, Nat.lt_succ_self _⟩

lemma stkDev_old_pre (j : Fin (stkResPrefix r h).pathLen) :
    j ∈ stkResPOld (stkResPrefix r h) a ↔ stkDevPre r h j ∈ stkResPOld r a := by
  simp only [stkResPOld,Finset.mem_filter,Finset.mem_univ,true_and]
  <;> exact Iff.rfl

lemma stkDev_old_tail (y : Fin n × Fin n) (j : Fin (stkResTail1 r h y).pathLen) :
    j ∈ stkResPOld (stkResTail1 r h y) a ↔ stkDevLast r ∈ stkResPOld r a := by
  have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst j
  simp only [stkResPOld,Finset.mem_filter,Finset.mem_univ,true_and]
  <;> exact Iff.rfl

lemma stkDev_new_pre (j : Fin (stkResPrefix r h).pathLen) :
    j ∈ stkResPNew (stkResPrefix r h) a ↔ stkDevPre r h j ∈ stkResPNew r a := by
  simp only [stkResPNew,Finset.mem_filter,Finset.mem_univ,true_and,stkDev_old_pre]
  <;> exact Iff.rfl

lemma stkDev_new_tail (y : Fin n × Fin n) (j : Fin (stkResTail1 r h y).pathLen) :
    j ∈ stkResPNew (stkResTail1 r h y) a ↔ stkDevLast r ∈ stkResPNew r a := by
  simp only [stkResPNew,Finset.mem_filter,Finset.mem_univ,true_and,stkDev_old_tail]
  <;> exact Iff.rfl

lemma stkDev_frozen_tail (y : Fin n × Fin n) (hf : StkDevFrozen r a b) :
    StkDevFrozen (stkResTail1 r h y) a b := by
  intro j hj
  have hj0 : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst j
  exact hf (stkDevLast r) ((stkDev_old_tail r h y _).mp hj)

def stkDevPreNew (j : StkDevNew (stkResPrefix r h) a) : StkDevNew r a :=
  ⟨stkDevPre r h j.val,(stkDev_new_pre r h j.val).mp j.property⟩

def stkDevTailNew (j : StkDevNew (stkResTail1 r h r.root) a) : StkDevNew r a :=
  ⟨stkDevLast r,(stkDev_new_tail r h r.root j.val).mp j.property⟩

private lemma stkDevPre_ne (j : StkDevNew (stkResPrefix r h) a) :
    (stkDevPreNew r h j).val ≠ stkDevLast r := by
  intro e
  have ej : j.val.val = r.len.val := congrArg Fin.val e
  have hj : j.val.val < r.len.val - 1 + 1 := j.val.isLt
  omega

/-- New slots are partitioned by the prefix and last triple, including the
case when there are no new slots in one of the two pieces. -/
noncomputable def stkDevSplit (a : ℕ) :
    (StkDevNew (stkResPrefix r h) a ⊕ StkDevNew (stkResTail1 r h r.root) a) ≃
      StkDevNew r a :=
  Equiv.ofBijective (Sum.elim (stkDevPreNew r h) (stkDevTailNew r h)) (by
    constructor
    · rintro (x|x) (y|y) e
      · exact congrArg Sum.inl (Subtype.ext (Fin.ext (congrArg (fun z : StkDevNew r a => z.val.val) e)))
      · exact (stkDevPre_ne r h x (congrArg Subtype.val e)).elim
      · exact (stkDevPre_ne r h y (congrArg Subtype.val e.symm)).elim
      · exact congrArg Sum.inr (Subtype.ext (Subsingleton.elim (α := Fin 1) _ _))
    · intro x
      by_cases hx : x.val = stkDevLast r
      · have ht := x.property
        rw [hx] at ht
        refine ⟨Sum.inr ⟨(0 : Fin 1),(stkDev_new_tail r h r.root _).mpr ht⟩,Subtype.ext hx.symm⟩
      · have hlt : x.val.val < r.len.val := by
          have hh : x.val.val < r.len.val + 1 := x.val.isLt
          have hne : x.val.val ≠ r.len.val := fun e => hx (Fin.ext e)
          omega
        let j : Fin (stkResPrefix r h).pathLen :=
          ⟨x.val.val, by change x.val.val < r.len.val - 1 + 1; omega⟩
        have ej : stkDevPre r h j = x.val := Fin.ext rfl
        have hj : j ∈ stkResPNew (stkResPrefix r h) a :=
          (stkDev_new_pre r h j).mpr (ej.symm ▸ x.property)
        exact ⟨Sum.inl ⟨j,hj⟩,Subtype.ext ej⟩)

noncomputable def stkDevChoiceSplit (a : ℕ) :
    StkDevChoice r a ≃ (StkDevChoice (stkResPrefix r h) a × StkDevChoice (stkResTail1 r h r.root) a) :=
  (Equiv.arrowCongr (stkDevSplit r h a).symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

lemma stkDevChoiceSplit_pre (τ : StkDevChoice r a) (j : StkDevNew (stkResPrefix r h) a) :
    (stkDevChoiceSplit r h a τ).1 j = τ (stkDevPreNew r h j) := rfl

lemma stkDevChoiceSplit_tail (τ : StkDevChoice r a) (j : StkDevNew (stkResTail1 r h r.root) a) :
    (stkDevChoiceSplit r h a τ).2 j = τ (stkDevTailNew r h j) := rfl

lemma stkDev_ideal_univ (hn : 0 < n) (R a b : ℕ) :
    stkDevIdeal hn R r a b = ∏ j : StkDevNew r a, stkResIdealFac hn M R r a b j.val :=
  (Finset.prod_attach _ _).symm

lemma stkDev_ideal_split (hn : 0 < n) (R a b : ℕ) :
    stkDevIdeal hn R r a b =
      stkDevIdeal hn R (stkResPrefix r h) a b * stkDevIdeal hn R (stkResTail1 r h r.root) a b := by
  rw [stkDev_ideal_univ,stkDev_ideal_univ,stkDev_ideal_univ]
  rw [← Equiv.prod_comp (stkDevSplit r h a), Fintype.prod_sum_type]
  apply congrArg₂ (· * ·)
  · exact Finset.prod_congr rfl fun _ _ => rfl
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hj : j.val = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change stkResIdealFac hn M R r a b (stkDevLast r) =
      stkResIdealFac hn M R (stkResTail1 r h r.root) a b j.val
    rw [hj]
    rfl

end NoThreeInLine.Closure
