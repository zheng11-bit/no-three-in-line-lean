import NoThreeInLine.Closure.ConcreteStkDevWindows

namespace NoThreeInLine.Closure
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process
open NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen stkResParentIdx
set_option maxHeartbeats 600000

private lemma mid_of_placed {R M m d l : ℕ} (T : Band3PathTemplateRes R M m d l)
    (i : Fin (2*l+1)) (h : T.isPlaced i = true) :
    ∃ j, T.midPlaced j = true ∧ midSlot j = i := by
  unfold Band3PathTemplateRes.isPlaced at h
  split_ifs at h with hodd
  · exact ⟨⟨i.val / 2, by have := i.isLt; omega⟩, h, Fin.ext (by dsimp [midSlot]; omega)⟩

variable {n M m d S : ℕ}

lemma stkDev_mid_mem {r : StkResIdx n certScheduleBaseActual.R0 M m d S}
    {j : Fin r.pathLen} (h : r.template.midPlaced j = true) :
    midSlot j ∈ r.template.nonRootPlacedSlots := by
  simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨(r.template.isPlaced_midSlot j).trans h, by simp [midSlot]⟩

/-- The placed slots split at the starting tick into disjoint old and new midpoints. -/
lemma stkDev_placed_slots (r : StkResIdx n certScheduleBaseActual.R0 M m d S) (a : ℕ) :
    r.template.nonRootPlacedSlots =
      (stkResPOld r a ∪ stkResPNew r a).image (midSlot (m := r.pathLen)) := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,e⟩ := mid_of_placed r.template i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    refine Finset.mem_image.mpr ⟨j, Finset.mem_union.mpr ?_, e⟩
    by_cases ho : j ∈ stkResPOld r a
    · exact Or.inl ho
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,ho⟩)
  · intro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rcases Finset.mem_union.mp hj with h | h <;>
      exact stkDev_mid_mem (r := r) (Finset.mem_filter.mp h).2.1

lemma stkDev_open_disjoint (r : StkResIdx n certScheduleBaseActual.R0 M m d S) (a : ℕ) :
    Disjoint r.template.nonRootOpenSlots ((stkResPNew r a).image (midSlot (m := r.pathLen))) := by
  refine Finset.disjoint_left.mpr fun i hi h => ?_
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
  have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  exact Bool.false_ne_true (hF.symm.trans
    ((r.template.isPlaced_midSlot j).trans (Finset.mem_filter.mp hj).2.1))

lemma stkDev_parent_placed (r : StkResIdx n certScheduleBaseActual.R0 M m d S) (a : ℕ)
    (τ : {j : Fin r.pathLen // j ∈ stkResPNew r a} → Band1StateSig certScheduleBaseActual.R0) :
    (stkResParentIdx r a τ).template.nonRootPlacedSlots =
      (stkResPOld r a).image (midSlot (m := r.pathLen)) := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,e⟩ := mid_of_placed (stkResParentIdx r a τ).template i
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    exact Finset.mem_image.mpr ⟨j, of_decide_eq_true hj, e⟩
  · intro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact stkDev_mid_mem (r := stkResParentIdx r a τ) (j := j) (decide_eq_true hj)

lemma stkDev_parent_open (r : StkResIdx n certScheduleBaseActual.R0 M m d S) (a : ℕ)
    (τ : {j : Fin r.pathLen // j ∈ stkResPNew r a} → Band1StateSig certScheduleBaseActual.R0) :
    (stkResParentIdx r a τ).template.nonRootOpenSlots =
      r.template.nonRootOpenSlots ∪ (stkResPNew r a).image (midSlot (m := r.pathLen)) := by
  ext i
  simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨hf,hi⟩
    by_cases hp : r.template.isPlaced i = true
    · right
      obtain ⟨j,hj,rfl⟩ := mid_of_placed r.template i hp
      have hno : j ∉ stkResPOld r a := fun ho =>
        Bool.false_ne_true (hf.symm.trans
          (((stkResParentIdx r a τ).template.isPlaced_midSlot j).trans (decide_eq_true ho)))
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hno⟩,rfl⟩
    · exact Or.inl ⟨Bool.eq_false_iff.mpr hp,hi⟩
  · rintro (⟨hf,hi⟩ | h)
    · refine ⟨Bool.eq_false_iff.mpr (fun hp => ?_),hi⟩
      obtain ⟨j,hj,rfl⟩ := mid_of_placed (stkResParentIdx r a τ).template i hp
      have hmem : j ∈ stkResPOld r a := of_decide_eq_true hj
      exact Bool.false_ne_true (hf.symm.trans
        ((r.template.isPlaced_midSlot j).trans (Finset.mem_filter.mp hmem).2.1))
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact ⟨((stkResParentIdx r a τ).template.isPlaced_midSlot j).trans
        (decide_eq_false (Finset.mem_filter.mp hj).2.2), by simp [midSlot]⟩

lemma stkDev_new_ge {r : StkResIdx n certScheduleBaseActual.R0 M m d S} {a : ℕ}
    {j : Fin r.pathLen} (hj : j ∈ stkResPNew r a) :
    a ≤ paperRefinedCellEntryTick n certScheduleBaseActual.R0
      (band3RegionResCell (r.template.region (midSlot j))) := by
  obtain ⟨_,hp,hno⟩ := Finset.mem_filter.mp hj
  exact le_of_not_gt (fun h => hno (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,h⟩))

lemma stkDev_new_eq {r : StkResIdx n certScheduleBaseActual.R0 M m d S}
    {j : Fin r.pathLen} (hj : j ∈ stkResPNew r (stkResK0 r)) :
    paperRefinedCellEntryTick n certScheduleBaseActual.R0
      (band3RegionResCell (r.template.region (midSlot j))) = stkResK0 r :=
  le_antisymm (Finset.le_sup (f := fun i => paperRefinedCellEntryTick n certScheduleBaseActual.R0
    (band3RegionResCell (r.template.region i))) (stkDev_mid_mem (r := r) (Finset.mem_filter.mp hj).2.1))
      (stkDev_new_ge hj)

/-- A newly opened parent slot has not passed its exit tick. -/
lemma stkDev_parent_not_retired
    {r t : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk}
    (he : StkResDevEligible r) (hr : StkResTargetRel r t) {a k : ℕ} (hak : a ≤ k)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hnr : ¬ stkResRetired r k st)
    (τ : {j : Fin t.pathLen // j ∈ stkResPNew t a} → Band1StateSig certScheduleBaseActual.R0) :
    ¬ stkResRetired (stkResParentIdx t a τ) a st := by
  have ht := hr.not_retired hnr
  rintro (hroot | ⟨i,hi,hbad⟩)
  · exact ht (Or.inl hroot)
  rw [stkDev_parent_open] at hi
  rcases Finset.mem_union.mp hi with ho | hm
  · rcases hbad with h | h
    · exact ht (Or.inr ⟨i,ho,Or.inl h⟩)
    · exact ht (Or.inr ⟨i,ho,Or.inr (h.trans_le hak)⟩)
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
    have hpl := stkDev_mid_mem (r := t) (Finset.mem_filter.mp hj).2.1
    have hl : paperRefinedCellIsLive certScheduleBaseActual.R0
        (band3RegionResCell (t.template.region (midSlot j))) := by
      rw [hr.hRegEq (midSlot j)]
      exact (he.2.2 _ (hr.placed_mem_ref hpl)).1
    rcases hbad with h | h
    · exact h hl
    · have hg := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) _ hl
      exact h.not_ge ((stkDev_new_ge hj).trans ((Nat.le_add_right _ _).trans hg))

lemma stkDev_card_factors {p qd nPl nOp nSig : ℕ}
    (hp : nPl ≤ p) (ho : nOp ≤ 2 * p + 1) (hs : nSig ≤ nOp * qd) :
    nPl + nSig ≤ (2 * qd + 1) * (p + 2) := by
  have hb := hs.trans (Nat.mul_le_mul_right qd ho)
  linarith only [hp,hb,Nat.zero_le qd]

end NoThreeInLine.Closure
