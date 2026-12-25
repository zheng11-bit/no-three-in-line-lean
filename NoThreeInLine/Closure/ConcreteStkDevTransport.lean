import NoThreeInLine.Closure.ConcreteStkDevSplit

namespace NoThreeInLine.Closure

open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process
open NoThreeInLine.Analytic NoThreeInLine.DEM
open scoped BigOperators
attribute [local implicit_reducible] StkResIdx.pathLen stkResParentIdx
set_option maxHeartbeats 1450000
set_option maxRecDepth 131072
variable {n M R m d a b : ℕ}

attribute [local implicit_reducible] stkResPrefix

private lemma samePath (v : Fin n × Fin n) (l : Fin certScheduleBaseActual.Mstk)
    (T U : Band3PathTemplateRes certScheduleBaseActual.R0 M m d (l.val+1))
    (hp : T.midPlaced = U.midPlaced) (hr : T.region = U.region) (hs : T.sig = U.sig) :
    (⟨v,l,T⟩ : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk) = ⟨v,l,U⟩ := by
  cases T; cases U
  dsimp only at hp hr hs
  rw [hp,hr,hs]

variable (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk) (h : 1 ≤ r.len.1)

private def preSlot (i : Fin (2*(stkResPrefix r h).pathLen+1)) : Fin (2*r.pathLen+1) :=
  ⟨i.val, by have hi : i.val < 2*(r.len.val-1+1)+1 := i.isLt; unfold StkResIdx.pathLen; omega⟩

private lemma preSlot_other (i : Fin (2*(stkResPrefix r h).pathLen+1))
    (hi : i ∉ (stkResPNew (stkResPrefix r h) a).image (midSlot (m := (stkResPrefix r h).pathLen))) :
    preSlot r h i ∉ (stkResPNew r a).image (midSlot (m := r.pathLen)) := by
  intro he
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp he
  have hval : 2*j.val+1 = i.val := congrArg Fin.val eq
  have hit : i.val < 2*(r.len.val-1+1)+1 := i.isLt
  let u : Fin (stkResPrefix r h).pathLen :=
    ⟨j.val, by change j.val < r.len.val-1+1; omega⟩
  exact hi (Finset.mem_image.mpr ⟨u,(stkDev_new_pre r h u).mpr hj,Fin.ext hval⟩)

lemma stkDev_prefix_parent (τ : StkDevChoice r a) :
    stkResPrefix (stkResParentIdx r a τ) h =
      stkResParentIdx (stkResPrefix r h) a (stkDevChoiceSplit r h a τ).1 := by
  let s := stkResPrefix r h
  let σ := (stkDevChoiceSplit r h a τ).1
  refine samePath r.root s.len (stkResPrefix (stkResParentIdx r a τ) h).template
    (stkResParentIdx s a σ).template ?_ rfl ?_
  · funext j
    change decide (stkDevPre r h j ∈ stkResPOld r a) = decide (j ∈ stkResPOld s a)
    exact decide_eq_decide.mpr (stkDev_old_pre r h j).symm
  · funext i
    change (stkResParentIdx r a τ).template.sig (preSlot r h i) = (stkResParentIdx s a σ).template.sig i
    by_cases hi : i ∈ (stkResPNew s a).image (midSlot (m := s.pathLen))
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      let u : StkDevNew s a := ⟨j,hj⟩
      exact (stkDev_sig_new r a τ (stkDevPreNew r h u)).trans (stkDev_sig_new s a σ u).symm
    · exact (stkDev_sig_other r a τ _ (preSlot_other r h i hi)).trans (stkDev_sig_other s a σ i hi).symm

private lemma sig_even (τ : StkDevChoice r a) (i : Fin (2*r.pathLen+1)) (he : i.val%2 = 0) :
    (stkResParentIdx r a τ).template.sig i = r.template.sig i := by
  refine stkDev_sig_other r a τ i ?_
  intro hi
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp hi
  have ht : 2*j.val + 1 = i.val := congrArg Fin.val e
  omega

private lemma last_sig_parent (τ : StkDevChoice r a) (y : Fin n × Fin n) :
    (stkResParentIdx r a τ).template.sig (midSlot (stkDevLast r)) =
      (stkResParentIdx (stkResTail1 r h y) a (stkDevChoiceSplit r h a τ).2).template.sig
        (midSlot (0 : Fin 1)) := by
  let t := stkResTail1 r h y
  let σ := (stkDevChoiceSplit r h a τ).2
  by_cases hx : stkDevLast r ∈ stkResPNew r a
  · let u : StkDevNew t a := ⟨(0 : Fin 1),(stkDev_new_tail r h y _).mpr hx⟩
    exact (stkDev_sig_new r a τ (stkDevTailNew r h u)).trans (stkDev_sig_new t a σ u).symm
  · have h1 : midSlot (stkDevLast r) ∉ (stkResPNew r a).image (midSlot (m := r.pathLen)) := by
      intro hh
      obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hh
      exact hx (stkDev_inj_mid e ▸ hj)
    have h2 : midSlot (0 : Fin 1) ∉ (stkResPNew t a).image (midSlot (m := t.pathLen)) := by
      intro hh
      obtain ⟨j,hj,_⟩ := Finset.mem_image.mp hh
      exact hx ((stkDev_new_tail r h y j).mp hj)
    exact (stkDev_sig_other r a τ _ h1).trans (stkDev_sig_other t a σ _ h2).symm

lemma stkDev_tail_parent (τ : StkDevChoice r a) (y : Fin n × Fin n) :
    stkResTail1 (stkResParentIdx r a τ) h y =
      stkResParentIdx (stkResTail1 r h y) a (stkDevChoiceSplit r h a τ).2 := by
  let t := stkResTail1 r h y
  let σ := (stkDevChoiceSplit r h a τ).2
  refine samePath y t.len (stkResTail1 (stkResParentIdx r a τ) h y).template
    (stkResParentIdx t a σ).template ?_ rfl ?_
  · funext j
    change decide (stkDevLast r ∈ stkResPOld r a) = decide (j ∈ stkResPOld t a)
    exact decide_eq_decide.mpr (stkDev_old_tail r h y j).symm
  · funext i
    change Fin 3 at i
    fin_cases i
    · exact (sig_even r τ ⟨2*r.len.val,by unfold StkResIdx.pathLen; omega⟩ (by dsimp; omega)).trans
        (sig_even t σ (0 : Fin 3) rfl).symm
    · exact last_sig_parent r h τ y
    · exact (sig_even r τ ⟨2*r.len.val+2,by unfold StkResIdx.pathLen; omega⟩ (by dsimp; omega)).trans
        (sig_even t σ (2 : Fin 3) (show (2 : Fin 3).val % 2 = 0 by decide)).symm

end NoThreeInLine.Closure
