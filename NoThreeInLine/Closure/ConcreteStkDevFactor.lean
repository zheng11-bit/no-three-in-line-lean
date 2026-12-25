import NoThreeInLine.Closure.ConcreteStkDevScale
import NoThreeInLine.Closure.ConcreteStkDevProducts

namespace NoThreeInLine.Closure
open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process
open NoThreeInLine.Analytic NoThreeInLine.DEM
open scoped BigOperators

attribute [local implicit_reducible] StkResIdx.pathLen stkResParentIdx
set_option maxHeartbeats 1200000

variable {n M R m d : ℕ}

abbrev StkDevChoice (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk) (a : ℕ) :=
  {j : Fin r.pathLen // j ∈ stkResPNew r a} → Band1StateSig certScheduleBaseActual.R0

lemma stkDev_sig_new (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk) (a : ℕ)
    (τ : StkDevChoice r a) (j : {j : Fin r.pathLen // j ∈ stkResPNew r a}) :
    (stkResParentIdx r a τ).template.sig (midSlot j.1) = τ j := by
  have h : ∃ v : {v : Fin r.pathLen // v ∈ stkResPNew r a}, midSlot j.1 = midSlot v.1 := ⟨j,rfl⟩
  dsimp only [stkResParentIdx]
  rw [dif_pos h]
  exact congrArg τ (Subtype.ext (stkDev_inj_mid (Classical.choose_spec h).symm))

lemma stkDev_sig_other (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk) (a : ℕ)
    (τ : StkDevChoice r a) (i : Fin (2*r.pathLen+1))
    (h : i ∉ (stkResPNew r a).image (midSlot (m := r.pathLen))) :
    (stkResParentIdx r a τ).template.sig i = r.template.sig i := by
  dsimp only [stkResParentIdx]
  exact dif_neg fun ⟨j,e⟩ => h (Finset.mem_image.mpr ⟨j.1,j.2,e.symm⟩)

noncomputable def stkDevOpenFactor (hn : 0 < n) (M R a : ℕ) (c : PaperRefinedCell certScheduleBaseActual.R0)
    (σ : Band1StateSig certScheduleBaseActual.R0) : ℝ :=
  band1SigProbStep M n a c σ * concreteQSlCell hn M R a c

/-- Freeze the open probabilities at tick a and evaluate the placed densities at b. -/
noncomputable def stkDevMixed (hn : 0 < n) (M R : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk) (a b : ℕ) : ℝ :=
  (∏ i ∈ r.template.nonRootPlacedSlots,
    concreteRhoCell n b (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
  (∏ i ∈ r.template.nonRootOpenSlots,
    stkDevOpenFactor hn M R a (band3RegionResCell (r.template.region i)) (r.template.sig i))

lemma stkDev_slot_cancel (hn : 0 < n) (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk)
    (a b : ℕ) (j : Fin r.pathLen) :
    (∑ σ : Band1StateSig certScheduleBaseActual.R0,
      stkDevOpenFactor hn M R a (band3RegionResCell (r.template.region (midSlot j))) σ) *
      stkResIdealFac hn M R r a b j =
    concreteRhoCell n b (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ) := by
  unfold stkDevOpenFactor
  rw [← Finset.sum_mul, sum_band1SigProbStep_eq_prod, mul_assoc, stkDev_ideal_cancel]
  let c := band3RegionResCell (r.template.region (midSlot j))
  have h : 0 < ∏ u : PaperBand1DirIdx certScheduleBaseActual.R0, band1BetaTotStep M n a u.1 (c.band1Band u) :=
    Finset.prod_pos fun u _ => betaTotOf_band1ParamOfLoad_pos _
  dsimp only [stkDevRatio]
  rw [mul_left_comm, mul_div_cancel₀ _ h.ne']
  ring

/-- Summing over all signatures cancels exactly one placement denominator
per new midpoint. The same identity applies to the raw reference and exact scale. -/
lemma stkDev_sum_full_factor (hn : 0 < n) (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk)
    (a b : ℕ)
    (hf : ∀ j ∈ stkResPOld r a,
      concreteRhoCell n a (band3RegionResCell (r.template.region (midSlot j))) =
      concreteRhoCell n b (band3RegionResCell (r.template.region (midSlot j)))) :
    (∑ τ : StkDevChoice r a, stkResFullPFac hn M R (stkResParentIdx r a τ) a) *
      (∏ j ∈ stkResPNew r a, stkResIdealFac hn M R r a b j) =
      stkDevMixed hn M R r a b := by
  let old := stkResPOld r a
  let new := stkResPNew r a
  let mid := midSlot (m := r.pathLen)
  let ρ := fun t (i : Fin (2*r.pathLen+1)) =>
    concreteRhoCell n t (band3RegionResCell (r.template.region i)) / (n : ℝ)
  let A := ∏ j ∈ old, ρ b (mid j)
  let B := ∏ i ∈ r.template.nonRootOpenSlots,
    stkDevOpenFactor hn M R a (band3RegionResCell (r.template.region i)) (r.template.sig i)
  let F := fun (j : Fin r.pathLen) (σ : Band1StateSig certScheduleBaseActual.R0) =>
    stkDevOpenFactor hn M R a (band3RegionResCell (r.template.region (mid j))) σ
  have hold : (∏ i ∈ old.image mid, ρ a i) = A := by
    rw [Finset.prod_image (fun _ _ _ _ e => stkDev_inj_mid e)]
    exact Finset.prod_congr rfl fun j hj => congrArg (fun x : ℝ => x / n) (hf j hj)
  have hterm (τ : StkDevChoice r a) :
      stkResFullPFac hn M R (stkResParentIdx r a τ) a =
        A * B * ∏ j : {j : Fin r.pathLen // j ∈ new}, F j.1 (τ j) := by
    let G := fun (i : Fin (2*r.pathLen+1)) =>
      stkDevOpenFactor hn M R a (band3RegionResCell (r.template.region i))
        ((stkResParentIdx r a τ).template.sig i)
    have hop : (∏ i ∈ r.template.nonRootOpenSlots, G i) = B := by
      refine Finset.prod_congr rfl fun i hi => ?_
      exact congrArg (stkDevOpenFactor hn M R a (band3RegionResCell (r.template.region i)))
        (stkDev_sig_other r a τ i (Finset.disjoint_left.mp (stkDev_open_disjoint r a) hi))
    have hnew : (∏ i ∈ new.image mid, G i) =
        ∏ j : {j : Fin r.pathLen // j ∈ new}, F j.1 (τ j) := by
      rw [Finset.prod_image (fun _ _ _ _ e => stkDev_inj_mid e), ← Finset.prod_attach new]
      refine Finset.prod_congr rfl fun j _ => ?_
      exact congrArg (stkDevOpenFactor hn M R a (band3RegionResCell (r.template.region (mid j.1))))
        (stkDev_sig_new r a τ j)
    change (∏ i ∈ (stkResParentIdx r a τ).template.nonRootPlacedSlots, ρ a i) *
      (∏ i ∈ (stkResParentIdx r a τ).template.nonRootOpenSlots, G i) = _
    erw [stkDev_parent_placed, stkDev_parent_open, Finset.prod_union (stkDev_open_disjoint r a),
      hold, hop, hnew, mul_assoc]
  have hs : (∑ τ : StkDevChoice r a, ∏ j : {j : Fin r.pathLen // j ∈ new}, F j.1 (τ j)) =
      ∏ j ∈ new, ∑ σ : Band1StateSig certScheduleBaseActual.R0, F j σ := by
    rw [← Finset.prod_attach new]
    exact (Fintype.prod_sum (fun (j : {j : Fin r.pathLen // j ∈ new}) σ => F j.1 σ)).symm
  have hc : (∏ j ∈ new, ∑ σ : Band1StateSig certScheduleBaseActual.R0, F j σ) *
      (∏ j ∈ new, stkResIdealFac hn M R r a b j) = ∏ j ∈ new, ρ b (mid j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => stkDev_slot_cancel hn r a b j
  have hh : stkDevMixed hn M R r a b = (A * ∏ j ∈ new, ρ b (mid j)) * B := by
    have hd : Disjoint old new :=
      Finset.disjoint_left.mpr fun _ ho h => (Finset.mem_filter.mp h).2.2 ho
    change (∏ i ∈ r.template.nonRootPlacedSlots, ρ b i) * B = _
    rw [stkDev_placed_slots r a]
    change (∏ i ∈ (old ∪ new).image mid, ρ b i) * B = _
    rw [Finset.prod_image (fun _ _ _ _ e => stkDev_inj_mid e), Finset.prod_union hd]
  rw [Finset.sum_congr rfl (fun τ _ => hterm τ), ← Finset.mul_sum, hs, mul_assoc, hc, hh]
  ring

end NoThreeInLine.Closure
