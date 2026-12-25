import NoThreeInLine.Closure.ConcreteStkDevFactor

namespace NoThreeInLine.Closure

open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process
open NoThreeInLine.Analytic NoThreeInLine.DEM
open scoped BigOperators
attribute [local implicit_reducible] StkResIdx.pathLen stkResParentIdx
set_option maxHeartbeats 1450000
set_option maxRecDepth 131072
variable {n M R m d a b : ℕ}

/-- Common multiplicative error used for the exact barrier and the TV term. -/
def StkDevClose (e x y : ℝ) : Prop := |x-y| ≤ e*y

lemma StkDevClose.upper {e x y : ℝ} (h : StkDevClose e x y) : x ≤ (1+e)*y := by
  have hh : x-y ≤ e*y := (le_abs_self _).trans h
  linarith only [hh]

lemma StkDevClose.mul_left {e x y c : ℝ} (h : StkDevClose e x y) (hc : 0 ≤ c) :
    StkDevClose e (c*x) (c*y) := by
  unfold StkDevClose
  rw [← mul_sub,abs_mul,abs_of_nonneg hc,mul_left_comm e]
  exact mul_le_mul_of_nonneg_left h hc

lemma StkDevClose.mul_right {e x y c : ℝ} (h : StkDevClose e x y) (hc : 0 ≤ c) :
    StkDevClose e (x*c) (y*c) := by
  rw [mul_comm x, mul_comm y]
  exact h.mul_left hc

lemma stkDevClose_sum {ι : Type*} (s : Finset ι) {e : ℝ} {x y : ι → ℝ}
    (h : ∀ i ∈ s, StkDevClose e (x i) (y i)) :
    StkDevClose e (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  unfold StkDevClose
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

private lemma stkDevClose_prod {ι : Type*} {s : Finset ι} {L : ℕ}
    {e : ℝ} {x y : ι → ℝ} (he : 0 ≤ e) (he1 : 16 * (L : ℝ) * e ≤ 1)
    (he2 : e ≤ 1 / 16) (hc : s.card ≤ L)
    (h : ∀ i ∈ s, (1-e)*y i ≤ x i ∧ x i ≤ (1+4*e)*y i ∧ 0 < y i) :
    StkDevClose (8 * (L : ℝ) * e) (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  have hy : 0 ≤ ∏ i ∈ s, y i := Finset.prod_nonneg fun i hi => (h i hi).2.2.le
  have hle : (s.card : ℝ)*e ≤ L*e := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) he
  have hp := one_pm_pow_pert (M := s.card) (δ := 4*e) (by positivity)
    (by linarith only [he1,hle])
  have hlow : (1 - 8*(L:ℝ)*e)*(∏ i ∈ s, y i) ≤ ∏ i ∈ s, x i := by
    have hn : 1 - 8*(L:ℝ)*e ≤ (1-4*e)^s.card := by linarith only [hle,hp.1]
    refine (mul_le_mul_of_nonneg_right hn hy).trans ?_
    rw [← Finset.prod_const,← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i hi => mul_nonneg (by linarith only [he2]) (h i hi).2.2.le)
      fun i hi => (mul_le_mul_of_nonneg_right (by linarith only [he]) (h i hi).2.2.le).trans (h i hi).1
  have hhi : (∏ i ∈ s, x i) ≤ (1 + 8*(L:ℝ)*e)*(∏ i ∈ s, y i) := by
    have hn : (1+4*e)^s.card ≤ 1 + 8*(L:ℝ)*e := by linarith only [hle,hp.2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hn hy)
    rw [← Finset.prod_const,← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i hi => (mul_nonneg
      (by linarith only [he2] : 0 ≤ 1-e) (h i hi).2.2.le).trans (h i hi).1) fun i hi => (h i hi).2.1
  exact abs_le.mpr ⟨by linarith only [hlow],by linarith only [hhi]⟩

def StkDevSlots (hn : 0 < n) (M R a b : ℕ) (e : ℝ) : Prop :=
  ∀ (c : PaperRefinedCell certScheduleBaseActual.R0) (σ : Band1StateSig certScheduleBaseActual.R0),
    let y := stkDevOpenFactor hn M R b c σ
    let x := stkDevOpenFactor hn M R a c σ
    (1-e)*y ≤ x ∧ x ≤ (1+4*e)*y ∧ 0 < y

def StkDevFrozen (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk) (a b : ℕ) : Prop :=
  ∀ j ∈ stkResPOld r a,
    concreteRhoCell n a (band3RegionResCell (r.template.region (midSlot j))) =
    concreteRhoCell n b (band3RegionResCell (r.template.region (midSlot j)))

noncomputable def stkDevError (e : ℝ) : ℝ := 8 * (2 * (certScheduleBaseActual.Mstk : ℝ) + 1) * e

noncomputable def stkDevIdeal (hn : 0 < n) (R : ℕ) (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk)
    (a b : ℕ) : ℝ := ∏ j ∈ stkResPNew r a, stkResIdealFac hn M R r a b j

lemma stkDevIdeal_nonneg_prod (hn : 0 < n) (R : ℕ) (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk)
    (a b : ℕ) : 0 ≤ stkDevIdeal hn R r a b :=
  Finset.prod_nonneg fun j _ => stkDevIdeal_nonneg hn r a b j

variable {e : ℝ} {hn : 0 < n}

lemma stkDev_factor_close (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk)
    (hf : StkDevFrozen r a b) (he : 0 ≤ e) (he1 : 16 * (2 * (certScheduleBaseActual.Mstk : ℝ) + 1) * e ≤ 1)
    (he2 : e ≤ 1 / 16) (hs : StkDevSlots hn M R a b e) :
    StkDevClose (stkDevError e)
      ((∑ τ : StkDevChoice r a, stkResFullPFac hn M R (stkResParentIdx r a τ) a) *
       stkDevIdeal hn R r a b)
      (stkResFullPFac hn M R r b) := by
  unfold stkDevIdeal
  rw [stkDev_sum_full_factor hn r a b hf]
  unfold stkDevMixed stkResFullPFac
  refine StkDevClose.mul_left ?_ (Finset.prod_nonneg fun _ _ =>
    div_nonneg (concreteRhoCell_nonneg _ _) (Nat.cast_nonneg _))
  have hc : r.template.nonRootOpenSlots.card ≤ 2*certScheduleBaseActual.Mstk+1 :=
    (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r.len.2) 1)
  have hh := stkDevClose_prod (s := r.template.nonRootOpenSlots)
    (x := fun i => stkDevOpenFactor hn M R a (band3RegionResCell (r.template.region i)) (r.template.sig i))
    (y := fun i => stkDevOpenFactor hn M R b (band3RegionResCell (r.template.region i)) (r.template.sig i))
    he (by push_cast; exact he1) he2 hc (fun _ _ => hs _ _)
  push_cast at hh
  exact hh

/-- The geometry depends on regions and the root, which the parent operation preserves. -/
lemma stkDev_reference_close (hm : 0 < m) (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk)
    (hf : StkDevFrozen r a b) (he : 0 ≤ e) (he1 : 16 * (2 * (certScheduleBaseActual.Mstk : ℝ) + 1) * e ≤ 1)
    (he2 : e ≤ 1 / 16) (hs : StkDevSlots hn M R a b e) :
    StkDevClose (stkDevError e)
      ((∑ τ : StkDevChoice r a, stkResVRef hn M R hm d certScheduleBaseActual.Mstk (stkResParentIdx r a τ) a) *
        stkDevIdeal hn R r a b)
      (stkResVRef hn M R hm d certScheduleBaseActual.Mstk r b) := by
  let g := ((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M R hm d certScheduleBaseActual.Mstk r).card : ℝ)
  have hpar (τ : StkDevChoice r a) :
      stkResVRef hn M R hm d certScheduleBaseActual.Mstk (stkResParentIdx r a τ) a =
        g * stkResFullPFac hn M R (stkResParentIdx r a τ) a := by
    unfold stkResVRef; rw [mul_assoc]; rfl
  have hr : stkResVRef hn M R hm d certScheduleBaseActual.Mstk r b = g * stkResFullPFac hn M R r b := by
    unfold stkResVRef; rw [mul_assoc]; rfl
  rw [Finset.sum_congr rfl (fun τ _ => hpar τ), ← Finset.mul_sum, mul_assoc, hr]
  exact (stkDev_factor_close r hf he he1 he2 hs).mul_left (Nat.cast_nonneg _)

lemma stkDev_exact_close (hm : 0 < m) (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk)
    (hf : StkDevFrozen r a b) (he : 0 ≤ e) (he1 : 16 * (2 * (certScheduleBaseActual.Mstk : ℝ) + 1) * e ≤ 1)
    (he2 : e ≤ 1 / 16) (hs : StkDevSlots hn M R a b e) :
    StkDevClose (stkDevError e)
      ((∑ τ : StkDevChoice r a, stkResVScaleExact hn M R hm d certScheduleBaseActual.Mstk (stkResParentIdx r a τ) a) *
       stkDevIdeal hn R r a b)
      (stkResVScaleExact hn M R hm d certScheduleBaseActual.Mstk r b) := by
  let g := ((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M R hm d certScheduleBaseActual.Mstk r).card : ℝ) +
    stkResGeoEnv hn certScheduleBaseActual.R0 M R hm d certScheduleBaseActual.Mstk r
  have hpar (τ : StkDevChoice r a) :
      stkResVScaleExact hn M R hm d certScheduleBaseActual.Mstk (stkResParentIdx r a τ) a =
        g * stkResFullPFac hn M R (stkResParentIdx r a τ) a := by
    rw [stkResVScaleExact_eq_prod,mul_assoc]; rfl
  have hr : stkResVScaleExact hn M R hm d certScheduleBaseActual.Mstk r b = g * stkResFullPFac hn M R r b := by
    rw [stkResVScaleExact_eq_prod,mul_assoc]; rfl
  rw [Finset.sum_congr rfl (fun τ _ => hpar τ), ← Finset.mul_sum, mul_assoc, hr]
  exact (stkDev_factor_close r hf he he1 he2 hs).mul_left
    (add_nonneg (Nat.cast_nonneg _) (stkResGeoEnv_nonneg _ _ _ _ _ _ _ _))

end NoThreeInLine.Closure
