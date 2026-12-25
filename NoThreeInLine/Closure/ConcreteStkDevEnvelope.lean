import NoThreeInLine.Closure.ConcreteStkDevSmooth

namespace NoThreeInLine.Closure

open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process
open NoThreeInLine.Analytic NoThreeInLine.DEM
open scoped BigOperators


/-- The part of the critical width common to all indices of one length. -/
noncomputable def stkDevTime (q : certScheduleBaseActual.DEMParams) (n l k : ℕ) : ℝ :=
  stkCV q n l * egloEClock certScheduleBaseActual n k * egloL n ^ (-(3 * (q.Mfac : ℝ))) *
    Real.exp (conK2Post q * ((k : ℝ) / (n : ℝ)))

noncomputable def stkDevAmpCap (q : certScheduleBaseActual.DEMParams) : ℝ :=
  Real.exp (conK1Post q) * 330001

noncomputable def stkDevWidthCap (q : certScheduleBaseActual.DEMParams) : ℝ :=
  conBeta0Inv * (stkDevAmpCap q ^ certScheduleBaseActual.Mstk) *
    ((stkDevAmpCap q ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)) ^ (2 * certScheduleBaseActual.Mstk + 1))

lemma stkDevTime_nonneg {n : ℕ} (hn : 3 ≤ n) (q : certScheduleBaseActual.DEMParams) (l k : ℕ) :
    0 ≤ stkDevTime q n l k :=
  mul_nonneg (mul_nonneg (mul_nonneg (stkCV_pos q (by omega : 2 ≤ n) l).le
    (egloEClock_pos certScheduleBaseActual n k).le) (Real.rpow_nonneg (egloL_pos (by omega : 2 ≤ n)).le _))
    (Real.exp_pos _).le

lemma stkDevTime_mono {n a k : ℕ} (hn : 3 ≤ n) (q : certScheduleBaseActual.DEMParams) (l : ℕ) (h : a ≤ k) :
    stkDevTime q n l a ≤ stkDevTime q n l k := by
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
    (conK2Post_pos q).le)
  have hr : 0 ≤ egloL n ^ (-(3 * (q.Mfac : ℝ))) :=
    Real.rpow_nonneg (egloL_pos (by omega : 2 ≤ n)).le _
  have hc := (stkCV_pos q (n := n) (by omega) l).le
  unfold stkDevTime
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (egloEClock_mono certScheduleBaseActual (by omega) h) hc) hr) he (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg hc (egloEClock_pos _ _ _).le) hr)

lemma stkDevWidthCap_nonneg (q : certScheduleBaseActual.DEMParams) : 0 ≤ stkDevWidthCap q := by
  have h := conBeta0Inv_pos
  unfold stkDevWidthCap stkDevAmpCap
  positivity

private lemma stkDev_prod_interval {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    {A : ℝ} {b : ℕ} (hA : 1 ≤ A) (hs : s.card ≤ b)
    (hf : ∀ i ∈ s, 1 ≤ f i ∧ f i ≤ A) :
    1 ≤ ∏ i ∈ s, f i ∧ (∏ i ∈ s, f i) ≤ A ^ b := by
  constructor
  · exact real_one_le_prod_stk (fun i hi => (hf i hi).1)
  · refine le_trans ?_ (pow_le_pow_right₀ hA hs)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i hi => zero_le_one.trans (hf i hi).1)
      (fun i hi => (hf i hi).2)

private lemma stkDev_amp_interval (q : certScheduleBaseActual.DEMParams) {v x : ℝ} (hv : 0 < v)
    (hx : 0 ≤ x) (hu : x ≤ 330000) :
    1 ≤ localAmp (conK1Post q) v x * (x + 1) ∧
    localAmp (conK1Post q) v x * (x + 1) ≤ stkDevAmpCap q := by
  have h := localAmp_bounds (q.K1_pos.le.trans (conK1Post_ge_K1 q)) hv hx
  exact ⟨one_le_mul_of_one_le_of_one_le h.1 (le_add_of_nonneg_left hx),
    mul_le_mul h.2 (by linarith only [hu]) (by positivity) (Real.exp_pos _).le⟩

private lemma stkDev_width_algebra {u v b p e x U V : ℝ}
    (hx : 0 ≤ x) (he : 0 ≤ e) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hbl : 1 ≤ p*b) (hbu : b ≤ 1)
    (hu : 1 ≤ u ∧ u ≤ U) (hv : 1 ≤ v ∧ v ≤ V) :
    x * e ≤ p * (x * u * v * e * b) ∧
    p * (x * u * v * e * b) ≤ p * U * V * (x * e) := by
  have hu0 := zero_le_one.trans hu.1
  have hv0 := zero_le_one.trans hv.1
  constructor
  · have h1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hu.1 hv.1) hbl
    exact (le_mul_of_one_le_left (mul_nonneg hx he) h1).trans_eq (by ring)
  · have hc := mul_le_mul (mul_le_mul hu.2 hv.2 hv0 (hu0.trans hu.2)) hbu hb
      (mul_nonneg (hu0.trans hu.2) (hv0.trans hv.2))
    rw [mul_one] at hc
    have h := mul_le_mul_of_nonneg_left hc (mul_nonneg hp (mul_nonneg hx he))
    linarith only [h]

set_option maxHeartbeats 1250000 in
/-- The clock times the unweighted scale bounds the critical width from below.
The reverse bound loses only a constant independent of the grid size and tick. -/
theorem stkDev_width_interval {n M R m d k : ℕ}
    (q : certScheduleBaseActual.DEMParams) (hn3 : 3 ≤ n) (hM : 0 < M) (hDiv : 80000 ∣ M)
    (hSize : 2 * certBandOscConst ≤ certEpsDir * (M : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hm : 0 < m) (hk : k ≤ Nat.floor (certMass * (n : ℝ)))
    (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk) :
    let hn : 0 < n := by omega
    stkDevTime q n r.pathLen k * stkResVScale hn M R hm d certScheduleBaseActual.Mstk r k ≤
      stkResWCrit q hn M R hm d certScheduleBaseActual.Mstk r k ∧
    stkResWCrit q hn M R hm d certScheduleBaseActual.Mstk r k ≤
      stkDevWidthCap q * (stkDevTime q n r.pathLen k * stkResVScale hn M R hm d certScheduleBaseActual.Mstk r k) := by
  intro hn
  let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hcap : 1 ≤ stkDevAmpCap q := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp (q.K1_pos.le.trans (conK1Post_ge_K1 q))) (by norm_num)
  have hb := stkBeta0Prod_bounds hn hM hDiv hSize hnSize hk r
  have hlo : 0 < conBeta0Lo ^ (D * (2 * certScheduleBaseActual.Mstk + 1)) := pow_pos conBeta0Lo_pos _
  have hbl : 1 ≤ conBeta0Inv * stkBeta0Prod r k := by
    have h := mul_le_mul_of_nonneg_left hb.1 conBeta0Inv_pos.le
    exact (one_div_mul_cancel hlo.ne').symm.trans_le h
  have hpc : r.template.nonRootPlacedSlots.card ≤ certScheduleBaseActual.Mstk := by
    rw [r.template.nonRootPlacedSlots_eq_placedSlots]
    exact r.template.placedSlots_card_le.trans r.len.2
  have hoc : r.template.nonRootOpenSlots.card ≤ 2 * certScheduleBaseActual.Mstk + 1 :=
    (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r.len.2) 1)
  unfold stkDevWidthCap stkResWCrit
  dsimp only [stkResPostGVVScaleExact]
  refine stkDev_width_algebra (stkDevTime_nonneg hn3 q r.pathLen k)
    (stkResVScale_nonneg hn M R hm d certScheduleBaseActual.Mstk r k) conBeta0Inv_pos.le (hlo.le.trans hb.1) hbl hb.2 ?_ ?_
  · exact stkDev_prod_interval hcap hpc fun i _ =>
      stkDev_amp_interval q hlog (concreteRhoCell_nonneg k _) (concreteRhoCell_le_330000 hn hk _)
  · refine stkDev_prod_interval (one_le_pow₀ hcap) hoc fun i _ => ?_
    refine stkDev_prod_interval hcap (Finset.card_le_univ _) fun j _ => ?_
    have he := (concreteBeta1Cell_bounds hn hM hDiv hSize hnSize hk
      (band3RegionResCell (r.template.region i)) j).2.2
    exact stkDev_amp_interval q hlog (concreteBeta1Cell_nonneg M n k _ _)
      (he.trans (by norm_num))

end NoThreeInLine.Closure
