import NoThreeInLine.Closure.ConcreteStkDevParent

namespace NoThreeInLine.Closure

open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process
open NoThreeInLine.Analytic NoThreeInLine.DEM

/-- Translate the state-level hypotheses on a surviving, good index. -/
lemma stkDev_raw_bound {n M R m d S a : ℕ} {hn : 0 < n} {hm : 0 < m} {C : ℝ}
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hb : StkResBoundAt hn M R m d S hm C a st)
    {r : StkResIdx n certScheduleBaseActual.R0 M m d S}
    (hg : IsGoodStkIdx r) (hnr : ¬ stkResRetired r a st) :
    stkResRawCount hn certScheduleBaseActual.R0 M R hm d S r st ≤
      C * stkResVScale hn M R hm d S r a := by
  refine hb r hg.2 (fun h => hnr (Or.inl h)) (fun i hi => ?_)
  exact ⟨Classical.byContradiction fun h => hnr (Or.inr ⟨i,hi,Or.inl h⟩),
    le_of_not_gt fun h => hnr (Or.inr ⟨i,hi,Or.inr h⟩)⟩

lemma stkDev_survival_lower {n a b M R : ℕ} (hn3 : 3 ≤ n) (hab : a ≤ b)
    (hb : b ≤ Nat.floor (certMass * (n : ℝ)))
    (c : PaperRefinedCell certScheduleBaseActual.R0) {η : ℝ}
    (harg : ((b - a : ℕ) : ℝ) *
      ((20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 +
        certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) *
        (Real.log (n : ℝ) / (n : ℝ))) ≤ η) :
    (1 - η) * concreteQSlCell (by omega : 0 < n) M R a c ≤
      concreteQSlCell (by omega : 0 < n) M R b c := by
  let p := certScheduleBaseActual
  let B := ((b - a : ℕ) : ℝ) *
      ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) *
       (Real.log (n : ℝ) / (n : ℝ)))
  have hw := concreteQSlHat_window_lower hn3 p.R0 M R p.C0 p.uMax p.eta1 a (b - a) (by omega) c
  rw [Nat.add_sub_of_le hab] at hw
  have hB : B ≤ η := harg
  have h : 1 - η ≤ Real.exp (-B) :=
    le_trans (by linarith only [hB]) (Real.add_one_le_exp (-B))
  exact le_trans (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) hw

lemma stkDev_survival_upper {η u v : ℝ} (h0 : 0 ≤ η) (h : η ≤ 1/2)
    (hu : 0 ≤ u) (hlo : (1-η)*u ≤ v) :
    u ≤ (1+2*η)*v := by
  have h1 : 1 ≤ (1+2*η)*(1-η) := by nlinarith
  exact le_trans (le_mul_of_one_le_left hu h1)
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlo (by positivity))

/-- Invert two relative errors while retaining the factor used in the window budget. -/
lemma stkDev_slot_ratio {e x y u v : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/16)
    (hx : 0 < x) (hu : 0 < u) (hv : 0 < v)
    (hlo : (1-e)*x ≤ y) (hhi : y ≤ (1+e)*x)
    (hql : (1-e)*u ≤ v) (hqh : v ≤ u) :
    (1-e)*(y*v) ≤ x*u ∧ x*u ≤ (1+4*e)*(y*v) ∧ 0 < y*v := by
  have hm : 0 < 1-e := by linarith
  have hy : 0 < y := lt_of_lt_of_le (mul_pos hm hx) hlo
  have h1 : (1-e)*y ≤ x := by
    refine (mul_le_mul_of_nonneg_left hhi hm.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hx.le (by nlinarith [sq_nonneg e])
  refine ⟨by rw [← mul_assoc]; exact mul_le_mul h1 hqh hv.le hx.le, ?_,mul_pos hy hv⟩
  have h2 : ((1-e)*(1-e))*(x*u) ≤ y*v := by
    rw [mul_mul_mul_comm]
    exact mul_le_mul hlo hql (mul_nonneg hm.le hu.le) hy.le
  have h3 : 1 ≤ (1+4*e)*((1-e)*(1-e)) := by
    calc
      1 ≤ (1+4*e)*(1-2*e) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg e]) (by positivity)
  refine (le_mul_of_one_le_left (mul_pos hx hu).le h3).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

end NoThreeInLine.Closure
