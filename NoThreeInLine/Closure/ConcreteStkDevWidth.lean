import NoThreeInLine.Closure.ConcreteStkDevEnvelope
import NoThreeInLine.Closure.ConcreteStkDevScale

namespace NoThreeInLine.Closure
open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process
open NoThreeInLine.Analytic NoThreeInLine.DEM
open scoped BigOperators

attribute [local implicit_reducible] StkResIdx.pathLen stkResParentIdx
set_option maxHeartbeats 1100000

noncomputable def stkDevTurnRate : ℝ :=
  max 1 (certMaxStageRate /
    ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)))

noncomputable def stkDevWidthCost (q : certScheduleBaseActual.DEMParams) : ℝ :=
  2 * (2 : ℝ) ^ (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) * certScheduleBaseActual.Mstk) *
    (stkDevWidthCap q * (2 : ℝ) ^ (2 * certScheduleBaseActual.Mstk + 1) * stkDevTurnRate ^ certScheduleBaseActual.Mstk)

lemma stkDevTurnRate_ge : 1 ≤ stkDevTurnRate := le_max_left _ _

lemma stkDevWidthCost_nonneg (q : certScheduleBaseActual.DEMParams) : 0 ≤ stkDevWidthCost q := by
  have hc := stkDevWidthCap_nonneg q
  have hr := zero_le_one.trans stkDevTurnRate_ge
  unfold stkDevWidthCost; positivity

private lemma stkDev_gain_prod {α : Type*} {s : Finset α} {f : α → ℝ} {l : ℕ}
    {A e : ℝ} (ha : 1 ≤ A) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hne : s.Nonempty) (hs : s.card ≤ l)
    (h : ∀ j ∈ s, 0 ≤ f j ∧ f j ≤ A*e) :
    (∏ j ∈ s, f j) ≤ A^l * e := by
  calc
    _ ≤ ∏ _j ∈ s, A*e := Finset.prod_le_prod₀
        (fun j hj => (h j hj).1) (fun j hj => (h j hj).2)
    _ = A ^ s.card * e ^ s.card := by rw [Finset.prod_const,mul_pow]
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ ha hs)
      ((pow_le_pow_of_le_one he he1 (show 1 ≤ s.card from Finset.card_pos.mpr hne)).trans_eq
        (pow_one e)) (pow_nonneg he _) (pow_nonneg (zero_le_one.trans ha) _)

private lemma stkDev_width_mul {w x a i b y D A z v F e t : ℝ}
    (hw : w ≤ A*(x*a)) (hxi : a*i = b*y)
    (hb : b ≤ D*v) (hy : y ≤ F*e) (hx : x ≤ z) (ht : z*v ≤ t)
    (ha0 : 0 ≤ A) (hd0 : 0 ≤ D) (hf0 : 0 ≤ F) (he0 : 0 ≤ e)
    (hi0 : 0 ≤ i) (hy0 : 0 ≤ y) (hv0 : 0 ≤ v) (hx0 : 0 ≤ x) :
    w*i ≤ (A*D*F)*e*t := by
  calc
    _ ≤ A*(x*a)*i := mul_le_mul_of_nonneg_right hw hi0
    _ = A*x*(b*y) := by rw [← hxi]; ring
    _ ≤ A*x*((D*v)*(F*e)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hb hy hy0 (mul_nonneg hd0 hv0)) (mul_nonneg ha0 hx0)
    _ = A*D*F*e*(x*v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hx hv0).trans ht)
      (by positivity)

variable {n M R m d k : ℕ}

lemma stkDev_ratio_gain (hn : 0 < n) (hM : 0 < M) (hDiv : 80000 ∣ M)
    (hSize : 2 * certBandOscConst ≤ certEpsDir * (M : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDen : 2 * certMassDen ≤ n)
    (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk) (he : StkResDevEligible r)
    (ha : n / certMassDen ≤ stkResK0 r) (hak : stkResK0 r ≤ k)
    (hk : k ≤ Nat.floor (certMass * (n : ℝ)))
    (hne : (stkResPNew r (stkResK0 r)).Nonempty)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hgap : ((k - stkResK0 r : ℕ) : ℝ) / (n : ℝ) ≤ ε) :
    (∏ j ∈ stkResPNew r (stkResK0 r), stkDevRatio r (stkResK0 r) k j) ≤
      stkDevTurnRate ^ certScheduleBaseActual.Mstk * ε := by
  have hc : (stkResPNew r (stkResK0 r)).card ≤ certScheduleBaseActual.Mstk :=
    (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact r.len.2)
  refine stkDev_gain_prod stkDevTurnRate_ge hε hε1 hne hc (fun j hj =>
    ⟨stkDevRatio_nonneg r _ _ _, ?_⟩)
  let c := band3RegionResCell (r.template.region (midSlot j))
  have hp := he.2.2 _ (stkDev_mid_mem (r := r) (Finset.mem_filter.mp hj).2.1)
  have hρ := concreteRhoCell_le_rate_mul_sub_of_entryTick hn c hp.1 hp.2 (stkDev_new_eq hj) hak hk
  have hb := stkDev_beta_prod_lower hn hM hDiv hSize hnSize hnDen ha hak hk c
  have hv : 0 < (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) :=
    pow_pos (by unfold certEpsDir; norm_num) _
  have h1 := div_le_div_of_nonneg_left (concreteRhoCell_nonneg (n := n) k c) hv hb
  have h2 := hρ.trans (mul_le_mul_of_nonneg_left hgap certMaxStageRate_pos.le)
  refine h1.trans ((div_le_div_of_nonneg_right h2 hv.le).trans ?_)
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε

/-- Comparing the parent critical widths uses just one small factor.
At least one placement is new, so the product of all new placement ratios
is bounded by a fixed constant times the relative window length. -/
theorem stkDev_width_sum (q : certScheduleBaseActual.DEMParams) (hn3 : 3 ≤ n) (hM : 0 < M) (hDiv : 80000 ∣ M)
    (hSize : 2 * certBandOscConst ≤ certEpsDir * (M : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDen : 2 * certMassDen ≤ n) (hm : 0 < m)
    (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk) (he : StkResDevEligible r)
    (ha : n / certMassDen ≤ stkResK0 r) (hak : stkResK0 r ≤ k)
    (hk : k ≤ Nat.floor (certMass * (n : ℝ)))
    (hne : (stkResPNew r (stkResK0 r)).Nonempty)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hgap : ((k - stkResK0 r : ℕ) : ℝ) / (n : ℝ) ≤ ε)
    (hQ : ∀ c : PaperRefinedCell certScheduleBaseActual.R0, concreteQSlCell (by omega : 0 < n) M R (stkResK0 r) c ≤
      2 * concreteQSlCell (by omega : 0 < n) M R k c) :
    let hn : 0 < n := by omega
    let a := stkResK0 r
    2 * (∑ τ : ({j : Fin r.pathLen // j ∈ stkResPNew r a} → Band1StateSig certScheduleBaseActual.R0),
        stkResWCrit q hn M R hm d certScheduleBaseActual.Mstk (stkResParentIdx r a τ) a) *
      (∏ j ∈ stkResPNew r a, stkResIdealFac hn M R r a k j) ≤
      stkDevWidthCost q * ε * stkResWCrit q hn M R hm d certScheduleBaseActual.Mstk r k := by
  intro hn a
  let S := {j : Fin r.pathLen // j ∈ stkResPNew r a} → Band1StateSig certScheduleBaseActual.R0
  let A := stkDevWidthCap q
  let D := (2 : ℝ) ^ (2 * certScheduleBaseActual.Mstk + 1)
  let F := stkDevTurnRate ^ certScheduleBaseActual.Mstk
  let I := ∏ j ∈ stkResPNew r a, stkResIdealFac hn M R r a k j
  let T := stkResWCrit q hn M R hm d certScheduleBaseActual.Mstk r k
  have hA := stkDevWidthCap_nonneg q
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF : 0 ≤ F := pow_nonneg (zero_le_one.trans stkDevTurnRate_ge) _
  have hI : 0 ≤ I := Finset.prod_nonneg fun j _ => stkDevIdeal_nonneg hn r a k j
  have ht := (stkDev_width_interval (R := R) q hn3 hM hDiv hSize hnSize hm hk r).1
  have hv := stkResVScale_nonneg hn M R hm d certScheduleBaseActual.Mstk r k
  have hT : 0 ≤ T := (mul_nonneg (stkDevTime_nonneg hn3 q r.pathLen k) hv).trans ht
  have hq : (∏ i ∈ r.template.nonRootOpenSlots,
        concreteQSlCell hn M R a (band3RegionResCell (r.template.region i))) ≤
      D * (∏ i ∈ r.template.nonRootOpenSlots,
        concreteQSlCell hn M R k (band3RegionResCell (r.template.region i))) := by
    have hc : r.template.nonRootOpenSlots.card ≤ 2 * certScheduleBaseActual.Mstk + 1 :=
      (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r.len.2) 1)

    refine (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun i _ =>
      hQ (band3RegionResCell (r.template.region i)))).trans ?_
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hc)
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hs := stkDev_scale_change hn hm r hq
  have hy := stkDev_ratio_gain hn hM hDiv hSize hnSize hnDen r he ha hak hk hne hε hε1 hgap
  have hall : ∀ τ : S, stkResWCrit q hn M R hm d certScheduleBaseActual.Mstk (stkResParentIdx r a τ) a * I ≤
      A*D*F*ε*T := by
    intro τ
    have hw := (stkDev_width_interval (R := R) q hn3 hM hDiv hSize hnSize hm
      (hak.trans hk) (stkResParentIdx r a τ)).2
    exact stkDev_width_mul hw (stkDev_ideal_scale hn hm r a k τ) hs hy
      (stkDevTime_mono hn3 q r.pathLen hak) ht hA hD hF hε hI
      (Finset.prod_nonneg fun _ _ => stkDevRatio_nonneg r _ _ _) hv (stkDevTime_nonneg hn3 q r.pathLen a)
  have hprod : 0 ≤ A*D*F*ε*T := mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hA hD) hF) hε) hT
  rw [mul_assoc,Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun τ _ => hall τ)) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (stkDev_card_sig r a) hprod) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  dsimp only [stkDevWidthCost,A,D,F,T]; ring

end NoThreeInLine.Closure
