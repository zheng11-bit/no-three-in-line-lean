import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import NoThreeInLine.Defs
import NoThreeInLine.Continuum.Schedule
import NoThreeInLine.Continuum.RadonBridge

/-!
# Proposition 2.1: Complete Mathlib `intervalIntegral` Proof of the Phase-1 Thin-Slice Bound

Proves **Proposition 2.1** (`phase1_thinslice_real`) from Section 2.1 of the manuscript with
zero improper integrals and zero `sorry`:
For any `0 < y₀ ≤ 1`, `0 < d₁`, `2 ≤ K₁`, `δ = y₀ / K₁`, `1 ≤ j ≤ K₁`, `h = j * δ`,
and every `(x, y) ∈ [0, 1] × [(j - 1) δ, j δ]`,
```
  alphaRho (phase1Density d₁ h) x y ≤ (6 * d₁² * y₀ / π²) * (1 + (ln K₁ + 3) / K₁).
```
Combining with `phase1_M400_numeric_lt_one` and `alphaRho_scaled_lt_one_sub_certEps0` yields
**`phase1_M400_complete`**: every point in every one of the `K₁ = 10,000` Phase-1 thin slices
of our scaled `M = 400` schedule strictly obeys `alphaRho < 1 - certEps0`!
-/

namespace NoThreeInLine.Continuum

open MeasureTheory intervalIntegral

/-! ### 1. Exact Phase-1 Chord Integrals `pH` and `pV` -/

lemma pH_phase1_pos {d₁ h x y s : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hyh : y ≤ h) (hh1 : h ≤ 1) (hs : 0 < s) :
    pH (phase1Density d₁ h) x y s = d₁ * (min x (y / s) + min (1 - x) ((h - y) / s)) := by
  unfold pH
  set a := max 0 (x - y / s)
  set b := min 1 (x + (h - y) / s)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hax : a ≤ x := max_le hx0 (by have : 0 ≤ y / s := div_nonneg hy0 hs.le; linarith)
  have hxb : x ≤ b := le_min hx1 (by have : 0 ≤ (h - y) / s := div_nonneg (by linarith) hs.le; linarith)
  have hab : a ≤ b := le_trans hax hxb
  have hFun : ∀ t : ℝ, 0 ≤ t ∧ t ≤ 1 →
      extendZero (phase1Density d₁ h) (t, y + s * (t - x)) =
      if a ≤ t ∧ t ≤ b then d₁ else 0 := by
    intro t ⟨ht0, ht1⟩
    unfold extendZero phase1Density
    dsimp only
    have hCond : (0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ y + s * (t - x) ∧ y + s * (t - x) ≤ 1) ∧ y + s * (t - x) ≤ h ↔
        a ≤ t ∧ t ≤ b := by
      constructor
      · rintro ⟨⟨_, _, hlo, _⟩, hhi⟩
        refine ⟨max_le ht0 ?_, le_min ht1 ?_⟩
        · have : x - t ≤ y / s := (le_div_iff₀ hs).mpr (by linarith)
          linarith
        · have : t - x ≤ (h - y) / s := (le_div_iff₀ hs).mpr (by linarith)
          linarith
      · rintro ⟨hlo, hhi⟩
        have h1 : x - y / s ≤ t := le_trans (le_max_right _ _) hlo
        have h2 : t ≤ x + (h - y) / s := le_trans hhi (min_le_right _ _)
        have hlo' : 0 ≤ y + s * (t - x) := by
          have hsub : x - t ≤ y / s := by linarith
          have hmul := (le_div_iff₀ hs).mp hsub
          linarith
        have hhi' : y + s * (t - x) ≤ h := by
          have hsub : t - x ≤ (h - y) / s := by linarith
          have hmul := (le_div_iff₀ hs).mp hsub
          linarith
        exact ⟨⟨ht0, ht1, hlo', le_trans hhi' hh1⟩, hhi'⟩
    by_cases hA : a ≤ t ∧ t ≤ b
    · have hB := hCond.mpr hA
      rw [if_pos hB.1, if_pos hB.2, if_pos hA]
    · rw [if_neg hA]
      by_cases h1 : 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ y + s * (t - x) ∧ y + s * (t - x) ≤ 1
      · rw [if_pos h1]
        have h2 : ¬ (y + s * (t - x) ≤ h) := fun hh => hA (hCond.mp ⟨h1, hh⟩)
        rw [if_neg h2]
      · rw [if_neg h1]
  have hIntEq : ∫ t in (0 : ℝ)..1, extendZero (phase1Density d₁ h) (t, y + s * (t - x)) =
      ∫ t in (0 : ℝ)..1, (if a ≤ t ∧ t ≤ b then d₁ else 0) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact hFun t ht
  rw [hIntEq, integral_ite_Icc_zero_one d₁ a b ha0 hab hb1]
  congr 1
  have hLeft : x - a = min x (y / s) := by
    dsimp only [a]
    rcases le_total 0 (x - y / s) with h0 | h0
    · rw [max_eq_right h0, min_eq_right (by linarith)]; ring
    · rw [max_eq_left h0, min_eq_left (by linarith)]; ring
  have hRight : b - x = min (1 - x) ((h - y) / s) := by
    dsimp only [b]
    rcases le_total 1 (x + (h - y) / s) with h0 | h0
    · rw [min_eq_left h0, min_eq_left (by linarith)]
    · rw [min_eq_right h0, min_eq_right (by linarith)]; ring
  linarith

lemma pH_phase1_neg {d₁ h x y s : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hyh : y ≤ h) (hh1 : h ≤ 1) (hs : 0 < s) :
    pH (phase1Density d₁ h) x y (-s) = d₁ * (min (1 - x) (y / s) + min x ((h - y) / s)) := by
  have hRefl : pH (phase1Density d₁ h) x y (-s) = pH (phase1Density d₁ h) (1 - x) y s := by
    unfold pH
    have hSub := intervalIntegral.integral_comp_sub_left
      (fun t => extendZero (phase1Density d₁ h) (t, y + (-s) * (t - x))) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hSub
    rw [← hSub]
    apply intervalIntegral.integral_congr
    intro t _
    unfold extendZero phase1Density
    dsimp only
    have hY : y + (-s) * (1 - t - x) = y + s * (t - (1 - x)) := by ring
    rw [hY]
    have hIff : (0 ≤ 1 - t ∧ 1 - t ≤ 1 ∧ 0 ≤ y + s * (t - (1 - x)) ∧ y + s * (t - (1 - x)) ≤ 1) ↔
        (0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ y + s * (t - (1 - x)) ∧ y + s * (t - (1 - x)) ≤ 1) := by
      constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨by linarith, by linarith, c, d⟩
    simp only [hIff]
  rw [hRefl, pH_phase1_pos (by linarith) (by linarith) hy0 hyh hh1 hs]
  ring_nf

lemma pV_phase1_pos {d₁ h x y s : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hyh : y ≤ h) (hh1 : h ≤ 1) (hs : 0 < s) :
    pV (phase1Density d₁ h) x y s = d₁ * (min y (x / s) + min (h - y) ((1 - x) / s)) := by
  unfold pV
  set a := max 0 (y - x / s)
  set b := min h (y + (1 - x) / s)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := le_trans (min_le_left _ _) hh1
  have hay : a ≤ y := max_le hy0 (by have : 0 ≤ x / s := div_nonneg hx0 hs.le; linarith)
  have hyb : y ≤ b := le_min hyh (by have : 0 ≤ (1 - x) / s := div_nonneg (by linarith) hs.le; linarith)
  have hab : a ≤ b := le_trans hay hyb
  have hFun : ∀ t : ℝ, 0 ≤ t ∧ t ≤ 1 →
      extendZero (phase1Density d₁ h) (x + s * (t - y), t) =
      if a ≤ t ∧ t ≤ b then d₁ else 0 := by
    intro t ⟨ht0, ht1⟩
    unfold extendZero phase1Density
    dsimp only
    have hCond : (0 ≤ x + s * (t - y) ∧ x + s * (t - y) ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1) ∧ t ≤ h ↔
        a ≤ t ∧ t ≤ b := by
      constructor
      · rintro ⟨⟨hlo, hhi, _, _⟩, hth⟩
        refine ⟨max_le ht0 ?_, le_min hth ?_⟩
        · have : y - t ≤ x / s := (le_div_iff₀ hs).mpr (by linarith)
          linarith
        · have : t - y ≤ (1 - x) / s := (le_div_iff₀ hs).mpr (by linarith)
          linarith
      · rintro ⟨hlo, hhi⟩
        have h1 : y - x / s ≤ t := le_trans (le_max_right _ _) hlo
        have h2 : t ≤ y + (1 - x) / s := le_trans hhi (min_le_right _ _)
        have hth : t ≤ h := le_trans hhi (min_le_left _ _)
        have hlo' : 0 ≤ x + s * (t - y) := by
          have hsub : y - t ≤ x / s := by linarith
          have hmul := (le_div_iff₀ hs).mp hsub
          linarith
        have hhi' : x + s * (t - y) ≤ 1 := by
          have hsub : t - y ≤ (1 - x) / s := by linarith
          have hmul := (le_div_iff₀ hs).mp hsub
          linarith
        exact ⟨⟨hlo', hhi', ht0, ht1⟩, hth⟩
    by_cases hA : a ≤ t ∧ t ≤ b
    · have hB := hCond.mpr hA
      rw [if_pos hB.1, if_pos hB.2, if_pos hA]
    · rw [if_neg hA]
      by_cases h1 : 0 ≤ x + s * (t - y) ∧ x + s * (t - y) ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1
      · rw [if_pos h1]
        have h2 : ¬ (t ≤ h) := fun hh => hA (hCond.mp ⟨h1, hh⟩)
        rw [if_neg h2]
      · rw [if_neg h1]
  have hIntEq : ∫ t in (0 : ℝ)..1, extendZero (phase1Density d₁ h) (x + s * (t - y), t) =
      ∫ t in (0 : ℝ)..1, (if a ≤ t ∧ t ≤ b then d₁ else 0) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact hFun t ht
  rw [hIntEq, integral_ite_Icc_zero_one d₁ a b ha0 hab hb1]
  congr 1
  have hLeft : y - a = min y (x / s) := by
    dsimp only [a]
    rcases le_total 0 (y - x / s) with h0 | h0
    · rw [max_eq_right h0, min_eq_right (by linarith)]; ring
    · rw [max_eq_left h0, min_eq_left (by linarith)]; ring
  have hRight : b - y = min (h - y) ((1 - x) / s) := by
    dsimp only [b]
    rcases le_total h (y + (1 - x) / s) with h0 | h0
    · rw [min_eq_left h0, min_eq_left (by linarith)]
    · rw [min_eq_right h0, min_eq_right (by linarith)]; ring
  linarith

lemma pV_phase1_neg {d₁ h x y s : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hyh : y ≤ h) (hh1 : h ≤ 1) (hs : 0 < s) :
    pV (phase1Density d₁ h) x y (-s) = d₁ * (min y ((1 - x) / s) + min (h - y) (x / s)) := by
  have hRefl : pV (phase1Density d₁ h) x y (-s) = pV (phase1Density d₁ h) (1 - x) y s := by
    unfold pV
    apply intervalIntegral.integral_congr
    intro t _
    unfold extendZero phase1Density
    dsimp only
    have hIff : (0 ≤ x + (-s) * (t - y) ∧ x + (-s) * (t - y) ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1) ↔
        (0 ≤ (1 - x) + s * (t - y) ∧ (1 - x) + s * (t - y) ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1) := by
      constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨by linarith, by linarith, c, d⟩
    simp only [hIff]
  rw [hRefl, pV_phase1_pos (by linarith) (by linarith) hy0 hyh hh1 hs]
  ring_nf

/-! ### 2. Exact Finite `[0, 1]` Integrals of `min` Products (Zero Improper Integrals!) -/

lemma integral_inv_sq_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in a..b, (s ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
  have hDeriv : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => -x⁻¹) ((s ^ 2)⁻¹) s := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hsNe : s ≠ 0 := (lt_of_lt_of_le ha hs.1).ne'
    have h : HasDerivAt (fun x : ℝ => -(x⁻¹)) (-(-(s ^ 2)⁻¹)) s :=
      (hasDerivAt_inv hsNe).neg
    convert h using 1; ring
  have hInt : IntervalIntegrable (fun s : ℝ => (s ^ 2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hsNe : s ≠ 0 := (lt_of_lt_of_le ha hs.1).ne'
    exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hsNe)).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt
  linarith

lemma intervalIntegrable_min_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s : ℝ => min a (b / s)) volume 0 1 := by
  by_cases hba : b ≤ a
  · by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := le_antisymm hba hb
      subst hb0
      have hFun : (fun s : ℝ => min (0 : ℝ) (0 / s)) = fun _ => 0 := by ext s; simp
      rw [hFun]; exact intervalIntegrable_const
    · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      set c := b / a
      have hc0 : 0 ≤ c := div_nonneg hb haPos.le
      have hc1 : c ≤ 1 := (div_le_one haPos).mpr hba
      apply IntervalIntegrable.trans (b := c)
      · apply (intervalIntegrable_const (c := a)).congr_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
        rw [Set.uIoc_of_le hc0] at hs
        have hLe : a ≤ b / s := (le_div_iff₀ hs.1).mpr (by have := (le_div_iff₀ haPos).mp hs.2; linarith)
        exact (min_eq_left hLe).symm
      · by_cases hb0 : b = 0
        · subst hb0
          have hcEq : c = 0 := by dsimp only [c]; simp
          rw [hcEq]
          apply (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
          simp [min_eq_right ha]
        · have hbPos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          have hcPos : 0 < c := div_pos hbPos haPos
          have hCont : ContinuousOn (fun s : ℝ => b / s) (Set.uIcc c 1) := by
            intro s hs
            rw [Set.uIcc_of_le hc1] at hs
            have hsNe : s ≠ 0 := (lt_of_lt_of_le hcPos hs.1).ne'
            exact (continuousAt_const.div continuousAt_id hsNe).continuousWithinAt
          apply hCont.intervalIntegrable.congr_ae
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
          rw [Set.uIoc_of_le hc1] at hs
          have hsPos : 0 < s := lt_trans hcPos hs.1
          have hGe : b / s ≤ a := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ haPos).mp hs.1.le; linarith)
          exact (min_eq_right hGe).symm
  · apply (intervalIntegrable_const (c := a)).congr_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have hLe : a ≤ b / s := (le_div_iff₀ hs.1).mpr (by nlinarith [hs.2])
    exact (min_eq_left hLe).symm

lemma integral_min_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    (∫ s in (0 : ℝ)..1, (min a (b / s)) ^ 2) + (∫ s in (0 : ℝ)..1, (min b (a / s)) ^ 2) = 2 * a * b := by
  by_cases hb0 : b = 0
  · subst hb0
    have h1 : (fun s : ℝ => (min a (0 / s)) ^ 2) = fun _ => 0 := by ext s; simp [min_eq_right ha]
    have hI2 : ∫ s in (0 : ℝ)..1, (min (0 : ℝ) (a / s)) ^ 2 = ∫ _s in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with s hs
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have h0 : min (0 : ℝ) (a / s) = 0 := min_eq_left (div_nonneg ha hs.1.le)
      rw [h0]; ring
    rw [h1, hI2]; simp
  · have hbPos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have haPos : 0 < a := lt_of_lt_of_le hbPos hba
    set c := b / a
    have hcPos : 0 < c := div_pos hbPos haPos
    have hc1 : c ≤ 1 := (div_le_one haPos).mpr hba
    have hI1_left : ∫ s in (0 : ℝ)..c, (min a (b / s)) ^ 2 = a * b := by
      have hEq : ∫ s in (0 : ℝ)..c, (min a (b / s)) ^ 2 = ∫ _s in (0 : ℝ)..c, a ^ 2 := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with s hs
        rw [Set.uIoc_of_le hcPos.le] at hs
        have hLe : a ≤ b / s := (le_div_iff₀ hs.1).mpr (by have := (le_div_iff₀ haPos).mp hs.2; linarith)
        rw [min_eq_left hLe]
      rw [hEq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      dsimp only [c]; field_simp [haPos.ne']
    have hI1_right : ∫ s in c..1, (min a (b / s)) ^ 2 = a * b - b ^ 2 := by
      have hEq : ∫ s in c..1, (min a (b / s)) ^ 2 = ∫ s in c..1, b ^ 2 * (s ^ 2)⁻¹ := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with s hs
        rw [Set.uIoc_of_le hc1] at hs
        have hsPos : 0 < s := lt_trans hcPos hs.1
        have hGe : b / s ≤ a := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ haPos).mp hs.1.le; linarith)
        rw [min_eq_right hGe, div_eq_mul_inv, mul_pow, inv_pow]
      rw [hEq, intervalIntegral.integral_const_mul, integral_inv_sq_pos hcPos hc1]
      dsimp only [c]; field_simp [haPos.ne', hbPos.ne']
    have hInt1L : IntervalIntegrable (fun s : ℝ => (min a (b / s)) ^ 2) volume 0 c := by
      apply (intervalIntegrable_const (c := a ^ 2)).congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le hcPos.le] at hs
      have hLe : a ≤ b / s := (le_div_iff₀ hs.1).mpr (by have := (le_div_iff₀ haPos).mp hs.2; linarith)
      rw [min_eq_left hLe]
    have hInt1R : IntervalIntegrable (fun s : ℝ => (min a (b / s)) ^ 2) volume c 1 := by
      have hCont : ContinuousOn (fun s : ℝ => (b / s) ^ 2) (Set.uIcc c 1) := by
        intro s hs
        rw [Set.uIcc_of_le hc1] at hs
        have hsNe : s ≠ 0 := (lt_of_lt_of_le hcPos hs.1).ne'
        exact ((continuousAt_const.div continuousAt_id hsNe).pow 2).continuousWithinAt
      apply hCont.intervalIntegrable.congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le hc1] at hs
      have hsPos : 0 < s := lt_trans hcPos hs.1
      have hGe : b / s ≤ a := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ haPos).mp hs.1.le; linarith)
      rw [min_eq_right hGe]
    have hI1 : ∫ s in (0 : ℝ)..1, (min a (b / s)) ^ 2 = 2 * a * b - b ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hInt1L hInt1R, hI1_left, hI1_right]; ring
    have hI2 : ∫ s in (0 : ℝ)..1, (min b (a / s)) ^ 2 = b ^ 2 := by
      have hEq : ∫ s in (0 : ℝ)..1, (min b (a / s)) ^ 2 = ∫ _s in (0 : ℝ)..1, b ^ 2 := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with s hs
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        have hLe : b ≤ a / s := (le_div_iff₀ hs.1).mpr (by nlinarith [hs.2])
        rw [min_eq_left hLe]
      rw [hEq]; simp
    linarith

lemma integral_min_sq_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ s in (0 : ℝ)..1, (min a (b / s)) ^ 2) + (∫ s in (0 : ℝ)..1, (min b (a / s)) ^ 2) = 2 * a * b := by
  rcases le_total b a with h | h
  · exact integral_min_sq_le ha hb h
  · rw [add_comm, integral_min_sq_le hb ha h]; ring

/-- Exact cross-term identity (Eq. (49) of Proposition 2.1) via finite `[0, 1]` integrals:
    for `a, b, y, η > 0`,
    `∫_0^1 min(a, y/s) min(b, η/s) ds + ∫_0^1 min(y, a/s) min(η, b/s) ds = m * (2 + log(M / m))`
    where `m = min(a η, b y)` and `M = max(a η, b y)`. -/
lemma integral_min_cross_ordered {a b y η : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) (hη : 0 < η)
    (hOrd : η / b ≤ y / a) :
    (∫ s in (0 : ℝ)..1, min a (y / s) * min b (η / s)) +
    (∫ s in (0 : ℝ)..1, min y (a / s) * min η (b / s)) =
    (a * η) * (2 + Real.log ((b * y) / (a * η))) := by
  set s₁ := η / b
  set s₂ := y / a
  have hs1Pos : 0 < s₁ := div_pos hη hb
  have hs2Pos : 0 < s₂ := div_pos hy ha
  have hs12 : s₁ ≤ s₂ := hOrd
  have hRatio : s₂ / s₁ = (b * y) / (a * η) := by
    dsimp only [s₁, s₂]; field_simp [ha.ne', hb.ne', hη.ne']
  -- Three finite sub-cases depending on where 1 lies relative to s₁ ≤ s₂
  by_cases hCase1 : s₂ ≤ 1
  · -- Case 1: 0 < s₁ ≤ s₂ ≤ 1
    have hs1_le1 : s₁ ≤ 1 := le_trans hs12 hCase1
    have hF1_1 : ∫ s in (0 : ℝ)..s₁, min a (y / s) * min b (η / s) = a * η := by
      have hEq : ∫ s in (0 : ℝ)..s₁, min a (y / s) * min b (η / s) = ∫ _s in (0 : ℝ)..s₁, a * b := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with s hs
        rw [Set.uIoc_of_le hs1Pos.le] at hs
        have hA : a ≤ y / s := (le_div_iff₀ hs.1).mpr (by have := (le_div_iff₀ ha).mp (le_trans hs.2 hs12); linarith)
        have hB : b ≤ η / s := (le_div_iff₀ hs.1).mpr (by have := (le_div_iff₀ hb).mp hs.2; linarith)
        rw [min_eq_left hA, min_eq_left hB]
      rw [hEq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      dsimp only [s₁]; field_simp [hb.ne']
    have hF1_2 : ∫ s in s₁..s₂, min a (y / s) * min b (η / s) = a * η * Real.log (s₂ / s₁) := by
      have hEq : ∫ s in s₁..s₂, min a (y / s) * min b (η / s) = ∫ s in s₁..s₂, (a * η) * s⁻¹ := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with s hs
        rw [Set.uIoc_of_le hs12] at hs
        have hsPos : 0 < s := lt_trans hs1Pos hs.1
        have hA : a ≤ y / s := (le_div_iff₀ hsPos).mpr (by have := (le_div_iff₀ ha).mp hs.2; linarith)
        have hB : η / s ≤ b := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ hb).mp hs.1.le; linarith)
        rw [min_eq_left hA, min_eq_right hB]; ring
      rw [hEq, intervalIntegral.integral_const_mul, integral_inv_of_pos hs1Pos hs2Pos]
    have hF1_3 : ∫ s in s₂..1, min a (y / s) * min b (η / s) = a * η - y * η := by
      have hEq : ∫ s in s₂..1, min a (y / s) * min b (η / s) = ∫ s in s₂..1, (y * η) * (s ^ 2)⁻¹ := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with s hs
        rw [Set.uIoc_of_le hCase1] at hs
        have hsPos : 0 < s := lt_trans hs2Pos hs.1
        have hA : y / s ≤ a := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ ha).mp hs.1.le; linarith)
        have hB : η / s ≤ b := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ hb).mp (le_trans hs12 hs.1.le); linarith)
        rw [min_eq_right hA, min_eq_right hB]; ring
      rw [hEq, intervalIntegral.integral_const_mul, integral_inv_sq_pos hs2Pos hCase1]
      dsimp only [s₂]; field_simp [ha.ne', hy.ne']
    have hInt1 : IntervalIntegrable (fun s : ℝ => min a (y / s) * min b (η / s)) volume 0 s₁ := by
      apply (intervalIntegrable_const (c := a * b)).congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le hs1Pos.le] at hs
      have hA : a ≤ y / s := (le_div_iff₀ hs.1).mpr (by have := (le_div_iff₀ ha).mp (le_trans hs.2 hs12); linarith)
      have hB : b ≤ η / s := (le_div_iff₀ hs.1).mpr (by have := (le_div_iff₀ hb).mp hs.2; linarith)
      rw [min_eq_left hA, min_eq_left hB]
    have hInt2 : IntervalIntegrable (fun s : ℝ => min a (y / s) * min b (η / s)) volume s₁ s₂ := by
      have hC : ContinuousOn (fun s : ℝ => (a * η) * s⁻¹) (Set.uIcc s₁ s₂) := by
        intro s hs; rw [Set.uIcc_of_le hs12] at hs
        exact (continuousAt_const.mul (continuousAt_id.inv₀ (lt_of_lt_of_le hs1Pos hs.1).ne')).continuousWithinAt
      apply hC.intervalIntegrable.congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le hs12] at hs
      have hsPos : 0 < s := lt_trans hs1Pos hs.1
      have hA : a ≤ y / s := (le_div_iff₀ hsPos).mpr (by have := (le_div_iff₀ ha).mp hs.2; linarith)
      have hB : η / s ≤ b := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ hb).mp hs.1.le; linarith)
      rw [min_eq_left hA, min_eq_right hB]; ring
    have hInt3 : IntervalIntegrable (fun s : ℝ => min a (y / s) * min b (η / s)) volume s₂ 1 := by
      have hC : ContinuousOn (fun s : ℝ => (y * η) * (s ^ 2)⁻¹) (Set.uIcc s₂ 1) := by
        intro s hs; rw [Set.uIcc_of_le hCase1] at hs
        exact (continuousAt_const.mul ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (lt_of_lt_of_le hs2Pos hs.1).ne'))).continuousWithinAt
      apply hC.intervalIntegrable.congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le hCase1] at hs
      have hsPos : 0 < s := lt_trans hs2Pos hs.1
      have hA : y / s ≤ a := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ ha).mp hs.1.le; linarith)
      have hB : η / s ≤ b := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ hb).mp (le_trans hs12 hs.1.le); linarith)
      rw [min_eq_right hA, min_eq_right hB]; ring
    have hFirst : ∫ s in (0 : ℝ)..1, min a (y / s) * min b (η / s) =
        2 * (a * η) + a * η * Real.log (s₂ / s₁) - y * η := by
      have h12 := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
      have h123 := intervalIntegral.integral_add_adjacent_intervals (hInt1.trans hInt2) hInt3
      rw [← h123, ← h12, hF1_1, hF1_2, hF1_3]; ring
    have hSecond : ∫ s in (0 : ℝ)..1, min y (a / s) * min η (b / s) = y * η := by
      have hEq : ∫ s in (0 : ℝ)..1, min y (a / s) * min η (b / s) = ∫ _s in (0 : ℝ)..1, y * η := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with s hs
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        have hA : y ≤ a / s := (le_div_iff₀ hs.1).mpr (by have := (div_le_one ha).mp hCase1; nlinarith [hs.2])
        have hB : η ≤ b / s := (le_div_iff₀ hs.1).mpr (by have := (div_le_one hb).mp hs1_le1; nlinarith [hs.2])
        rw [min_eq_left hA, min_eq_left hB]
      rw [hEq]; simp
    rw [hFirst, hSecond, hRatio]; ring
  · push Not at hCase1
    by_cases hCase2 : s₁ ≤ 1
    · -- Case 2: 0 < s₁ ≤ 1 < s₂ (so 0 < 1/s₂ < 1 ≤ 1/s₁)
      have hF1_1 : ∫ s in (0 : ℝ)..s₁, min a (y / s) * min b (η / s) = a * η := by
        have hEq : ∫ s in (0 : ℝ)..s₁, min a (y / s) * min b (η / s) = ∫ _s in (0 : ℝ)..s₁, a * b := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with s hs
          rw [Set.uIoc_of_le hs1Pos.le] at hs
          have hA : a ≤ y / s := (le_div_iff₀ hs.1).mpr (by have := (le_div_iff₀ ha).mp (le_trans hs.2 hs12); linarith)
          have hB : b ≤ η / s := (le_div_iff₀ hs.1).mpr (by have := (le_div_iff₀ hb).mp hs.2; linarith)
          rw [min_eq_left hA, min_eq_left hB]
        rw [hEq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        dsimp only [s₁]; field_simp [hb.ne']
      have hF1_2 : ∫ s in s₁..1, min a (y / s) * min b (η / s) = a * η * Real.log (1 / s₁) := by
        have hEq : ∫ s in s₁..1, min a (y / s) * min b (η / s) = ∫ s in s₁..1, (a * η) * s⁻¹ := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with s hs
          rw [Set.uIoc_of_le hCase2] at hs
          have hsPos : 0 < s := lt_trans hs1Pos hs.1
          have hA : a ≤ y / s := (le_div_iff₀ hsPos).mpr (by have := (le_div_iff₀ ha).mp (le_trans hs.2 hCase1.le); linarith)
          have hB : η / s ≤ b := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ hb).mp hs.1.le; linarith)
          rw [min_eq_left hA, min_eq_right hB]; ring
        rw [hEq, intervalIntegral.integral_const_mul, integral_inv_of_pos hs1Pos one_pos]
      have hInt1 : IntervalIntegrable (fun s : ℝ => min a (y / s) * min b (η / s)) volume 0 s₁ := by
        apply (intervalIntegrable_const (c := a * b)).congr_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
        rw [Set.uIoc_of_le hs1Pos.le] at hs
        have hA : a ≤ y / s := (le_div_iff₀ hs.1).mpr (by have := (le_div_iff₀ ha).mp (le_trans hs.2 hs12); linarith)
        have hB : b ≤ η / s := (le_div_iff₀ hs.1).mpr (by have := (le_div_iff₀ hb).mp hs.2; linarith)
        rw [min_eq_left hA, min_eq_left hB]
      have hInt2 : IntervalIntegrable (fun s : ℝ => min a (y / s) * min b (η / s)) volume s₁ 1 := by
        have hC : ContinuousOn (fun s : ℝ => (a * η) * s⁻¹) (Set.uIcc s₁ 1) := by
          intro s hs; rw [Set.uIcc_of_le hCase2] at hs
          exact (continuousAt_const.mul (continuousAt_id.inv₀ (lt_of_lt_of_le hs1Pos hs.1).ne')).continuousWithinAt
        apply hC.intervalIntegrable.congr_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
        rw [Set.uIoc_of_le hCase2] at hs
        have hsPos : 0 < s := lt_trans hs1Pos hs.1
        have hA : a ≤ y / s := (le_div_iff₀ hsPos).mpr (by have := (le_div_iff₀ ha).mp (le_trans hs.2 hCase1.le); linarith)
        have hB : η / s ≤ b := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ hb).mp hs.1.le; linarith)
        rw [min_eq_left hA, min_eq_right hB]; ring
      have hFirst : ∫ s in (0 : ℝ)..1, min a (y / s) * min b (η / s) =
          a * η + a * η * Real.log (1 / s₁) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2, hF1_1, hF1_2]
      -- Second integral splits at t₁ = a / y = 1 / s₂ < 1
      set t₁ := a / y
      have ht1Pos : 0 < t₁ := div_pos ha hy
      have ht1Le1 : t₁ ≤ 1 := by
        dsimp only [t₁]; rw [div_le_one hy]; exact ((one_lt_div ha).mp hCase1).le
      have hS_1 : ∫ s in (0 : ℝ)..t₁, min y (a / s) * min η (b / s) = a * η := by
        have hEq : ∫ s in (0 : ℝ)..t₁, min y (a / s) * min η (b / s) = ∫ _s in (0 : ℝ)..t₁, y * η := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with s hs
          rw [Set.uIoc_of_le ht1Pos.le] at hs
          have hA : y ≤ a / s := (le_div_iff₀ hs.1).mpr (by have := (le_div_iff₀ hy).mp hs.2; linarith)
          have hB : η ≤ b / s := (le_div_iff₀ hs.1).mpr (by have := (div_le_one hb).mp hCase2; nlinarith [le_trans hs.2 ht1Le1])
          rw [min_eq_left hA, min_eq_left hB]
        rw [hEq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        dsimp only [t₁]; field_simp [hy.ne']
      have hS_2 : ∫ s in t₁..1, min y (a / s) * min η (b / s) = a * η * Real.log (1 / t₁) := by
        have hEq : ∫ s in t₁..1, min y (a / s) * min η (b / s) = ∫ s in t₁..1, (a * η) * s⁻¹ := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with s hs
          rw [Set.uIoc_of_le ht1Le1] at hs
          have hsPos : 0 < s := lt_trans ht1Pos hs.1
          have hA : a / s ≤ y := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ hy).mp hs.1.le; linarith)
          have hB : η ≤ b / s := (le_div_iff₀ hsPos).mpr (by have := (div_le_one hb).mp hCase2; nlinarith [hs.2])
          rw [min_eq_right hA, min_eq_left hB]; ring
        rw [hEq, intervalIntegral.integral_const_mul, integral_inv_of_pos ht1Pos one_pos]
      have hIntS1 : IntervalIntegrable (fun s : ℝ => min y (a / s) * min η (b / s)) volume 0 t₁ := by
        apply (intervalIntegrable_const (c := y * η)).congr_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
        rw [Set.uIoc_of_le ht1Pos.le] at hs
        have hA : y ≤ a / s := (le_div_iff₀ hs.1).mpr (by have := (le_div_iff₀ hy).mp hs.2; linarith)
        have hB : η ≤ b / s := (le_div_iff₀ hs.1).mpr (by have := (div_le_one hb).mp hCase2; nlinarith [le_trans hs.2 ht1Le1])
        rw [min_eq_left hA, min_eq_left hB]
      have hIntS2 : IntervalIntegrable (fun s : ℝ => min y (a / s) * min η (b / s)) volume t₁ 1 := by
        have hC : ContinuousOn (fun s : ℝ => (a * η) * s⁻¹) (Set.uIcc t₁ 1) := by
          intro s hs; rw [Set.uIcc_of_le ht1Le1] at hs
          exact (continuousAt_const.mul (continuousAt_id.inv₀ (lt_of_lt_of_le ht1Pos hs.1).ne')).continuousWithinAt
        apply hC.intervalIntegrable.congr_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
        rw [Set.uIoc_of_le ht1Le1] at hs
        have hsPos : 0 < s := lt_trans ht1Pos hs.1
        have hA : a / s ≤ y := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ hy).mp hs.1.le; linarith)
        have hB : η ≤ b / s := (le_div_iff₀ hsPos).mpr (by have := (div_le_one hb).mp hCase2; nlinarith [hs.2])
        rw [min_eq_right hA, min_eq_left hB]; ring
      have hSecond : ∫ s in (0 : ℝ)..1, min y (a / s) * min η (b / s) =
          a * η + a * η * Real.log (1 / t₁) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hIntS1 hIntS2, hS_1, hS_2]
      have hLogAdd : Real.log (1 / s₁) + Real.log (1 / t₁) = Real.log ((b * y) / (a * η)) := by
        rw [← Real.log_mul (div_pos one_pos hs1Pos).ne' (div_pos one_pos ht1Pos).ne']
        congr 1; dsimp only [s₁, t₁]; field_simp [ha.ne', hb.ne', hy.ne', hη.ne']
      rw [hFirst, hSecond]
      linear_combination (a * η) * hLogAdd
    · -- Case 3: 1 < s₁ ≤ s₂ ⇒ 0 < a/y ≤ b/η < 1! Symmetric to Case 1 by swapping (a, b) ↔ (y, η) and (a ↔ b, y ↔ η)!
      push Not at hCase2
      -- Notice (b/η) ≤ (a/y) is FALSE; actually a/y ≤ b/η < 1!
      -- Apply Case 1 with (a' := η, b' := y, y' := b, η' := a):
      -- Then η'/b' = a/y ≤ b/η = y'/a' < 1!
      have htOrd : a / y ≤ b / η := by
        rw [div_le_div_iff₀ hy hη]
        have := (div_le_div_iff₀ hb ha).mp hs12
        linarith
      have htLe1 : b / η ≤ 1 := by
        rw [div_le_one hη]; exact ((one_lt_div hb).mp hCase2).le
      -- Swap factors inside each integral so Case 1 applies verbatim!
      have hSwap1 : (∫ s in (0 : ℝ)..1, min a (y / s) * min b (η / s)) =
          ∫ s in (0 : ℝ)..1, min b (η / s) * min a (y / s) := by
        congr 1; ext s; ring
      have hSwap2 : (∫ s in (0 : ℝ)..1, min y (a / s) * min η (b / s)) =
          ∫ s in (0 : ℝ)..1, min η (b / s) * min y (a / s) := by
        congr 1; ext s; ring
      rw [add_comm, hSwap1, hSwap2]
      -- Now it is Case 1 with (a' = η, b' = y, y' = b, η' = a), s₁' = a/y, s₂' = b/η ≤ 1!
      set u₁ := a / y
      set u₂ := b / η
      have hu1Pos : 0 < u₁ := div_pos ha hy
      have hu2Pos : 0 < u₂ := div_pos hb hη
      have hu1_le1 : u₁ ≤ 1 := le_trans htOrd htLe1
      have hF1_1 : ∫ s in (0 : ℝ)..u₁, min η (b / s) * min y (a / s) = η * a := by
        have hEq : ∫ s in (0 : ℝ)..u₁, min η (b / s) * min y (a / s) = ∫ _s in (0 : ℝ)..u₁, η * y := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with s hs
          rw [Set.uIoc_of_le hu1Pos.le] at hs
          have hA : η ≤ b / s := (le_div_iff₀ hs.1).mpr (by have := (le_div_iff₀ hη).mp (le_trans hs.2 htOrd); linarith)
          have hB : y ≤ a / s := (le_div_iff₀ hs.1).mpr (by have := (le_div_iff₀ hy).mp hs.2; linarith)
          rw [min_eq_left hA, min_eq_left hB]
        rw [hEq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        dsimp only [u₁]; field_simp [hy.ne']
      have hF1_2 : ∫ s in u₁..u₂, min η (b / s) * min y (a / s) = η * a * Real.log (u₂ / u₁) := by
        have hEq : ∫ s in u₁..u₂, min η (b / s) * min y (a / s) = ∫ s in u₁..u₂, (η * a) * s⁻¹ := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with s hs
          rw [Set.uIoc_of_le htOrd] at hs
          have hsPos : 0 < s := lt_trans hu1Pos hs.1
          have hA : η ≤ b / s := (le_div_iff₀ hsPos).mpr (by have := (le_div_iff₀ hη).mp hs.2; linarith)
          have hB : a / s ≤ y := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ hy).mp hs.1.le; linarith)
          rw [min_eq_left hA, min_eq_right hB]; ring
        rw [hEq, intervalIntegral.integral_const_mul, integral_inv_of_pos hu1Pos hu2Pos]
      have hF1_3 : ∫ s in u₂..1, min η (b / s) * min y (a / s) = η * a - b * a := by
        have hEq : ∫ s in u₂..1, min η (b / s) * min y (a / s) = ∫ s in u₂..1, (b * a) * (s ^ 2)⁻¹ := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with s hs
          rw [Set.uIoc_of_le htLe1] at hs
          have hsPos : 0 < s := lt_trans hu2Pos hs.1
          have hA : b / s ≤ η := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ hη).mp hs.1.le; linarith)
          have hB : a / s ≤ y := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ hy).mp (le_trans htOrd hs.1.le); linarith)
          rw [min_eq_right hA, min_eq_right hB]; ring
        rw [hEq, intervalIntegral.integral_const_mul, integral_inv_sq_pos hu2Pos htLe1]
        dsimp only [u₂]; field_simp [hη.ne', hb.ne']
      have hInt1 : IntervalIntegrable (fun s : ℝ => min η (b / s) * min y (a / s)) volume 0 u₁ := by
        apply (intervalIntegrable_const (c := η * y)).congr_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
        rw [Set.uIoc_of_le hu1Pos.le] at hs
        have hA : η ≤ b / s := (le_div_iff₀ hs.1).mpr (by have := (le_div_iff₀ hη).mp (le_trans hs.2 htOrd); linarith)
        have hB : y ≤ a / s := (le_div_iff₀ hs.1).mpr (by have := (le_div_iff₀ hy).mp hs.2; linarith)
        rw [min_eq_left hA, min_eq_left hB]
      have hInt2 : IntervalIntegrable (fun s : ℝ => min η (b / s) * min y (a / s)) volume u₁ u₂ := by
        have hC : ContinuousOn (fun s : ℝ => (η * a) * s⁻¹) (Set.uIcc u₁ u₂) := by
          intro s hs; rw [Set.uIcc_of_le htOrd] at hs
          exact (continuousAt_const.mul (continuousAt_id.inv₀ (lt_of_lt_of_le hu1Pos hs.1).ne')).continuousWithinAt
        apply hC.intervalIntegrable.congr_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
        rw [Set.uIoc_of_le htOrd] at hs
        have hsPos : 0 < s := lt_trans hu1Pos hs.1
        have hA : η ≤ b / s := (le_div_iff₀ hsPos).mpr (by have := (le_div_iff₀ hη).mp hs.2; linarith)
        have hB : a / s ≤ y := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ hy).mp hs.1.le; linarith)
        rw [min_eq_left hA, min_eq_right hB]; ring
      have hInt3 : IntervalIntegrable (fun s : ℝ => min η (b / s) * min y (a / s)) volume u₂ 1 := by
        have hC : ContinuousOn (fun s : ℝ => (b * a) * (s ^ 2)⁻¹) (Set.uIcc u₂ 1) := by
          intro s hs; rw [Set.uIcc_of_le htLe1] at hs
          exact (continuousAt_const.mul ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (lt_of_lt_of_le hu2Pos hs.1).ne'))).continuousWithinAt
        apply hC.intervalIntegrable.congr_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
        rw [Set.uIoc_of_le htLe1] at hs
        have hsPos : 0 < s := lt_trans hu2Pos hs.1
        have hA : b / s ≤ η := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ hη).mp hs.1.le; linarith)
        have hB : a / s ≤ y := (div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ hy).mp (le_trans htOrd hs.1.le); linarith)
        rw [min_eq_right hA, min_eq_right hB]; ring
      have hFirst : ∫ s in (0 : ℝ)..1, min η (b / s) * min y (a / s) =
          2 * (η * a) + η * a * Real.log (u₂ / u₁) - b * a := by
        have h12 := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
        have h123 := intervalIntegral.integral_add_adjacent_intervals (hInt1.trans hInt2) hInt3
        rw [← h123, ← h12, hF1_1, hF1_2, hF1_3]; ring
      have hSecond : ∫ s in (0 : ℝ)..1, min b (η / s) * min a (y / s) = b * a := by
        have hEq : ∫ s in (0 : ℝ)..1, min b (η / s) * min a (y / s) = ∫ _s in (0 : ℝ)..1, b * a := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with s hs
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
          have hA : b ≤ η / s := (le_div_iff₀ hs.1).mpr (by have := (div_le_one hη).mp htLe1; nlinarith [hs.2])
          have hB : a ≤ y / s := (le_div_iff₀ hs.1).mpr (by have := (div_le_one hy).mp hu1_le1; nlinarith [hs.2])
          rw [min_eq_left hA, min_eq_left hB]
        rw [hEq]; simp
      have hURatio : u₂ / u₁ = (b * y) / (a * η) := by
        dsimp only [u₁, u₂]; field_simp [ha.ne', hη.ne', hy.ne']
      rw [hFirst, hSecond, hURatio]; ring

lemma integral_min_cross_pair {a b y η : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) (hη : 0 < η) :
    (∫ s in (0 : ℝ)..1, min a (y / s) * min b (η / s)) +
    (∫ s in (0 : ℝ)..1, min y (a / s) * min η (b / s)) =
    min (a * η) (b * y) * (2 + Real.log (max (a * η) (b * y) / min (a * η) (b * y))) := by
  rcases le_total (η / b) (y / a) with h | h
  · have hMul : a * η ≤ b * y := by
      have := (div_le_div_iff₀ hb ha).mp h; linarith
    rw [min_eq_left hMul, max_eq_right hMul]
    exact integral_min_cross_ordered ha hb hy hη h
  · have hMul : b * y ≤ a * η := by
      have := (div_le_div_iff₀ ha hb).mp h; linarith
    rw [min_eq_right hMul, max_eq_left hMul]
    have h1 : (∫ s in (0 : ℝ)..1, min a (y / s) * min b (η / s)) =
        ∫ s in (0 : ℝ)..1, min b (η / s) * min a (y / s) := by congr 1; ext s; ring
    have h2 : (∫ s in (0 : ℝ)..1, min y (a / s) * min η (b / s)) =
        ∫ s in (0 : ℝ)..1, min η (b / s) * min y (a / s) := by congr 1; ext s; ring
    rw [h1, h2, integral_min_cross_ordered hb ha hη hy h]

/-- Bound the cross-term integral pair for any `a, b ∈ [0, 1]`, `y, η ≥ 0` with `y + η = h ≤ y₀`
    and `0 ≤ η ≤ δ ≤ y₀` (covering both `j = 1` where `y < η` and `j ≥ 2` where `η ≤ δ ≤ y`!). -/
lemma cross_term_upper_bound {x y η δ y₀ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hη0 : 0 ≤ η)
    (hδ0 : 0 < δ) (hηδ : η ≤ δ) (hδy0 : δ ≤ y₀) (hSum : y + η ≤ y₀) :
    ((∫ s in (0 : ℝ)..1, min x (y / s) * min (1 - x) (η / s)) +
     (∫ s in (0 : ℝ)..1, min y (x / s) * min η ((1 - x) / s))) +
    ((∫ s in (0 : ℝ)..1, min (1 - x) (y / s) * min x (η / s)) +
     (∫ s in (0 : ℝ)..1, min y ((1 - x) / s) * min η (x / s))) ≤
    δ * (3 + Real.log (y₀ / δ)) := by
  have hRHSpos : 0 ≤ δ * (3 + Real.log (y₀ / δ)) := by
    have : 0 ≤ Real.log (y₀ / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδy0)
    positivity
  by_cases hDegen : x = 0 ∨ x = 1 ∨ y = 0 ∨ η = 0
  · have hZero :
        ((∫ s in (0 : ℝ)..1, min x (y / s) * min (1 - x) (η / s)) +
         (∫ s in (0 : ℝ)..1, min y (x / s) * min η ((1 - x) / s))) +
        ((∫ s in (0 : ℝ)..1, min (1 - x) (y / s) * min x (η / s)) +
         (∫ s in (0 : ℝ)..1, min y ((1 - x) / s) * min η (x / s))) = 0 := by
      have hAux : ∀ p q r t : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 ≤ t → (p = 0 ∨ q = 0 ∨ r = 0 ∨ t = 0) →
          ∫ s in (0 : ℝ)..1, min p (q / s) * min r (t / s) = 0 := by
        intro p q r t hp hq hr ht h0
        have hEq : ∫ s in (0 : ℝ)..1, min p (q / s) * min r (t / s) = ∫ _s in (0 : ℝ)..1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with s hs
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
          rcases h0 with rfl | rfl | rfl | rfl
          · rw [min_eq_left (div_nonneg hq hs.1.le), zero_mul]
          · rw [zero_div, min_eq_right hp, zero_mul]
          · rw [min_eq_left (div_nonneg ht hs.1.le), mul_zero]
          · rw [zero_div, min_eq_right hr, mul_zero]
        rw [hEq, intervalIntegral.integral_zero]
      have h1x : 0 ≤ 1 - x := by linarith
      rcases hDegen with rfl | rfl | rfl | rfl
      · rw [hAux 0 y (1-0) η le_rfl hy0 h1x hη0 (Or.inl rfl),
            hAux y 0 η (1-0) hy0 le_rfl hη0 h1x (Or.inr (Or.inl rfl)),
            hAux (1-0) y 0 η h1x hy0 le_rfl hη0 (Or.inr (Or.inr (Or.inl rfl))),
            hAux y (1-0) η 0 hy0 h1x hη0 le_rfl (Or.inr (Or.inr (Or.inr rfl)))]; ring
      · have h1m : 1 - (1 : ℝ) = 0 := by ring
        rw [h1m,
            hAux 1 y 0 η hx0 hy0 le_rfl hη0 (Or.inr (Or.inr (Or.inl rfl))),
            hAux y 1 η 0 hy0 hx0 hη0 le_rfl (Or.inr (Or.inr (Or.inr rfl))),
            hAux 0 y 1 η le_rfl hy0 hx0 hη0 (Or.inl rfl),
            hAux y 0 η 1 hy0 le_rfl hη0 hx0 (Or.inr (Or.inl rfl))]; ring
      · rw [hAux x 0 (1-x) η hx0 le_rfl h1x hη0 (Or.inr (Or.inl rfl)),
            hAux 0 x η (1-x) le_rfl hx0 hη0 h1x (Or.inl rfl),
            hAux (1-x) 0 x η h1x le_rfl hx0 hη0 (Or.inr (Or.inl rfl)),
            hAux 0 (1-x) η x le_rfl h1x hη0 hx0 (Or.inl rfl)]; ring
      · rw [hAux x y (1-x) 0 hx0 hy0 h1x le_rfl (Or.inr (Or.inr (Or.inr rfl))),
            hAux y x 0 (1-x) hy0 hx0 le_rfl h1x (Or.inr (Or.inr (Or.inl rfl))),
            hAux (1-x) y x 0 h1x hy0 hx0 le_rfl (Or.inr (Or.inr (Or.inr rfl))),
            hAux y (1-x) 0 x hy0 h1x le_rfl hx0 (Or.inr (Or.inr (Or.inl rfl)))]; ring
    linarith
  · push Not at hDegen
    rcases hDegen with ⟨hxNe0, hxNe1, hyNe0, hηNe0⟩
    have hxPos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxNe0)
    have h1xPos : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx1 hxNe1)
    have hyPos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyNe0)
    have hηPos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hηNe0)
    rw [integral_min_cross_pair hxPos h1xPos hyPos hηPos,
        integral_min_cross_pair h1xPos hxPos hyPos hηPos]
    -- Unified upper bound valid for ALL y, η > 0 with y + η ≤ y₀ and η ≤ δ:
    -- Let M_ub := max y η ≤ y₀! Then BOTH max(x η, (1-x) y) ≤ M_ub and max((1-x) η, x y) ≤ M_ub,
    -- AND min(x η, (1-x) y) ≤ x η ≤ M_ub, min((1-x) η, x y) ≤ (1-x) η ≤ M_ub!
    have hTerm : ∀ a b : ℝ, 0 < a → a < 1 → b = 1 - a →
        min (a * η) (b * y) * (2 + Real.log (max (a * η) (b * y) / min (a * η) (b * y))) ≤
        a * η * (2 + Real.log (y₀ / η)) + η * (a * Real.log (1 / a)) := by
      intro a b ha0 ha1 hbEq
      have hbPos : 0 < b := by linarith
      set m := min (a * η) (b * y)
      set M := max (a * η) (b * y)
      have hmPos : 0 < m := lt_min (mul_pos ha0 hηPos) (mul_pos hbPos hyPos)
      have hMle : M ≤ y₀ := max_le (by nlinarith) (by nlinarith)
      have hmLeA : m ≤ a * η := min_le_left _ _
      have haηLeY0 : a * η ≤ y₀ := by nlinarith
      have hStep1 : m * (2 + Real.log (M / m)) ≤ m * (2 + Real.log (y₀ / m)) := by
        apply mul_le_mul_of_nonneg_left _ hmPos.le
        have hMpos : 0 < M := lt_of_lt_of_le hmPos (le_trans (min_le_left _ _) (le_max_left _ _))
        linarith [Real.log_le_log (div_pos hMpos hmPos) (div_le_div_of_nonneg_right hMle hmPos.le)]
      have hStep2 : m * (2 + Real.log (y₀ / m)) ≤ (a * η) * (2 + Real.log (y₀ / (a * η))) :=
        mul_two_add_log_div_mono hmPos hmLeA haηLeY0
      have hLogSplit : Real.log (y₀ / (a * η)) = Real.log (y₀ / η) + Real.log (1 / a) := by
        rw [← Real.log_mul (div_pos (lt_of_lt_of_le hδ0 hδy0) hηPos).ne' (div_pos one_pos ha0).ne']
        congr 1; field_simp [ha0.ne', hηPos.ne']
      calc m * (2 + Real.log (M / m))
          ≤ (a * η) * (2 + Real.log (y₀ / (a * η))) := le_trans hStep1 hStep2
        _ = a * η * (2 + Real.log (y₀ / η)) + η * (a * Real.log (1 / a)) := by rw [hLogSplit]; ring
    have hT1 := hTerm x (1 - x) hxPos (lt_of_le_of_ne hx1 hxNe1) rfl
    have hT2 := hTerm (1 - x) x h1xPos (by linarith) (by ring)
    have hEnt := binary_entropy_le_one hxPos (lt_of_le_of_ne hx1 hxNe1)
    have hSumT :
        min (x * η) ((1 - x) * y) * (2 + Real.log (max (x * η) ((1 - x) * y) / min (x * η) ((1 - x) * y))) +
        min ((1 - x) * η) (x * y) * (2 + Real.log (max ((1 - x) * η) (x * y) / min ((1 - x) * η) (x * y))) ≤
        η * (3 + Real.log (y₀ / η)) := by
      have h1 : x * η * (2 + Real.log (y₀ / η)) + (1 - x) * η * (2 + Real.log (y₀ / η)) =
          η * (2 + Real.log (y₀ / η)) := by ring
      have h2 : η * (x * Real.log (1 / x)) + η * ((1 - x) * Real.log (1 / (1 - x))) ≤ η := by
        have := mul_le_mul_of_nonneg_left hEnt hηPos.le; linarith
      linarith
    exact le_trans hSumT (mul_three_add_log_div_mono hηPos hηδ hδy0)

/-! ### 3. Main Theorem: Proposition 2.1 & `M = 400` Phase-1 Full Real Certification -/

/-- **Proposition 2.1 (Phase-1 Thin-Slice Analytic Bound in Mathlib)**:
    For any `0 < y₀ ≤ 1`, `0 < d₁`, `K₁ ≥ 2`, `δ = y₀ / K₁`, `1 ≤ j ≤ K₁`, `h = j * δ`,
    and every `(x, y) ∈ [0, 1] × [(j - 1) δ, j δ]`,
    ```
      alphaRho (phase1Density d₁ h) x y ≤ (6 * d₁² * y₀ / π²) * (1 + (ln K₁ + 3) / K₁).
    ``` -/
theorem phase1_thinslice_real {y₀ d₁ : ℝ} {K₁ j : ℕ}
    (hy0_pos : 0 < y₀) (hy0_le1 : y₀ ≤ 1) (hd₁ : 0 < d₁) (hK₁ : 2 ≤ K₁)
    (hj1 : 1 ≤ j) (hjK : j ≤ K₁)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hyLo : ((j - 1 : ℕ) : ℝ) * (y₀ / (K₁ : ℝ)) ≤ y)
    (hyHi : y ≤ (j : ℝ) * (y₀ / (K₁ : ℝ))) :
    let δ : ℝ := y₀ / (K₁ : ℝ)
    let h : ℝ := (j : ℝ) * δ
    alphaRho (phase1Density d₁ h) x y ≤
      (6 * d₁ ^ 2 * y₀ / Real.pi ^ 2) * (1 + (Real.log (K₁ : ℝ) + 3) / (K₁ : ℝ)) := by
  intro δ h
  have hKpos : (0 : ℝ) < (K₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδPos : 0 < δ := div_pos hy0_pos hKpos
  have hδLeY0 : δ ≤ y₀ := by
    dsimp only [δ]; rw [div_le_iff₀ hKpos]
    have hKge1 : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ K₁)
    nlinarith
  have hhLeY0 : h ≤ y₀ := by
    dsimp only [h, δ]
    have hjR : (j : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hjK
    calc (j : ℝ) * (y₀ / (K₁ : ℝ)) ≤ (K₁ : ℝ) * (y₀ / (K₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right hjR hδPos.le
      _ = y₀ := mul_div_cancel₀ y₀ hKpos.ne'
  have hhLe1 : h ≤ 1 := le_trans hhLeY0 hy0_le1
  have hy0 : 0 ≤ y := le_trans (mul_nonneg (Nat.cast_nonneg _) hδPos.le) hyLo
  set η := h - y
  have hη0 : 0 ≤ η := sub_nonneg.mpr hyHi
  have hηδ : η ≤ δ := by
    have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
      rw [Nat.cast_sub hj1, Nat.cast_one]; ring
    dsimp only [η, h]; nlinarith
  -- Step 1: Split ∫_{-1}^1 = ∫_{-1}^0 + ∫_0^1 and reflect [-1, 0] to [0, 1]
  let fHpos : ℝ → ℝ := fun s => min x (y / s) + min (1 - x) (η / s)
  let fHneg : ℝ → ℝ := fun s => min (1 - x) (y / s) + min x (η / s)
  let fVpos : ℝ → ℝ := fun s => min y (x / s) + min η ((1 - x) / s)
  let fVneg : ℝ → ℝ := fun s => min y ((1 - x) / s) + min η (x / s)
  have hIntSq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun s : ℝ => (min a (b / s)) ^ 2) volume 0 1 := by
    intro a b ha hb
    -- Bounded by a^2 on [0, 1], and piecewise continuous
    by_cases hba : b ≤ a
    · by_cases hb0 : b = 0
      · subst hb0
        have : (fun s : ℝ => (min a (0 / s)) ^ 2) = fun _ => 0 := by ext s; simp [min_eq_right ha]
        rw [this]; exact intervalIntegrable_const
      · have hbPos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have haPos : 0 < a := lt_of_lt_of_le hbPos hba
        set c := b / a
        have hcPos : 0 < c := div_pos hbPos haPos
        have hc1 : c ≤ 1 := (div_le_one haPos).mpr hba
        apply IntervalIntegrable.trans (b := c)
        · apply (intervalIntegrable_const (c := a ^ 2)).congr_ae
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
          rw [Set.uIoc_of_le hcPos.le] at hs
          rw [min_eq_left ((le_div_iff₀ hs.1).mpr (by have := (le_div_iff₀ haPos).mp hs.2; linarith))]
        · have hC : ContinuousOn (fun s : ℝ => (b / s) ^ 2) (Set.uIcc c 1) := by
            intro s hs; rw [Set.uIcc_of_le hc1] at hs
            exact ((continuousAt_const.div continuousAt_id (lt_of_lt_of_le hcPos hs.1).ne').pow 2).continuousWithinAt
          apply hC.intervalIntegrable.congr_ae
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
          rw [Set.uIoc_of_le hc1] at hs
          have hsPos : 0 < s := lt_trans hcPos hs.1
          rw [min_eq_right ((div_le_iff₀ hsPos).mpr (by have := (div_le_iff₀ haPos).mp hs.1.le; linarith))]
    · apply (intervalIntegrable_const (c := a ^ 2)).congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [min_eq_left ((le_div_iff₀ hs.1).mpr (by nlinarith [hs.2]))]
  have hIntCross : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      IntervalIntegrable (fun s : ℝ => min a (b / s) * min c (d / s)) volume 0 1 := by
    intro a b c d ha hb hc hd
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h1 := (intervalIntegrable_min_div ha hb).aestronglyMeasurable
    have h2 := (intervalIntegrable_min_div hc hd).aestronglyMeasurable
    refine (MeasureTheory.integrableOn_const (C := a * c) (hs := measure_Ioc_lt_top.ne)).mono'
      (h1.mul h2) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
    have h1nn : 0 ≤ min a (b / s) := le_min ha (div_nonneg hb hs.1.le)
    have h2nn : 0 ≤ min c (d / s) := le_min hc (div_nonneg hd hs.1.le)
    rw [Real.norm_of_nonneg (mul_nonneg h1nn h2nn)]
    exact mul_le_mul (min_le_left _ _) (min_le_left _ _) h2nn ha
  have hIntSumSq : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      IntervalIntegrable (fun s : ℝ => (min a (b / s) + min c (d / s)) ^ 2) volume 0 1 := by
    intro a b c d ha hb hc hd
    have hEq : (fun s : ℝ => (min a (b / s) + min c (d / s)) ^ 2) =
        fun s => (min a (b / s)) ^ 2 + 2 * (min a (b / s) * min c (d / s)) + (min c (d / s)) ^ 2 := by
      ext s; ring
    rw [hEq]
    exact ((hIntSq a b ha hb).add ((hIntCross a b c d ha hb hc hd).const_mul 2)).add (hIntSq c d hc hd)
  have h1x0 : 0 ≤ 1 - x := by linarith
  have hIntPos : IntervalIntegrable (fun s : ℝ => pH (phase1Density d₁ h) x y s ^ 2 + pV (phase1Density d₁ h) x y s ^ 2) volume 0 1 := by
    have hBase : IntervalIntegrable (fun s : ℝ => d₁ ^ 2 * (fHpos s ^ 2 + fVpos s ^ 2)) volume 0 1 :=
      ((hIntSumSq x y (1 - x) η hx0 hy0 h1x0 hη0).add (hIntSumSq y x η (1 - x) hy0 hx0 hη0 h1x0)).const_mul _
    apply hBase.congr_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    rw [pH_phase1_pos hx0 hx1 hy0 hyHi hhLe1 hs.1, pV_phase1_pos hx0 hx1 hy0 hyHi hhLe1 hs.1]
    dsimp only [fHpos, fVpos, η]; ring
  have hIntNeg : IntervalIntegrable (fun s : ℝ => pH (phase1Density d₁ h) x y s ^ 2 + pV (phase1Density d₁ h) x y s ^ 2) volume (-1) 0 := by
    have hBase : IntervalIntegrable (fun s : ℝ => d₁ ^ 2 * (fHneg s ^ 2 + fVneg s ^ 2)) volume 0 1 :=
      ((hIntSumSq (1 - x) y x η h1x0 hy0 hx0 hη0).add (hIntSumSq y (1 - x) η x hy0 h1x0 hη0 hx0)).const_mul _
    have hComp : IntervalIntegrable (fun s : ℝ => pH (phase1Density d₁ h) x y (-s) ^ 2 + pV (phase1Density d₁ h) x y (-s) ^ 2) volume 0 1 := by
      apply hBase.congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [pH_phase1_neg hx0 hx1 hy0 hyHi hhLe1 hs.1, pV_phase1_neg hx0 hx1 hy0 hyHi hhLe1 hs.1]
      dsimp only [fHneg, fVneg, η]; ring
    exact (IntervalIntegrable.iff_comp_neg (a := -1) (b := 0)).mpr (by simpa using hComp.symm)
  have hFullInt :
      ∫ s in (-1 : ℝ)..1, (pH (phase1Density d₁ h) x y s ^ 2 + pV (phase1Density d₁ h) x y s ^ 2) =
      d₁ ^ 2 * (∫ s in (0 : ℝ)..1, (fHpos s ^ 2 + fVpos s ^ 2 + (fHneg s ^ 2 + fVneg s ^ 2))) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hIntNeg hIntPos]
    have hLeftEq : ∫ s in (-1 : ℝ)..0, (pH (phase1Density d₁ h) x y s ^ 2 + pV (phase1Density d₁ h) x y s ^ 2) =
        d₁ ^ 2 * ∫ s in (0 : ℝ)..1, (fHneg s ^ 2 + fVneg s ^ 2) := by
      have hComp := intervalIntegral.integral_comp_neg
        (fun s => pH (phase1Density d₁ h) x y s ^ 2 + pV (phase1Density d₁ h) x y s ^ 2) (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero] at hComp
      rw [← hComp, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_ae
      filter_upwards with s hs
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [pH_phase1_neg hx0 hx1 hy0 hyHi hhLe1 hs.1, pV_phase1_neg hx0 hx1 hy0 hyHi hhLe1 hs.1]
      dsimp only [fHneg, fVneg, η]; ring
    have hRightEq : ∫ s in (0 : ℝ)..1, (pH (phase1Density d₁ h) x y s ^ 2 + pV (phase1Density d₁ h) x y s ^ 2) =
        d₁ ^ 2 * ∫ s in (0 : ℝ)..1, (fHpos s ^ 2 + fVpos s ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_ae
      filter_upwards with s hs
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [pH_phase1_pos hx0 hx1 hy0 hyHi hhLe1 hs.1, pV_phase1_pos hx0 hx1 hy0 hyHi hhLe1 hs.1]
      dsimp only [fHpos, fVpos, η]; ring
    have hIntA : IntervalIntegrable (fun s : ℝ => fHpos s ^ 2 + fVpos s ^ 2) volume 0 1 :=
      (hIntSumSq x y (1 - x) η hx0 hy0 h1x0 hη0).add (hIntSumSq y x η (1 - x) hy0 hx0 hη0 h1x0)
    have hIntB : IntervalIntegrable (fun s : ℝ => fHneg s ^ 2 + fVneg s ^ 2) volume 0 1 :=
      (hIntSumSq (1 - x) y x η h1x0 hy0 hx0 hη0).add (hIntSumSq y (1 - x) η x hy0 h1x0 hη0 hx0)
    rw [hLeftEq, hRightEq, ← mul_add, add_comm (∫ s in (0 : ℝ)..1, (fHneg s ^ 2 + fVneg s ^ 2)),
      ← intervalIntegral.integral_add hIntA hIntB]
  -- Step 2: Expand squares into the 4 squared pairs (= 2*(y + η) = 2h ≤ 2y₀) + 2 * cross pairs (≤ 2 δ (3 + log(y₀/δ)))!
  have hExpand :
      ∫ s in (0 : ℝ)..1, (fHpos s ^ 2 + fVpos s ^ 2 + (fHneg s ^ 2 + fVneg s ^ 2)) =
      (((∫ s in (0 : ℝ)..1, (min x (y / s)) ^ 2) + (∫ s in (0 : ℝ)..1, (min y (x / s)) ^ 2)) +
       ((∫ s in (0 : ℝ)..1, (min (1 - x) (η / s)) ^ 2) + (∫ s in (0 : ℝ)..1, (min η ((1 - x) / s)) ^ 2)) +
       ((∫ s in (0 : ℝ)..1, (min (1 - x) (y / s)) ^ 2) + (∫ s in (0 : ℝ)..1, (min y ((1 - x) / s)) ^ 2)) +
       ((∫ s in (0 : ℝ)..1, (min x (η / s)) ^ 2) + (∫ s in (0 : ℝ)..1, (min η (x / s)) ^ 2))) +
      2 * (((∫ s in (0 : ℝ)..1, min x (y / s) * min (1 - x) (η / s)) +
            (∫ s in (0 : ℝ)..1, min y (x / s) * min η ((1 - x) / s))) +
           ((∫ s in (0 : ℝ)..1, min (1 - x) (y / s) * min x (η / s)) +
            (∫ s in (0 : ℝ)..1, min y ((1 - x) / s) * min η (x / s)))) := by
    have hS1 := hIntSq x y hx0 hy0
    have hS2 := hIntSq y x hy0 hx0
    have hS3 := hIntSq (1 - x) η h1x0 hη0
    have hS4 := hIntSq η (1 - x) hη0 h1x0
    have hS5 := hIntSq (1 - x) y h1x0 hy0
    have hS6 := hIntSq y (1 - x) hy0 h1x0
    have hS7 := hIntSq x η hx0 hη0
    have hS8 := hIntSq η x hη0 hx0
    have hC1 := hIntCross x y (1 - x) η hx0 hy0 h1x0 hη0
    have hC2 := hIntCross y x η (1 - x) hy0 hx0 hη0 h1x0
    have hC3 := hIntCross (1 - x) y x η h1x0 hy0 hx0 hη0
    have hC4 := hIntCross y (1 - x) η x hy0 h1x0 hη0 hx0
    have hAlg : (fun s : ℝ => fHpos s ^ 2 + fVpos s ^ 2 + (fHneg s ^ 2 + fVneg s ^ 2)) =
        fun s =>
          ((((min x (y / s)) ^ 2 + (min y (x / s)) ^ 2) +
            ((min (1 - x) (η / s)) ^ 2 + (min η ((1 - x) / s)) ^ 2)) +
           (((min (1 - x) (y / s)) ^ 2 + (min y ((1 - x) / s)) ^ 2) +
            ((min x (η / s)) ^ 2 + (min η (x / s)) ^ 2))) +
          2 * (((min x (y / s) * min (1 - x) (η / s)) + (min y (x / s) * min η ((1 - x) / s))) +
               ((min (1 - x) (y / s) * min x (η / s)) + (min y ((1 - x) / s) * min η (x / s)))) := by
      ext s; dsimp only [fHpos, fVpos, fHneg, fVneg]; ring
    rw [hAlg]
    rw [intervalIntegral.integral_add
      (((hS1.add hS2).add (hS3.add hS4)).add ((hS5.add hS6).add (hS7.add hS8)))
      (((hC1.add hC2).add (hC3.add hC4)).const_mul 2)]
    rw [intervalIntegral.integral_add ((hS1.add hS2).add (hS3.add hS4)) ((hS5.add hS6).add (hS7.add hS8))]
    rw [intervalIntegral.integral_add (hS1.add hS2) (hS3.add hS4)]
    rw [intervalIntegral.integral_add (hS5.add hS6) (hS7.add hS8)]
    rw [intervalIntegral.integral_add hS1 hS2, intervalIntegral.integral_add hS3 hS4,
        intervalIntegral.integral_add hS5 hS6, intervalIntegral.integral_add hS7 hS8]
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hC1.add hC2) (hC3.add hC4),
        intervalIntegral.integral_add hC1 hC2, intervalIntegral.integral_add hC3 hC4]
    ring
  have hSqEval :
      (((∫ s in (0 : ℝ)..1, (min x (y / s)) ^ 2) + (∫ s in (0 : ℝ)..1, (min y (x / s)) ^ 2)) +
       ((∫ s in (0 : ℝ)..1, (min (1 - x) (η / s)) ^ 2) + (∫ s in (0 : ℝ)..1, (min η ((1 - x) / s)) ^ 2)) +
       ((∫ s in (0 : ℝ)..1, (min (1 - x) (y / s)) ^ 2) + (∫ s in (0 : ℝ)..1, (min y ((1 - x) / s)) ^ 2)) +
       ((∫ s in (0 : ℝ)..1, (min x (η / s)) ^ 2) + (∫ s in (0 : ℝ)..1, (min η (x / s)) ^ 2))) = 2 * h := by
    rw [integral_min_sq_pair hx0 hy0, integral_min_sq_pair h1x0 hη0,
        integral_min_sq_pair h1x0 hy0, integral_min_sq_pair hx0 hη0]
    dsimp only [η]; ring
  have hCrossBd := cross_term_upper_bound hx0 hx1 hy0 hη0 hδPos hηδ hδLeY0 (by dsimp only [η]; linarith)
  have hInnerBd : ∫ s in (0 : ℝ)..1, (fHpos s ^ 2 + fVpos s ^ 2 + (fHneg s ^ 2 + fVneg s ^ 2)) ≤
      2 * (y₀ + δ * (3 + Real.log (y₀ / δ))) := by
    rw [hExpand, hSqEval]; linarith
  have hRatioK : y₀ / δ = (K₁ : ℝ) := by dsimp only [δ]; field_simp [hy0_pos.ne', hKpos.ne']
  have hRHS : (3 / Real.pi ^ 2) * (d₁ ^ 2 * (2 * (y₀ + δ * (3 + Real.log (y₀ / δ))))) =
      (6 * d₁ ^ 2 * y₀ / Real.pi ^ 2) * (1 + (Real.log (K₁ : ℝ) + 3) / (K₁ : ℝ)) := by
    rw [hRatioK]; dsimp only [δ]; field_simp [Real.pi_ne_zero, hKpos.ne']; ring
  unfold alphaRho
  rw [hFullInt, ← hRHS]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_left hInnerBd (sq_nonneg d₁)

/-- **Complete Mathlib Certification of ALL `K₁ = 10,000` Phase-1 Thin Slices (`M = 400`)**:
    For every slice `j ∈ {1, ..., 10000}` and EVERY point `(x, y) ∈ [0, 1] × [(j-1)δ, jδ]`,
    the unscaled Phase-1 density satisfies `alphaRho < 1` and the homogeneously scaled
    `c = 1999 / 2000` density strictly satisfies `alphaRho < 1 - certEps0`! -/
theorem phase1_M400_complete {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ 10000)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hyLo : ((j - 1 : ℕ) : ℝ) * (((150 : ℝ) / 400) / 10000) ≤ y)
    (hyHi : y ≤ (j : ℝ) * (((150 : ℝ) / 400) / 10000)) :
    let h : ℝ := (j : ℝ) * (((150 : ℝ) / 400) / 10000)
    let rhoUnscaled := phase1Density ((19960 : ℝ) / 10000) h
    let rhoScaled := fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * rhoUnscaled p
    alphaRho rhoUnscaled x y < 1 ∧ alphaRho rhoScaled x y < 1 - certEps0 := by
  intro h rhoUnscaled rhoScaled
  have hUnsc : alphaRho rhoUnscaled x y < 1 := by
    have hBound := phase1_thinslice_real (y₀ := (150 : ℝ) / 400) (d₁ := (19960 : ℝ) / 10000)
      (K₁ := 10000) (j := j) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hj1 hjK hx0 hx1 (by norm_num at hyLo ⊢; exact hyLo) (by norm_num at hyHi ⊢; exact hyHi)
    exact lt_of_le_of_lt hBound phase1_M400_numeric_lt_one
  exact ⟨hUnsc, alphaRho_scaled_lt_one_sub_certEps0 hUnsc⟩

end NoThreeInLine.Continuum
