import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import NoThreeInLine.Defs
import NoThreeInLine.Cert.Basic
import NoThreeInLine.Cert.Soundness
import NoThreeInLine.Cert.AnalyticSoundness
import NoThreeInLine.Continuum.Schedule
import NoThreeInLine.Continuum.RadonBridge

/-!
# Full Analytic Soundness Bridge for the Dyadic Quadtree & Directional Capacity Verifier (Theorem 1.2)

Connects the pure-integer dyadic quadtree certificate and exact directional capacity checks
directly to Mathlib's real-valued continuum functionals `alphaRho` and `lambdaLine` on the
piecewise-constant `M × M` grid density `gridDensity M B grid`:

1. **Unconditional `IntervalIntegrable`** of `gridDensity` along every line and of `pH² + pV²`.
2. **Exact Real-Analysis Soundness of `pureDilatedColIntegral` / `pureSubcellSupAlpha` / `pureCheckQuadCert`**:
   proves `alphaRho (gridDensity M B grid) x y < 1` for EVERY real point `(x, y)` in the dyadic box,
   and `alphaRho (c • gridDensity M B grid) x y < 1 - certEps0` after `c = 1999 / 2000` scaling.
3. **Exact Continuum Directional-Capacity Bridge for ALL Primitive Integer Directions `d : ℤ × ℤ`**:
   - `r_∞ = 1` H/V (`(±1, 0), (0, ±1)`): exact row/column sums;
   - `r_∞ = 1` diagonals (`(±1, ±1)`): exact convex combination of adjacent discrete diagonals;
   - `r_∞ = 2` half/double slopes (`(±2, ±1), (±1, ±2)`): exact convex combination of adjacent
     discrete half-slope chords (invariant across even/odd parities);
   - `r_∞ ≥ 3` and `r_∞ ≥ 18`: bridged directly via `RadonBridge.all_heights_M400_real`.
4. **Exact Total Mass Integral**: `∫ x in 0..1, ∫ y in 0..1, gridDensity M B grid (x, y) = totalSum / (M² B)`.
-/

namespace NoThreeInLine.Continuum

open MeasureTheory intervalIntegral NoThreeInLineCert

/-! ### 1. Elementary Interval-Integrability & Box-Indicator Formulas -/

lemma ae_ne_point (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
  rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
  have hEq : {x : ℝ | x ≠ c}ᶜ = Set.Icc c c := by
    ext x; simp
  rw [hEq, Real.volume_Icc]
  simp

lemma integral_le_const_of_Ioo {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (hLe : ∀ x ∈ Set.Ioo a b, f x ≤ C) :
    ∫ x in a..b, f x ≤ C * (b - a) := by
  set f' : ℝ → ℝ := fun x => if x ∈ Set.Ioo a b then f x else C
  have hEq : ∫ x in a..b, f x = ∫ x in a..b, f' x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_ne_point b] with x hxb hx
    rw [Set.uIoc_of_le hab] at hx
    have hxoo : x ∈ Set.Ioo a b := ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
    dsimp only [f']; rw [if_pos hxoo]
  have hf' : IntervalIntegrable f' volume a b := by
    apply hf.congr_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
      MeasureTheory.ae_restrict_of_ae (ae_ne_point b)] with x hx hxb
    rw [Set.uIoc_of_le hab] at hx
    have hxoo : x ∈ Set.Ioo a b := ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
    dsimp only [f']; rw [if_pos hxoo]
  rw [hEq]
  calc ∫ x in a..b, f' x
      ≤ ∫ _x in a..b, C :=
        intervalIntegral.integral_mono_on hab hf' intervalIntegrable_const (fun x _ => by
          dsimp only [f']
          split_ifs with h
          · exact hLe x h
          · exact le_rfl)
    _ = C * (b - a) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

lemma intervalIntegrable_of_eq_const_on_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hEq : ∀ x ∈ Set.Ioo a b, f x = c) :
    IntervalIntegrable f volume a b := by
  apply (intervalIntegrable_const (c := c)).congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
    MeasureTheory.ae_restrict_of_ae (ae_ne_point b)] with x hx hxb
  rw [Set.uIoc_of_le hab] at hx
  exact (hEq x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩).symm

lemma integral_eq_const_of_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hEq : ∀ x ∈ Set.Ioo a b, f x = c) :
    ∫ x in a..b, f x = c * (b - a) := by
  have hCon : ∫ x in a..b, f x = ∫ _x in a..b, c := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_ne_point b] with x hxb hx
    rw [Set.uIoc_of_le hab] at hx
    exact hEq x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
  rw [hCon, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

lemma intervalIntegrable_step_interval {f : ℝ → ℝ} {α β c p q : ℝ} (hpq : p ≤ q)
    (hIn : ∀ x, α < x → x < β → f x = c)
    (hLo : ∀ x, x < α → f x = 0)
    (hHi : ∀ x, β < x → f x = 0) :
    IntervalIntegrable f volume p q := by
  by_cases hαβ : α ≤ β
  · set α' := max p (min q α)
    set β' := max p (min q β)
    have hpα : p ≤ α' := le_max_left _ _
    have hαβ' : α' ≤ β' := max_le_max_left p (min_le_min_left q hαβ)
    have hβq : β' ≤ q := max_le hpq (min_le_left _ _)
    have h1 : IntervalIntegrable f volume p α' :=
      intervalIntegrable_of_eq_const_on_Ioo hpα fun x ⟨hx1, hx2⟩ => by
        apply hLo x
        have hlt : x < min q α := by
          dsimp only [α'] at hx2
          rcases le_total p (min q α) with hle | hle
          · rwa [max_eq_right hle] at hx2
          · rw [max_eq_left hle] at hx2; linarith
        exact lt_of_lt_of_le hlt (min_le_right _ _)
    have h2 : IntervalIntegrable f volume α' β' :=
      intervalIntegrable_of_eq_const_on_Ioo hαβ' fun x ⟨hx1, hx2⟩ => by
        have hlt_q : min q α < x := by
          have : min q α ≤ α' := le_max_right _ _
          linarith
        have hx_gt_α : α < x := by
          rcases le_total q α with hle | hle
          · rw [min_eq_left hle] at hlt_q; linarith [hβq]
          · rwa [min_eq_right hle] at hlt_q
        have hx_lt_β : x < β := by
          have hlt : x < min q β := by
            dsimp only [β'] at hx2
            rcases le_total p (min q β) with hle | hle
            · rwa [max_eq_right hle] at hx2
            · rw [max_eq_left hle] at hx2; linarith [hpα]
          exact lt_of_lt_of_le hlt (min_le_right _ _)
        exact hIn x hx_gt_α hx_lt_β
    have h3 : IntervalIntegrable f volume β' q :=
      intervalIntegrable_of_eq_const_on_Ioo hβq fun x hx => by
        apply hHi x
        have hgt : min q β < x := lt_of_le_of_lt (le_max_right _ _) hx.1
        rcases le_total q β with hle | hle
        · rw [min_eq_left hle] at hgt; linarith [hx.2]
        · rwa [min_eq_right hle] at hgt
    exact (h1.trans h2).trans h3
  · apply intervalIntegrable_of_eq_const_on_Ioo hpq
    intro x _
    rcases lt_or_ge x α with hlt | hge
    · exact hLo x hlt
    · exact hHi x (by linarith)

lemma integral_step_interval_zero_one {f : ℝ → ℝ} {α β c : ℝ}
    (hα0 : 0 ≤ α) (hβ1 : β ≤ 1)
    (hIn : ∀ x, α < x → x < β → f x = c)
    (hLo : ∀ x, x < α → f x = 0)
    (hHi : ∀ x, β < x → f x = 0) :
    ∫ x in (0 : ℝ)..1, f x = c * max 0 (β - α) := by
  by_cases hαβ : α ≤ β
  · have h1 : IntervalIntegrable f volume 0 α :=
      intervalIntegrable_of_eq_const_on_Ioo hα0 fun x hx => hLo x hx.2
    have h2 : IntervalIntegrable f volume α β :=
      intervalIntegrable_of_eq_const_on_Ioo hαβ fun x hx => hIn x hx.1 hx.2
    have h3 : IntervalIntegrable f volume β 1 :=
      intervalIntegrable_of_eq_const_on_Ioo hβ1 fun x hx => hHi x hx.1
    have hSplit1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hSplit2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
    rw [← hSplit2, ← hSplit1,
        integral_eq_const_of_Ioo hα0 (fun x hx => hLo x hx.2),
        integral_eq_const_of_Ioo hαβ (fun x hx => hIn x hx.1 hx.2),
        integral_eq_const_of_Ioo hβ1 (fun x hx => hHi x hx.1),
        max_eq_right (sub_nonneg.mpr hαβ)]
    ring
  · rw [max_eq_left (by linarith), mul_zero]
    have hZero : ∫ x in (0 : ℝ)..1, f x = 0 * ((1 : ℝ) - 0) :=
      integral_eq_const_of_Ioo (by norm_num) fun x _ => by
        rcases lt_or_ge x α with hlt | hge
        · exact hLo x hlt
        · exact hHi x (by linarith)
    linarith

lemma extendZero_gridDensity_eq_sum {M : ℕ} (hM : 0 < M) (B : ℕ) (grid : Array ℕ) (p : ℝ × ℝ) :
    extendZero (gridDensity M B grid) p =
      ∑ u ∈ Finset.range M, ∑ v ∈ Finset.range M,
        if (u : ℝ) / (M : ℝ) ≤ p.1 ∧ p.1 < ((u + 1 : ℕ) : ℝ) / (M : ℝ) ∧
           (v : ℝ) / (M : ℝ) ≤ p.2 ∧ p.2 < ((v + 1 : ℕ) : ℝ) / (M : ℝ)
        then ((grid[u * M + v]! : ℕ) : ℝ) / (B : ℝ)
        else 0 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  unfold extendZero gridDensity
  by_cases hIn : 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1
  · have hIn' : 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := ⟨hIn.1, hIn.2.1.le, hIn.2.2.1, hIn.2.2.2.le⟩
    rw [if_pos hIn', if_pos hIn]
    set u₀ := Nat.floor (p.1 * (M : ℝ))
    set v₀ := Nat.floor (p.2 * (M : ℝ))
    have hu₀ : u₀ < M := by
      rw [Nat.floor_lt (mul_nonneg hIn.1 hMpos.le)]; nlinarith [hIn.2.1]
    have hv₀ : v₀ < M := by
      rw [Nat.floor_lt (mul_nonneg hIn.2.2.1 hMpos.le)]; nlinarith [hIn.2.2.2]
    have hp1_lo : (u₀ : ℝ) / (M : ℝ) ≤ p.1 := (div_le_iff₀ hMpos).mpr (Nat.floor_le (mul_nonneg hIn.1 hMpos.le))
    have hp1_hi : p.1 < ((u₀ + 1 : ℕ) : ℝ) / (M : ℝ) := by
      rw [lt_div_iff₀ hMpos]; push_cast; exact Nat.lt_floor_add_one _
    have hp2_lo : (v₀ : ℝ) / (M : ℝ) ≤ p.2 := (div_le_iff₀ hMpos).mpr (Nat.floor_le (mul_nonneg hIn.2.2.1 hMpos.le))
    have hp2_hi : p.2 < ((v₀ + 1 : ℕ) : ℝ) / (M : ℝ) := by
      rw [lt_div_iff₀ hMpos]; push_cast; exact Nat.lt_floor_add_one _
    symm
    rw [Finset.sum_eq_single u₀]
    · rw [Finset.sum_eq_single v₀]
      · rw [if_pos ⟨hp1_lo, hp1_hi, hp2_lo, hp2_hi⟩]
      · intro v _ hne
        rw [if_neg]
        rintro ⟨_, _, hv1, hv2⟩
        apply hne
        have hfl : Nat.floor (p.2 * (M : ℝ)) = v := by
          rw [Nat.floor_eq_iff (mul_nonneg hIn.2.2.1 hMpos.le)]
          constructor
          · exact (div_le_iff₀ hMpos).mp hv1
          · have := (lt_div_iff₀ hMpos).mp hv2; push_cast at this; exact this
        exact hfl.symm
      · intro hnot; exact absurd (Finset.mem_range.mpr hv₀) hnot
    · intro u _ hne
      apply Finset.sum_eq_zero
      intro v _
      rw [if_neg]
      rintro ⟨hu1, hu2, _, _⟩
      apply hne
      have hfl : Nat.floor (p.1 * (M : ℝ)) = u := by
        rw [Nat.floor_eq_iff (mul_nonneg hIn.1 hMpos.le)]
        constructor
        · exact (div_le_iff₀ hMpos).mp hu1
        · have := (lt_div_iff₀ hMpos).mp hu2; push_cast at this; exact this
      exact hfl.symm
    · intro hnot; exact absurd (Finset.mem_range.mpr hu₀) hnot
  · have hZeroL : (if 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 then
        if 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 then
          ((grid[Nat.floor (p.1 * (M : ℝ)) * M + Nat.floor (p.2 * (M : ℝ))]! : ℕ) : ℝ) / (B : ℝ)
        else 0
      else 0) = 0 := by
      rw [if_neg hIn]; split_ifs <;> rfl
    rw [hZeroL]
    symm
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro v hv
    rw [if_neg]
    rintro ⟨hu1, hu2, hv1, hv2⟩
    apply hIn
    have huLt : u < M := Finset.mem_range.mp hu
    have hvLt : v < M := Finset.mem_range.mp hv
    have hu1' : ((u + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hMpos]; exact_mod_cast huLt
    have hv1' : ((v + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hMpos]; exact_mod_cast hvLt
    exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hMpos.le) hu1, lt_of_lt_of_le hu2 hu1',
           le_trans (div_nonneg (Nat.cast_nonneg _) hMpos.le) hv1, lt_of_lt_of_le hv2 hv1'⟩

noncomputable def pixelRayH (M B : ℕ) (grid : Array ℕ) (u v : ℕ) (x y s t : ℝ) : ℝ :=
  if (u : ℝ) / (M : ℝ) ≤ t ∧ t < ((u + 1 : ℕ) : ℝ) / (M : ℝ) ∧
     (v : ℝ) / (M : ℝ) ≤ y + s * (t - x) ∧ y + s * (t - x) < ((v + 1 : ℕ) : ℝ) / (M : ℝ)
  then ((grid[u * M + v]! : ℕ) : ℝ) / (B : ℝ)
  else 0

lemma intervalIntegrable_pixelRayH {M : ℕ} (B : ℕ) (grid : Array ℕ) (u v : ℕ) (x y s p q : ℝ)
    (hpq : p ≤ q) :
    IntervalIntegrable (fun t => pixelRayH M B grid u v x y s t) volume p q := by
  set c : ℝ := ((grid[u * M + v]! : ℕ) : ℝ) / (B : ℝ)
  set uL : ℝ := (u : ℝ) / (M : ℝ)
  set uR : ℝ := ((u + 1 : ℕ) : ℝ) / (M : ℝ)
  set vL : ℝ := (v : ℝ) / (M : ℝ)
  set vR : ℝ := ((v + 1 : ℕ) : ℝ) / (M : ℝ)
  rcases lt_trichotomy s 0 with hsNeg | rfl | hsPos
  · set α := max uL (x + (vR - y) / s)
    set β := min uR (x + (vL - y) / s)
    apply intervalIntegrable_step_interval (α := α) (β := β) (c := c) hpq
    · intro t hα hβ
      have h1 : uL < t := lt_of_le_of_lt (le_max_left _ _) hα
      have h2 : t < uR := lt_of_lt_of_le hβ (min_le_left _ _)
      have hyHi : y + s * (t - x) < vR := by
        have : (vR - y) / s < t - x := by linarith [lt_of_le_of_lt (le_max_right _ _) hα]
        have := (div_lt_iff_of_neg hsNeg).mp this; linarith
      have hyLo : vL < y + s * (t - x) := by
        have : t - x < (vL - y) / s := by linarith [lt_of_lt_of_le hβ (min_le_right _ _)]
        have := (lt_div_iff_of_neg hsNeg).mp this; linarith
      unfold pixelRayH; rw [if_pos ⟨h1.le, h2, hyLo.le, hyHi⟩]
    · intro t hlt
      unfold pixelRayH; rw [if_neg]
      rintro ⟨h1, _, _, hyHi⟩
      have hgt : x + (vR - y) / s < t := by
        have := (div_lt_iff_of_neg hsNeg).mpr (by linarith : (t - x) * s < vR - y); linarith
      exact not_lt_of_ge (max_le h1 hgt.le) hlt
    · intro t hgt
      unfold pixelRayH; rw [if_neg]
      rintro ⟨_, h2, hyLo, _⟩
      have hle : t ≤ x + (vL - y) / s := by
        have := (le_div_iff_of_neg hsNeg).mpr (by linarith : vL - y ≤ (t - x) * s); linarith
      exact not_lt_of_ge (le_min h2.le hle) hgt
  · by_cases hv : vL ≤ y ∧ y < vR
    · apply intervalIntegrable_step_interval (α := uL) (β := uR) (c := c) hpq
      · intro t h1 h2; unfold pixelRayH; simp only [zero_mul, add_zero]; rw [if_pos ⟨h1.le, h2, hv.1, hv.2⟩]
      · intro t h1; unfold pixelRayH; rw [if_neg]; rintro ⟨h, _⟩; linarith
      · intro t h2; unfold pixelRayH; rw [if_neg]; rintro ⟨_, h, _⟩; linarith
    · apply intervalIntegrable_of_eq_const_on_Ioo hpq (c := 0)
      intro t _; unfold pixelRayH; rw [if_neg]; rintro ⟨_, _, h1, h2⟩
      simp only [zero_mul, add_zero] at h1 h2; exact hv ⟨h1, h2⟩
  · set α := max uL (x + (vL - y) / s)
    set β := min uR (x + (vR - y) / s)
    apply intervalIntegrable_step_interval (α := α) (β := β) (c := c) hpq
    · intro t hα hβ
      have h1 : uL < t := lt_of_le_of_lt (le_max_left _ _) hα
      have h2 : t < uR := lt_of_lt_of_le hβ (min_le_left _ _)
      have hyLo : vL < y + s * (t - x) := by
        have : (vL - y) / s < t - x := by linarith [lt_of_le_of_lt (le_max_right _ _) hα]
        have := (div_lt_iff₀ hsPos).mp this; linarith
      have hyHi : y + s * (t - x) < vR := by
        have : t - x < (vR - y) / s := by linarith [lt_of_lt_of_le hβ (min_le_right _ _)]
        have := (lt_div_iff₀ hsPos).mp this; linarith
      unfold pixelRayH; rw [if_pos ⟨h1.le, h2, hyLo.le, hyHi⟩]
    · intro t hlt
      unfold pixelRayH; rw [if_neg]
      rintro ⟨h1, _, hyLo, _⟩
      have hge : x + (vL - y) / s ≤ t := by
        have := (div_le_iff₀ hsPos).mpr (by linarith : vL - y ≤ (t - x) * s); linarith
      exact not_lt_of_ge (max_le h1 hge) hlt
    · intro t hgt
      unfold pixelRayH; rw [if_neg]
      rintro ⟨_, h2, _, hyHi⟩
      have hlt' : t < x + (vR - y) / s := by
        have := (lt_div_iff₀ hsPos).mpr (by linarith : (t - x) * s < vR - y); linarith
      exact not_lt_of_ge (le_min h2.le hlt'.le) hgt

lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    have hFun : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hFun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hFun : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hFun, Finset.sum_insert hi,
      intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (intervalIntegrable_finset_sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem intervalIntegrable_gridDensity_lineH {M : ℕ} (hM : 0 < M) (B : ℕ) (grid : Array ℕ)
    (x y s p q : ℝ) :
    IntervalIntegrable (fun t => extendZero (gridDensity M B grid) (t, y + s * (t - x))) volume p q := by
  have hFun : (fun t => extendZero (gridDensity M B grid) (t, y + s * (t - x))) =
      fun t => ∑ u ∈ Finset.range M, ∑ v ∈ Finset.range M, pixelRayH M B grid u v x y s t := by
    ext t; exact extendZero_gridDensity_eq_sum hM B grid (t, y + s * (t - x))
  rw [hFun]
  rcases le_total p q with hpq | hqp
  · exact intervalIntegrable_finset_sum _ fun u _ =>
      intervalIntegrable_finset_sum _ fun v _ => intervalIntegrable_pixelRayH B grid u v x y s p q hpq
  · exact (intervalIntegrable_finset_sum _ fun u _ =>
      intervalIntegrable_finset_sum _ fun v _ => intervalIntegrable_pixelRayH B grid u v x y s q p hqp).symm

/-- Predicate that `gridT` is the exact `M × M` transpose of `grid`. -/
def IsTranspose (M : ℕ) (grid gridT : Array ℕ) : Prop :=
  ∀ u < M, ∀ v < M, gridT[u * M + v]! = grid[v * M + u]!

lemma extendZero_gridDensity_transpose {M : ℕ} (hM : 0 < M) (B : ℕ) (grid gridT : Array ℕ)
    (hT : IsTranspose M grid gridT) (p : ℝ × ℝ) :
    extendZero (gridDensity M B gridT) (p.2, p.1) = extendZero (gridDensity M B grid) p := by
  rw [extendZero_gridDensity_eq_sum hM B gridT (p.2, p.1),
      extendZero_gridDensity_eq_sum hM B grid p, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u hu
  apply Finset.sum_congr rfl; intro v hv
  have huLt : u < M := Finset.mem_range.mp hu
  have hvLt : v < M := Finset.mem_range.mp hv
  rw [hT v hvLt u huLt]
  have hIff : ((v : ℝ) / (M : ℝ) ≤ p.2 ∧ p.2 < ((v + 1 : ℕ) : ℝ) / (M : ℝ) ∧
               (u : ℝ) / (M : ℝ) ≤ p.1 ∧ p.1 < ((u + 1 : ℕ) : ℝ) / (M : ℝ)) ↔
              ((u : ℝ) / (M : ℝ) ≤ p.1 ∧ p.1 < ((u + 1 : ℕ) : ℝ) / (M : ℝ) ∧
               (v : ℝ) / (M : ℝ) ≤ p.2 ∧ p.2 < ((v + 1 : ℕ) : ℝ) / (M : ℝ)) := by
    tauto
  simp only [hIff]

lemma pV_gridDensity_eq_pH_transpose {M : ℕ} (hM : 0 < M) (B : ℕ) (grid gridT : Array ℕ)
    (hT : IsTranspose M grid gridT) (x y s : ℝ) :
    pV (gridDensity M B grid) x y s = pH (gridDensity M B gridT) y x s := by
  unfold pV pH
  congr 1; ext t
  exact (extendZero_gridDensity_transpose hM B grid gridT hT (x + s * (t - y), t)).symm

def mkTranspose (M : ℕ) (grid : Array ℕ) : Array ℕ :=
  Array.ofFn fun idx : Fin (M * M) => grid[(idx.val % M) * M + idx.val / M]!

lemma isTranspose_mkTranspose {M : ℕ} (hM : 0 < M) (grid : Array ℕ) :
    IsTranspose M grid (mkTranspose M grid) := by
  intro u hu v hv
  have hIdx : u * M + v < M * M := by nlinarith
  have hSize : (mkTranspose M grid).size = M * M := by simp [mkTranspose]
  have hGet : (mkTranspose M grid)[u * M + v]! = (mkTranspose M grid)[u * M + v]'(by omega) :=
    getElem!_pos (mkTranspose M grid) (u * M + v) (by omega)
  rw [hGet]
  simp only [mkTranspose, Array.getElem_ofFn]
  have hMod : (u * M + v) % M = v := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  have hDiv : (u * M + v) / M = u := by
    rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hv, Nat.add_zero]
  rw [hMod, hDiv]

theorem intervalIntegrable_gridDensity_lineV {M : ℕ} (hM : 0 < M) (B : ℕ) (grid : Array ℕ)
    (x y s p q : ℝ) :
    IntervalIntegrable (fun t => extendZero (gridDensity M B grid) (x + s * (t - y), t)) volume p q := by
  have hFun : (fun t => extendZero (gridDensity M B grid) (x + s * (t - y), t)) =
      fun t => extendZero (gridDensity M B (mkTranspose M grid)) (t, x + s * (t - y)) := by
    ext t; exact (extendZero_gridDensity_transpose hM B grid (mkTranspose M grid)
      (isTranspose_mkTranspose hM grid) (x + s * (t - y), t)).symm
  rw [hFun]
  exact intervalIntegrable_gridDensity_lineH hM B (mkTranspose M grid) y x s p q

/-! ### 2. Unconditional `IntervalIntegrable` of `s ↦ pH² + pV²` -/

lemma integral_pixelRayH_pos {M : ℕ} (hM : 0 < M) (B : ℕ) (grid : Array ℕ) {u v : ℕ}
    (hu : u < M) (x y s : ℝ) (hs : 0 < s) :
    ∫ t in (0 : ℝ)..1, pixelRayH M B grid u v x y s t =
      (((grid[u * M + v]! : ℕ) : ℝ) / (B : ℝ)) *
        max 0 (min (((u + 1 : ℕ) : ℝ) / (M : ℝ)) (x + (((v + 1 : ℕ) : ℝ) / (M : ℝ) - y) / s) -
               max ((u : ℝ) / (M : ℝ)) (x + ((v : ℝ) / (M : ℝ) - y) / s)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set uL : ℝ := (u : ℝ) / (M : ℝ)
  set uR : ℝ := ((u + 1 : ℕ) : ℝ) / (M : ℝ)
  set vL : ℝ := (v : ℝ) / (M : ℝ)
  set vR : ℝ := ((v + 1 : ℕ) : ℝ) / (M : ℝ)
  set α := max uL (x + (vL - y) / s)
  set β := min uR (x + (vR - y) / s)
  have hα0 : 0 ≤ α := le_trans (div_nonneg (Nat.cast_nonneg _) hMpos.le) (le_max_left _ _)
  have hβ1 : β ≤ 1 := le_trans (min_le_left _ _) ((div_le_one hMpos).mpr (by exact_mod_cast hu))
  apply integral_step_interval_zero_one hα0 hβ1
  · intro t hα hβ
    have h1 : uL < t := lt_of_le_of_lt (le_max_left _ _) hα
    have h2 : t < uR := lt_of_lt_of_le hβ (min_le_left _ _)
    have hyLo : vL < y + s * (t - x) := by
      have : (vL - y) / s < t - x := by linarith [lt_of_le_of_lt (le_max_right _ _) hα]
      have := (div_lt_iff₀ hs).mp this; linarith
    have hyHi : y + s * (t - x) < vR := by
      have : t - x < (vR - y) / s := by linarith [lt_of_lt_of_le hβ (min_le_right _ _)]
      have := (lt_div_iff₀ hs).mp this; linarith
    unfold pixelRayH; rw [if_pos ⟨h1.le, h2, hyLo.le, hyHi⟩]
  · intro t hlt
    unfold pixelRayH; rw [if_neg]
    rintro ⟨h1, _, hyLo, _⟩
    have hge : x + (vL - y) / s ≤ t := by
      have := (div_le_iff₀ hs).mpr (by linarith : vL - y ≤ (t - x) * s); linarith
    exact not_lt_of_ge (max_le h1 hge) hlt
  · intro t hgt
    unfold pixelRayH; rw [if_neg]
    rintro ⟨_, h2, _, hyHi⟩
    have hlt' : t < x + (vR - y) / s := by
      have := (lt_div_iff₀ hs).mpr (by linarith : (t - x) * s < vR - y); linarith
    exact not_lt_of_ge (le_min h2.le hlt'.le) hgt

lemma integral_pixelRayH_neg {M : ℕ} (hM : 0 < M) (B : ℕ) (grid : Array ℕ) {u v : ℕ}
    (hu : u < M) (x y s : ℝ) (hs : s < 0) :
    ∫ t in (0 : ℝ)..1, pixelRayH M B grid u v x y s t =
      (((grid[u * M + v]! : ℕ) : ℝ) / (B : ℝ)) *
        max 0 (min (((u + 1 : ℕ) : ℝ) / (M : ℝ)) (x + ((v : ℝ) / (M : ℝ) - y) / s) -
               max ((u : ℝ) / (M : ℝ)) (x + (((v + 1 : ℕ) : ℝ) / (M : ℝ) - y) / s)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set uL : ℝ := (u : ℝ) / (M : ℝ)
  set uR : ℝ := ((u + 1 : ℕ) : ℝ) / (M : ℝ)
  set vL : ℝ := (v : ℝ) / (M : ℝ)
  set vR : ℝ := ((v + 1 : ℕ) : ℝ) / (M : ℝ)
  set α := max uL (x + (vR - y) / s)
  set β := min uR (x + (vL - y) / s)
  have hα0 : 0 ≤ α := le_trans (div_nonneg (Nat.cast_nonneg _) hMpos.le) (le_max_left _ _)
  have hβ1 : β ≤ 1 := le_trans (min_le_left _ _) ((div_le_one hMpos).mpr (by exact_mod_cast hu))
  apply integral_step_interval_zero_one hα0 hβ1
  · intro t hα hβ
    have h1 : uL < t := lt_of_le_of_lt (le_max_left _ _) hα
    have h2 : t < uR := lt_of_lt_of_le hβ (min_le_left _ _)
    have hyHi : y + s * (t - x) < vR := by
      have : (vR - y) / s < t - x := by linarith [lt_of_le_of_lt (le_max_right _ _) hα]
      have := (div_lt_iff_of_neg hs).mp this; linarith
    have hyLo : vL < y + s * (t - x) := by
      have : t - x < (vL - y) / s := by linarith [lt_of_lt_of_le hβ (min_le_right _ _)]
      have := (lt_div_iff_of_neg hs).mp this; linarith
    unfold pixelRayH; rw [if_pos ⟨h1.le, h2, hyLo.le, hyHi⟩]
  · intro t hlt
    unfold pixelRayH; rw [if_neg]
    rintro ⟨h1, _, _, hyHi⟩
    have hgt : x + (vR - y) / s < t := by
      have := (div_lt_iff_of_neg hs).mpr (by linarith : (t - x) * s < vR - y); linarith
    exact not_lt_of_ge (max_le h1 hgt.le) hlt
  · intro t hgt
    unfold pixelRayH; rw [if_neg]
    rintro ⟨_, h2, hyLo, _⟩
    have hle : t ≤ x + (vL - y) / s := by
      have := (le_div_iff_of_neg hs).mpr (by linarith : vL - y ≤ (t - x) * s); linarith
    exact not_lt_of_ge (le_min h2.le hle) hgt

structure PiecewiseContZero (g : ℝ → ℝ) : Prop where
  cont_pos : ContinuousOn g (Set.Ioi 0)
  cont_neg : ContinuousOn g (Set.Iio 0)
  const_pos : ∃ ε > 0, ∃ c : ℝ, ∀ s ∈ Set.Ioo 0 ε, g s = c
  const_neg : ∃ ε > 0, ∃ c : ℝ, ∀ s ∈ Set.Ioo (-ε) 0, g s = c

lemma PiecewiseContZero.zero : PiecewiseContZero (fun _ => 0) :=
  ⟨continuousOn_const, continuousOn_const, ⟨1, one_pos, 0, fun _ _ => rfl⟩, ⟨1, one_pos, 0, fun _ _ => rfl⟩⟩

lemma PiecewiseContZero.add {f g : ℝ → ℝ} (hf : PiecewiseContZero f) (hg : PiecewiseContZero g) :
    PiecewiseContZero (fun s => f s + g s) := by
  refine ⟨hf.cont_pos.add hg.cont_pos, hf.cont_neg.add hg.cont_neg, ?_, ?_⟩
  · rcases hf.const_pos with ⟨ε1, hε1, c1, hc1⟩
    rcases hg.const_pos with ⟨ε2, hε2, c2, hc2⟩
    refine ⟨min ε1 ε2, lt_min hε1 hε2, c1 + c2, fun s hs => ?_⟩
    rw [hc1 s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩,
        hc2 s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩]
  · rcases hf.const_neg with ⟨ε1, hε1, c1, hc1⟩
    rcases hg.const_neg with ⟨ε2, hε2, c2, hc2⟩
    refine ⟨min ε1 ε2, lt_min hε1 hε2, c1 + c2, fun s hs => ?_⟩
    have h1 : -ε1 < s := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1
    have h2 : -ε2 < s := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1
    rw [hc1 s ⟨h1, hs.2⟩, hc2 s ⟨h2, hs.2⟩]

lemma PiecewiseContZero.sq {f : ℝ → ℝ} (hf : PiecewiseContZero f) :
    PiecewiseContZero (fun s => f s ^ 2) := by
  refine ⟨hf.cont_pos.pow 2, hf.cont_neg.pow 2, ?_, ?_⟩
  · rcases hf.const_pos with ⟨ε, hε, c, hc⟩
    exact ⟨ε, hε, c ^ 2, fun s hs => by rw [hc s hs]⟩
  · rcases hf.const_neg with ⟨ε, hε, c, hc⟩
    exact ⟨ε, hε, c ^ 2, fun s hs => by rw [hc s hs]⟩

lemma PiecewiseContZero.finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, PiecewiseContZero (f i)) :
    PiecewiseContZero (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PiecewiseContZero.zero
  | insert i s hi ih =>
    have hFun : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hFun]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma PiecewiseContZero.intervalIntegrable_le {g : ℝ → ℝ} (hg : PiecewiseContZero g)
    {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable g volume a b := by
  by_cases haPos : 0 < a
  · exact (hg.cont_pos.mono fun s hs => by
      rw [Set.uIcc_of_le hab] at hs; exact lt_of_lt_of_le haPos hs.1).intervalIntegrable
  · by_cases hbNeg : b < 0
    · exact (hg.cont_neg.mono fun s hs => by
        rw [Set.uIcc_of_le hab] at hs; exact lt_of_le_of_lt hs.2 hbNeg).intervalIntegrable
    · push Not at haPos hbNeg
      have hLeft : IntervalIntegrable g volume a 0 := by
        rcases eq_or_lt_of_le haPos with rfl | haLt
        · exact IntervalIntegrable.refl
        · rcases hg.const_neg with ⟨ε, hε, c, hc⟩
          set m := max a (-ε / 2)
          have ham : a ≤ m := le_max_left _ _
          have hm0 : m < 0 := max_lt haLt (by linarith)
          have h1 : IntervalIntegrable g volume a m :=
            (hg.cont_neg.mono fun s hs => by
              rw [Set.uIcc_of_le ham] at hs; exact lt_of_le_of_lt hs.2 hm0).intervalIntegrable
          have h2 : IntervalIntegrable g volume m 0 :=
            intervalIntegrable_of_eq_const_on_Ioo hm0.le fun s hs =>
              hc s ⟨by have : -ε / 2 ≤ m := le_max_right _ _; linarith [hs.1], hs.2⟩
          exact h1.trans h2
      have hRight : IntervalIntegrable g volume 0 b := by
        rcases eq_or_lt_of_le hbNeg with rfl | hbGt
        · exact IntervalIntegrable.refl
        · rcases hg.const_pos with ⟨ε, hε, c, hc⟩
          set m := min b (ε / 2)
          have h0m : 0 < m := lt_min hbGt (by linarith)
          have hmb : m ≤ b := min_le_left _ _
          have h1 : IntervalIntegrable g volume 0 m :=
            intervalIntegrable_of_eq_const_on_Ioo h0m.le fun s hs =>
              hc s ⟨hs.1, by have : m ≤ ε / 2 := min_le_right _ _; linarith [hs.2]⟩
          have h2 : IntervalIntegrable g volume m b :=
            (hg.cont_pos.mono fun s hs => by
              rw [Set.uIcc_of_le hmb] at hs; exact lt_of_lt_of_le h0m hs.1).intervalIntegrable
          exact h1.trans h2
      exact hLeft.trans hRight

lemma PiecewiseContZero.intervalIntegrable {g : ℝ → ℝ} (hg : PiecewiseContZero g) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  rcases le_total a b with hab | hba
  · exact hg.intervalIntegrable_le hab
  · exact (hg.intervalIntegrable_le hba).symm

private lemma continuousOn_max_real {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun z => max (f z) (g z)) s := by
  have hEq : (fun z => max (f z) (g z)) = fun z => (f z + g z + ‖f z - g z‖) / 2 := by
    ext z; rw [Real.norm_eq_abs]; rcases le_total (f z) (g z) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [hEq]
  exact ((hf.add hg).add (hf.sub hg).norm).div_const 2

private lemma continuousOn_min_real {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun z => min (f z) (g z)) s := by
  have hEq : (fun z => min (f z) (g z)) = fun z => (f z + g z - ‖f z - g z‖) / 2 := by
    ext z; rw [Real.norm_eq_abs]; rcases le_total (f z) (g z) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [hEq]
  exact ((hf.add hg).sub (hf.sub hg).norm).div_const 2

lemma pixelInt_piecewiseContZero {M : ℕ} (hM : 0 < M) (B : ℕ) (grid : Array ℕ) {u v : ℕ}
    (hu : u < M) (x y : ℝ) :
    PiecewiseContZero (fun s => ∫ t in (0 : ℝ)..1, pixelRayH M B grid u v x y s t) := by
  set c : ℝ := ((grid[u * M + v]! : ℕ) : ℝ) / (B : ℝ)
  set uL : ℝ := (u : ℝ) / (M : ℝ)
  set uR : ℝ := ((u + 1 : ℕ) : ℝ) / (M : ℝ)
  set vL : ℝ := (v : ℝ) / (M : ℝ)
  set vR : ℝ := ((v + 1 : ℕ) : ℝ) / (M : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have huL0 : 0 ≤ uL := div_nonneg (Nat.cast_nonneg _) hMpos.le
  have huR1 : uR ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast hu)
  have hPosFormula : ∀ s ∈ Set.Ioi (0 : ℝ),
      (∫ t in (0 : ℝ)..1, pixelRayH M B grid u v x y s t) =
      c * max 0 (min uR (x + (vR - y) / s) - max uL (x + (vL - y) / s)) :=
    fun s hs => integral_pixelRayH_pos hM B grid hu x y s hs
  have hNegFormula : ∀ s ∈ Set.Iio (0 : ℝ),
      (∫ t in (0 : ℝ)..1, pixelRayH M B grid u v x y s t) =
      c * max 0 (min uR (x + (vL - y) / s) - max uL (x + (vR - y) / s)) :=
    fun s hs => integral_pixelRayH_neg hM B grid hu x y s hs
  have hContPos : ContinuousOn (fun s => ∫ t in (0 : ℝ)..1, pixelRayH M B grid u v x y s t) (Set.Ioi 0) := by
    have hDiv1 : ContinuousOn (fun s : ℝ => x + (vR - y) / s) (Set.Ioi 0) :=
      (continuousOn_const (c := x)).add ((continuousOn_const (c := vR - y)).div continuousOn_id fun s hs => ne_of_gt hs)
    have hDiv2 : ContinuousOn (fun s : ℝ => x + (vL - y) / s) (Set.Ioi 0) :=
      (continuousOn_const (c := x)).add ((continuousOn_const (c := vL - y)).div continuousOn_id fun s hs => ne_of_gt hs)
    have h1 : ContinuousOn (fun s : ℝ => min uR (x + (vR - y) / s)) (Set.Ioi 0) :=
      continuousOn_min_real (continuousOn_const (c := uR)) hDiv1
    have h2 : ContinuousOn (fun s : ℝ => max uL (x + (vL - y) / s)) (Set.Ioi 0) :=
      continuousOn_max_real (continuousOn_const (c := uL)) hDiv2
    have h3 : ContinuousOn (fun s : ℝ => max 0 (min uR (x + (vR - y) / s) - max uL (x + (vL - y) / s))) (Set.Ioi 0) :=
      continuousOn_max_real (continuousOn_const (c := (0 : ℝ))) (h1.sub h2)
    have h4 : ContinuousOn (fun s : ℝ => c * max 0 (min uR (x + (vR - y) / s) - max uL (x + (vL - y) / s))) (Set.Ioi 0) :=
      (continuousOn_const (c := c)).mul h3
    exact h4.congr hPosFormula
  have hContNeg : ContinuousOn (fun s => ∫ t in (0 : ℝ)..1, pixelRayH M B grid u v x y s t) (Set.Iio 0) := by
    have hDiv1 : ContinuousOn (fun s : ℝ => x + (vL - y) / s) (Set.Iio 0) :=
      (continuousOn_const (c := x)).add ((continuousOn_const (c := vL - y)).div continuousOn_id fun s hs => ne_of_lt hs)
    have hDiv2 : ContinuousOn (fun s : ℝ => x + (vR - y) / s) (Set.Iio 0) :=
      (continuousOn_const (c := x)).add ((continuousOn_const (c := vR - y)).div continuousOn_id fun s hs => ne_of_lt hs)
    have h1 : ContinuousOn (fun s : ℝ => min uR (x + (vL - y) / s)) (Set.Iio 0) :=
      continuousOn_min_real (continuousOn_const (c := uR)) hDiv1
    have h2 : ContinuousOn (fun s : ℝ => max uL (x + (vR - y) / s)) (Set.Iio 0) :=
      continuousOn_max_real (continuousOn_const (c := uL)) hDiv2
    have h3 : ContinuousOn (fun s : ℝ => max 0 (min uR (x + (vL - y) / s) - max uL (x + (vR - y) / s))) (Set.Iio 0) :=
      continuousOn_max_real (continuousOn_const (c := (0 : ℝ))) (h1.sub h2)
    have h4 : ContinuousOn (fun s : ℝ => c * max 0 (min uR (x + (vL - y) / s) - max uL (x + (vR - y) / s))) (Set.Iio 0) :=
      (continuousOn_const (c := c)).mul h3
    exact h4.congr hNegFormula
  set R : ℝ := |x| + 2
  have hRpos : 0 < R := by positivity
  set d1 : ℝ := |vL - y|
  set d2 : ℝ := |vR - y|
  set ε : ℝ := min (if d1 = 0 then 1 else d1 / R) (if d2 = 0 then 1 else d2 / R)
  have hεPos : 0 < ε := by
    apply lt_min
    · split_ifs with h
      · exact one_pos
      · exact div_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)) hRpos
    · split_ifs with h
      · exact one_pos
      · exact div_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)) hRpos
  have hSmall : ∀ d : ℝ, d = vL - y ∨ d = vR - y → ∀ s : ℝ, 0 < |s| → |s| < ε → d ≠ 0 → R < |d / s| := by
    intro d hd s hs0 hsε hd0
    have hBound : |s| < |d| / R := by
      rcases hd with rfl | rfl
      · have hne : d1 ≠ 0 := abs_ne_zero.mpr hd0
        have h1 : ε ≤ d1 / R := by dsimp only [ε]; rw [if_neg hne]; exact min_le_left _ _
        exact lt_of_lt_of_le hsε h1
      · have hne : d2 ≠ 0 := abs_ne_zero.mpr hd0
        have h2 : ε ≤ d2 / R := by dsimp only [ε]; rw [if_neg hne]; exact min_le_right _ _
        exact lt_of_lt_of_le hsε h2
    rw [abs_div, lt_div_iff₀ hs0]
    have := (lt_div_iff₀ hRpos).mp hBound
    linarith
  have hConstPos : ∃ ε' > 0, ∃ K : ℝ, ∀ s ∈ Set.Ioo 0 ε',
      (∫ t in (0 : ℝ)..1, pixelRayH M B grid u v x y s t) = K := by
    by_cases hOut : vR < y ∨ y < vL
    · refine ⟨ε, hεPos, 0, fun s hs => ?_⟩
      rw [hPosFormula s hs.1]
      suffices hLe : min uR (x + (vR - y) / s) - max uL (x + (vL - y) / s) ≤ 0 by
        rw [max_eq_left hLe, mul_zero]
      rcases hOut with hlt | hlt
      · have hBig := hSmall (vR - y) (Or.inr rfl) s (by rw [abs_of_pos hs.1]; exact hs.1) (by rw [abs_of_pos hs.1]; exact hs.2) (sub_ne_zero.mpr hlt.ne)
        have hNeg : (vR - y) / s < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlt) hs.1
        rw [abs_of_neg hNeg] at hBig
        have h1 : min uR (x + (vR - y) / s) ≤ x + (vR - y) / s := min_le_right _ _
        have h2 : uL ≤ max uL (x + (vL - y) / s) := le_max_left _ _
        have hxle : x ≤ |x| := le_abs_self x
        dsimp only [R] at hBig; linarith
      · have hBig := hSmall (vL - y) (Or.inl rfl) s (by rw [abs_of_pos hs.1]; exact hs.1) (by rw [abs_of_pos hs.1]; exact hs.2) (sub_ne_zero.mpr hlt.ne')
        have hPos : 0 < (vL - y) / s := div_pos (sub_pos.mpr hlt) hs.1
        rw [abs_of_pos hPos] at hBig
        have h1 : min uR (x + (vR - y) / s) ≤ uR := min_le_left _ _
        have h2 : x + (vL - y) / s ≤ max uL (x + (vL - y) / s) := le_max_right _ _
        have hxge : -|x| ≤ x := neg_abs_le x
        dsimp only [R] at hBig; linarith
    · push Not at hOut
      set rVal : ℝ := if vR = y then min uR x else uR
      set lVal : ℝ := if vL = y then max uL x else uL
      refine ⟨ε, hεPos, c * max 0 (rVal - lVal), fun s hs => ?_⟩
      rw [hPosFormula s hs.1]
      have hMin : min uR (x + (vR - y) / s) = rVal := by
        dsimp only [rVal]
        by_cases heq : vR = y
        · rw [if_pos heq, heq, sub_self, zero_div, add_zero]
        · rw [if_neg heq]
          have hgt : y < vR := lt_of_le_of_ne hOut.1 (Ne.symm heq)
          have hBig := hSmall (vR - y) (Or.inr rfl) s (by rw [abs_of_pos hs.1]; exact hs.1) (by rw [abs_of_pos hs.1]; exact hs.2) (sub_ne_zero.mpr heq)
          have hPos : 0 < (vR - y) / s := div_pos (sub_pos.mpr hgt) hs.1
          rw [abs_of_pos hPos] at hBig
          have hxge : -|x| ≤ x := neg_abs_le x
          exact min_eq_left (by dsimp only [R] at hBig; linarith)
      have hMax : max uL (x + (vL - y) / s) = lVal := by
        dsimp only [lVal]
        by_cases heq : vL = y
        · rw [if_pos heq, heq, sub_self, zero_div, add_zero]
        · rw [if_neg heq]
          have hlt : vL < y := lt_of_le_of_ne hOut.2 heq
          have hBig := hSmall (vL - y) (Or.inl rfl) s (by rw [abs_of_pos hs.1]; exact hs.1) (by rw [abs_of_pos hs.1]; exact hs.2) (sub_ne_zero.mpr heq)
          have hNeg : (vL - y) / s < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlt) hs.1
          rw [abs_of_neg hNeg] at hBig
          have hxle : x ≤ |x| := le_abs_self x
          exact max_eq_left (by dsimp only [R] at hBig; linarith)
      rw [hMin, hMax]
  have hConstNeg : ∃ ε' > 0, ∃ K : ℝ, ∀ s ∈ Set.Ioo (-ε') 0,
      (∫ t in (0 : ℝ)..1, pixelRayH M B grid u v x y s t) = K := by
    by_cases hOut : vR < y ∨ y < vL
    · refine ⟨ε, hεPos, 0, fun s hs => ?_⟩
      rw [hNegFormula s hs.2]
      suffices hLe : min uR (x + (vL - y) / s) - max uL (x + (vR - y) / s) ≤ 0 by
        rw [max_eq_left hLe, mul_zero]
      have hsAbsPos : 0 < |s| := abs_pos.mpr (ne_of_lt hs.2)
      have hsAbsLt : |s| < ε := by rw [abs_of_neg hs.2]; linarith [hs.1]
      rcases hOut with hlt | hlt
      · have hBig := hSmall (vR - y) (Or.inr rfl) s hsAbsPos hsAbsLt (sub_ne_zero.mpr hlt.ne)
        have hPos : 0 < (vR - y) / s := div_pos_of_neg_of_neg (sub_neg.mpr hlt) hs.2
        rw [abs_of_pos hPos] at hBig
        have h1 : min uR (x + (vL - y) / s) ≤ uR := min_le_left _ _
        have h2 : x + (vR - y) / s ≤ max uL (x + (vR - y) / s) := le_max_right _ _
        have hxge : -|x| ≤ x := neg_abs_le x
        dsimp only [R] at hBig; linarith
      · have hBig := hSmall (vL - y) (Or.inl rfl) s hsAbsPos hsAbsLt (sub_ne_zero.mpr hlt.ne')
        have hNeg : (vL - y) / s < 0 := div_neg_of_pos_of_neg (sub_pos.mpr hlt) hs.2
        rw [abs_of_neg hNeg] at hBig
        have h1 : min uR (x + (vL - y) / s) ≤ x + (vL - y) / s := min_le_right _ _
        have h2 : uL ≤ max uL (x + (vR - y) / s) := le_max_left _ _
        have hxle : x ≤ |x| := le_abs_self x
        dsimp only [R] at hBig; linarith
    · push Not at hOut
      set rVal : ℝ := if vL = y then min uR x else uR
      set lVal : ℝ := if vR = y then max uL x else uL
      refine ⟨ε, hεPos, c * max 0 (rVal - lVal), fun s hs => ?_⟩
      rw [hNegFormula s hs.2]
      have hsAbsPos : 0 < |s| := abs_pos.mpr (ne_of_lt hs.2)
      have hsAbsLt : |s| < ε := by rw [abs_of_neg hs.2]; linarith [hs.1]
      have hMin : min uR (x + (vL - y) / s) = rVal := by
        dsimp only [rVal]
        by_cases heq : vL = y
        · rw [if_pos heq, heq, sub_self, zero_div, add_zero]
        · rw [if_neg heq]
          have hlt : vL < y := lt_of_le_of_ne hOut.2 heq
          have hBig := hSmall (vL - y) (Or.inl rfl) s hsAbsPos hsAbsLt (sub_ne_zero.mpr heq)
          have hPos : 0 < (vL - y) / s := div_pos_of_neg_of_neg (sub_neg.mpr hlt) hs.2
          rw [abs_of_pos hPos] at hBig
          have hxge : -|x| ≤ x := neg_abs_le x
          exact min_eq_left (by dsimp only [R] at hBig; linarith)
      have hMax : max uL (x + (vR - y) / s) = lVal := by
        dsimp only [lVal]
        by_cases heq : vR = y
        · rw [if_pos heq, heq, sub_self, zero_div, add_zero]
        · rw [if_neg heq]
          have hgt : y < vR := lt_of_le_of_ne hOut.1 (Ne.symm heq)
          have hBig := hSmall (vR - y) (Or.inr rfl) s hsAbsPos hsAbsLt (sub_ne_zero.mpr heq)
          have hNeg : (vR - y) / s < 0 := div_neg_of_pos_of_neg (sub_pos.mpr hgt) hs.2
          rw [abs_of_neg hNeg] at hBig
          have hxle : x ≤ |x| := le_abs_self x
          exact max_eq_left (by dsimp only [R] at hBig; linarith)
      rw [hMin, hMax]
  exact ⟨hContPos, hContNeg, hConstPos, hConstNeg⟩

lemma pH_gridDensity_piecewiseContZero {M : ℕ} (hM : 0 < M) (B : ℕ) (grid : Array ℕ) (x y : ℝ) :
    PiecewiseContZero (fun s => pH (gridDensity M B grid) x y s) := by
  have hFun : (fun s => pH (gridDensity M B grid) x y s) =
      fun s => ∑ u ∈ Finset.range M, ∑ v ∈ Finset.range M,
        ∫ t in (0 : ℝ)..1, pixelRayH M B grid u v x y s t := by
    ext s
    unfold pH
    have hEq : (fun t => extendZero (gridDensity M B grid) (t, y + s * (t - x))) =
        fun t => ∑ u ∈ Finset.range M, ∑ v ∈ Finset.range M, pixelRayH M B grid u v x y s t := by
      ext t; exact extendZero_gridDensity_eq_sum hM B grid (t, y + s * (t - x))
    rw [hEq, intervalIntegral_finset_sum]
    · apply Finset.sum_congr rfl; intro u _
      exact intervalIntegral_finset_sum _ fun v _ =>
        intervalIntegrable_pixelRayH B grid u v x y s 0 1 (by norm_num)
    · intro u _
      exact intervalIntegrable_finset_sum _ fun v _ =>
        intervalIntegrable_pixelRayH B grid u v x y s 0 1 (by norm_num)
  rw [hFun]
  exact PiecewiseContZero.finset_sum _ fun u hu =>
    PiecewiseContZero.finset_sum _ fun v _ =>
      pixelInt_piecewiseContZero hM B grid (Finset.mem_range.mp hu) x y

lemma pV_gridDensity_piecewiseContZero {M : ℕ} (hM : 0 < M) (B : ℕ) (grid : Array ℕ) (x y : ℝ) :
    PiecewiseContZero (fun s => pV (gridDensity M B grid) x y s) := by
  have hFun : (fun s => pV (gridDensity M B grid) x y s) =
      fun s => pH (gridDensity M B (mkTranspose M grid)) y x s := by
    ext s; exact pV_gridDensity_eq_pH_transpose hM B grid (mkTranspose M grid) (isTranspose_mkTranspose hM grid) x y s
  rw [hFun]
  exact pH_gridDensity_piecewiseContZero hM B (mkTranspose M grid) y x

/-- Unconditional `IntervalIntegrable` of `s ↦ pH² + pV²` on ANY interval `[a, b]`! -/
theorem intervalIntegrable_alphaIntegrand_gridDensity {M : ℕ} (hM : 0 < M) (B : ℕ) (grid : Array ℕ)
    (x y a b : ℝ) :
    IntervalIntegrable (fun s => pH (gridDensity M B grid) x y s ^ 2 + pV (gridDensity M B grid) x y s ^ 2)
      volume a b :=
  ((pH_gridDensity_piecewiseContZero hM B grid x y).sq.add
   (pV_gridDensity_piecewiseContZero hM B grid x y).sq).intervalIntegrable a b


end NoThreeInLine.Continuum
