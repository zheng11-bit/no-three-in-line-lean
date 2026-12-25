import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloOsc2AndRS

/-!
# Concrete `I_glo` Coordinate-2 Macro Oscillation Bounds (`ConcreteGloOsc2Bound`)

Proves the elementary number-theoretic and geometric building blocks for the `osc2_macro_err`
term of `egloBand3_signed_drift_decomp_clean` with **ZERO `sorry`, ZERO `native_decide`,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Exact Elementary Chord-Length Function (`rectChordLenH`, `rectChordLenV`) & `2/τ²` Lipschitz**:
   Pure `max`/`min` algebraic formula (zero Lebesgue integrals!) giving `|rectChordLenH(s') - rectChordLenH(s)| ≤ 2 |s' - s| / τ²`
   whenever `s, s'` share sign and `|s|, |s'| ≥ τ`;
2. **Exact Integer Progression Rounding (`card_int_in_interval_approx`, `card_collinear_rect_approx_chord_H/V`)**:
   `|band3CollinearPairs RB2 v R_lat {w} - g * (n / rInf(w - v)) * rectChordLen(v/n, s_w)| ≤ 5`;
3. **Elementary `G ≪ L` Truncated Möbius Rectangle Average (`avg_gcd_cutoff_rect_approx`)**:
   On ANY interior micro-square `R_sq = [u₀, u₀ + L₁) × [v₀, v₀ + L₂)`, the average of
   `g * 1_{gcd(w - v) = g ≤ G}` matches `(∑_{g=1}^G 1/g) * (∑_{k=1}^K μ(k)/k²)` (completely
   independent of `R_sq`!) up to `O((G / L_min) (1 + ln K) + (1 / K) (1 + ln n) + G n / L_min²)`.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators ArithmeticFunction.Moebius
open Classical
open ArithmeticFunction
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Purely Algebraic Rectangle Chord Length & `2 / τ²` Slope Lipschitz -/

/-- Purely algebraic horizontal chord length of axis-aligned rectangle `[x₁, x₂) × [y₁, y₂)`
    along the line through `(x, y)` of nonzero slope `s`. -/
noncomputable def rectChordLenH (x₁ x₂ y₁ y₂ x y s : ℝ) : ℝ :=
  if 0 < s then max 0 (min x₂ (x + (y₂ - y) / s) - max x₁ (x + (y₁ - y) / s))
  else          max 0 (min x₂ (x + (y₁ - y) / s) - max x₁ (x + (y₂ - y) / s))

/-- Vertical counterpart (swapping `x ↔ y`). -/
noncomputable def rectChordLenV (x₁ x₂ y₁ y₂ x y s : ℝ) : ℝ :=
  rectChordLenH y₁ y₂ x₁ x₂ y x s

lemma rectChordLenH_nonneg (x₁ x₂ y₁ y₂ x y s : ℝ) :
    0 ≤ rectChordLenH x₁ x₂ y₁ y₂ x y s := by
  unfold rectChordLenH; split_ifs <;> exact le_max_left _ _

lemma rectChordLenH_le_one {x₁ x₂ y₁ y₂ x y s : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : x₂ ≤ 1) :
    rectChordLenH x₁ x₂ y₁ y₂ x y s ≤ 1 := by
  unfold rectChordLenH
  split_ifs
  · exact max_le (by norm_num) (by linarith [min_le_left x₂ (x + (y₂ - y) / s), le_max_left x₁ (x + (y₁ - y) / s)])
  · exact max_le (by norm_num) (by linarith [min_le_left x₂ (x + (y₁ - y) / s), le_max_left x₁ (x + (y₂ - y) / s)])

private lemma abs_max0_min_max_two {x₁ x₂ u₁ u₂ v₁ v₂ : ℝ} :
    |max 0 (min x₂ u₂ - max x₁ u₁) - max 0 (min x₂ v₂ - max x₁ v₁)| ≤
      |u₂ - v₂| + |u₁ - v₁| := by
  have hMin : |min x₂ u₂ - min x₂ v₂| ≤ |u₂ - v₂| := by
    rw [abs_le]
    rcases le_total x₂ u₂ with h1 | h1 <;> rcases le_total x₂ v₂ with h2 | h2 <;>
      simp [min_eq_left, min_eq_right, h1, h2] <;>
      constructor <;> linarith [le_abs_self (u₂ - v₂), neg_le_abs (u₂ - v₂)]
  have hMax : |max x₁ u₁ - max x₁ v₁| ≤ |u₁ - v₁| := by
    rw [abs_le]
    rcases le_total x₁ u₁ with h1 | h1 <;> rcases le_total x₁ v₁ with h2 | h2 <;>
      simp [max_eq_left, max_eq_right, h1, h2] <;>
      constructor <;> linarith [le_abs_self (u₁ - v₁), neg_le_abs (u₁ - v₁)]
  have hMax0 : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
    rw [abs_le]
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp [max_eq_left, max_eq_right, ha, hb] <;>
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  refine (hMax0 _ _).trans ?_
  have hEq : (min x₂ u₂ - max x₁ u₁) - (min x₂ v₂ - max x₁ v₁) =
      (min x₂ u₂ - min x₂ v₂) + -(max x₁ u₁ - max x₁ v₁) := by ring
  rw [hEq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]; linarith

/-- **POINTWISE `2 / τ²` SLOPE LIPSCHITZ FOR `rectChordLenH`**:
    When `s, s'` have the same sign (`0 < s * s'`) and `|s|, |s'| ≥ τ > 0`, and `y, y₁, y₂ ∈ [0, 1]`:
    `|rectChordLenH(s') - rectChordLenH(s)| ≤ 2 * |s' - s| / τ²`. -/
theorem rectChordLenH_slope_lip {x₁ x₂ y₁ y₂ x y s s' τ : ℝ}
    (hy₁0 : 0 ≤ y₁) (hy₁1 : y₁ ≤ 1) (hy₂0 : 0 ≤ y₂) (hy₂1 : y₂ ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hτ : 0 < τ) (hs : τ ≤ |s|) (hs' : τ ≤ |s'|) (hSame : 0 < s * s') :
    |rectChordLenH x₁ x₂ y₁ y₂ x y s' - rectChordLenH x₁ x₂ y₁ y₂ x y s| ≤
      2 * |s' - s| / τ ^ 2 := by
  have hsNe : s ≠ 0 := by intro h0; rw [h0, zero_mul] at hSame; linarith
  have hs'Ne : s' ≠ 0 := by intro h0; rw [h0, mul_zero] at hSame; linarith
  have hSignIff : 0 < s' ↔ 0 < s := by
    constructor <;> intro h
    · by_contra hLe; push Not at hLe; nlinarith
    · by_contra hLe; push Not at hLe; nlinarith
  have hTerm : ∀ y₀ : ℝ, 0 ≤ y₀ → y₀ ≤ 1 →
      |(x + (y₀ - y) / s') - (x + (y₀ - y) / s)| ≤ |s' - s| / τ ^ 2 := by
    intro y₀ h0 h1
    have hEq : (x + (y₀ - y) / s') - (x + (y₀ - y) / s) = -(y₀ - y) * (s' - s) / (s' * s) := by
      field_simp [hsNe, hs'Ne]; ring
    rw [hEq, abs_div, abs_mul, abs_neg, abs_mul]
    have hY : |y₀ - y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hDenGe : τ ^ 2 ≤ |s'| * |s| := by
      rw [sq]; exact mul_le_mul hs' hs hτ.le (le_trans hτ.le hs')
    have hDenPos : 0 < |s'| * |s| := mul_pos (lt_of_lt_of_le hτ hs') (lt_of_lt_of_le hτ hs)
    calc |y₀ - y| * |s' - s| / (|s'| * |s|)
        ≤ 1 * |s' - s| / (|s'| * |s|) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hY (abs_nonneg _)) hDenPos.le
      _ = |s' - s| / (|s'| * |s|) := by ring
      _ ≤ |s' - s| / τ ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hτ) hDenGe
  have h2x : |s' - s| / τ ^ 2 + |s' - s| / τ ^ 2 = 2 * |s' - s| / τ ^ 2 := by ring
  unfold rectChordLenH
  by_cases hPos : 0 < s
  · rw [if_pos (hSignIff.mpr hPos), if_pos hPos]
    have h1 := hTerm y₂ hy₂0 hy₂1; have h2 := hTerm y₁ hy₁0 hy₁1
    have hTri := abs_max0_min_max_two (x₁ := x₁) (x₂ := x₂)
      (u₁ := x + (y₁ - y) / s') (u₂ := x + (y₂ - y) / s')
      (v₁ := x + (y₁ - y) / s) (v₂ := x + (y₂ - y) / s)
    linarith
  · rw [if_neg (mt hSignIff.mp hPos), if_neg hPos]
    have h1 := hTerm y₁ hy₁0 hy₁1; have h2 := hTerm y₂ hy₂0 hy₂1
    have hTri := abs_max0_min_max_two (x₁ := x₁) (x₂ := x₂)
      (u₁ := x + (y₂ - y) / s') (u₂ := x + (y₁ - y) / s')
      (v₁ := x + (y₂ - y) / s) (v₂ := x + (y₁ - y) / s)
    linarith

theorem rectChordLenV_slope_lip {x₁ x₂ y₁ y₂ x y s s' τ : ℝ}
    (hx₁0 : 0 ≤ x₁) (hx₁1 : x₁ ≤ 1) (hx₂0 : 0 ≤ x₂) (hx₂1 : x₂ ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hτ : 0 < τ) (hs : τ ≤ |s|) (hs' : τ ≤ |s'|) (hSame : 0 < s * s') :
    |rectChordLenV x₁ x₂ y₁ y₂ x y s' - rectChordLenV x₁ x₂ y₁ y₂ x y s| ≤
      2 * |s' - s| / τ ^ 2 :=
  rectChordLenH_slope_lip hx₁0 hx₁1 hx₂0 hx₂1 hx0 hx1 hτ hs hs' hSame

/-! ### 2. Exact Integer Interval Rounding & Collinear-Pair Chord Approximation -/

/-- Exact half-open real-interval integer count: `|{t ∈ ℤ : A ≤ t < B}| = max 0 (B - A) ± 1`. -/
lemma card_int_Ico_real_approx {A B : ℝ} {a₀ b₀ : ℤ}
    (ha : (a₀ : ℝ) ≤ A) (hb : B ≤ (b₀ : ℝ)) :
    |(((Finset.Icc a₀ b₀).filter fun t : ℤ => A ≤ (t : ℝ) ∧ (t : ℝ) < B).card : ℝ) - max 0 (B - A)| ≤ 1 := by
  let S := (Finset.Icc a₀ b₀).filter fun t : ℤ => A ≤ (t : ℝ) ∧ (t : ℝ) < B
  by_cases hAB : A ≤ B
  · have hEq : S = Finset.Ico ⌈A⌉ ⌈B⌉ := by
      ext t
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]
      constructor
      · exact fun h => h.2
      · intro ⟨h1, h2⟩
        have hLo : a₀ ≤ t := by exact_mod_cast le_trans ha h1
        have hHi : t ≤ b₀ := by exact_mod_cast le_trans h2.le hb
        exact ⟨⟨hLo, hHi⟩, h1, h2⟩
    have hCeilLe : ⌈A⌉ ≤ ⌈B⌉ := Int.ceil_mono hAB
    have hCard : (S.card : ℝ) = (⌈B⌉ : ℝ) - (⌈A⌉ : ℝ) := by
      rw [hEq, Int.card_Ico]
      have hSub : ((⌈B⌉ - ⌈A⌉).toNat : ℤ) = ⌈B⌉ - ⌈A⌉ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast hSub
    rw [hCard, max_eq_right (sub_nonneg.mpr hAB)]
    have hA1 := Int.le_ceil A; have hA2 := Int.ceil_lt_add_one A
    have hB1 := Int.le_ceil B; have hB2 := Int.ceil_lt_add_one B
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hEmp : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2⟩; linarith
    change |(S.card : ℝ) - max 0 (B - A)| ≤ 1
    rw [hEmp, Finset.card_empty, Nat.cast_zero, max_eq_left (sub_nonpos.mpr (le_of_not_ge hAB)), sub_zero, abs_zero]
    norm_num

/-- Sandwiched real-interval integer count: ANY `S ⊆ Finset.Icc a₀ b₀` with
    `{t : A < t < B} ⊆ S ⊆ {t : A ≤ t ≤ B}` satisfies `|S.card - max 0 (B - A)| ≤ 2`. -/
lemma card_int_sandwich_real_approx {A B : ℝ} {a₀ b₀ : ℤ} {S : Finset ℤ}
    (ha : (a₀ : ℝ) ≤ A - 1) (hb : B + 1 ≤ (b₀ : ℝ))
    (hLo : ∀ t : ℤ, A < (t : ℝ) → (t : ℝ) < B → t ∈ S)
    (hHi : ∀ t ∈ S, A ≤ (t : ℝ) ∧ (t : ℝ) ≤ B) :
    |(S.card : ℝ) - max 0 (B - A)| ≤ 2 := by
  by_cases hAB : A ≤ B
  · have hSubLo : Finset.Ico (⌊A⌋ + 1) ⌈B⌉ ⊆ S := by
      intro t ht
      rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩
      have htA : A < (t : ℝ) := by
        have h1R : (⌊A⌋ : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast h1
        linarith [Int.lt_floor_add_one A]
      have htB : (t : ℝ) < B := Int.lt_ceil.mp h2
      exact hLo t htA htB
    have hSubHi : S ⊆ Finset.Ico ⌈A⌉ (⌊B⌋ + 1) := by
      intro t ht
      rcases hHi t ht with ⟨h1, h2⟩
      exact Finset.mem_Ico.mpr ⟨Int.ceil_le.mpr h1, by
        have hFl : t ≤ ⌊B⌋ := Int.le_floor.mpr h2; omega⟩
    have hCardHi : (S.card : ℝ) ≤ (⌊B⌋ : ℝ) + 1 - (⌈A⌉ : ℝ) := by
      have h1 := Finset.card_le_card hSubHi
      rw [Int.card_Ico] at h1
      have h1R : (S.card : ℝ) ≤ ((⌊B⌋ + 1 - ⌈A⌉).toNat : ℝ) := by exact_mod_cast h1
      have hCeilLeFl : ⌈A⌉ ≤ ⌊B⌋ + 1 := Int.ceil_le.mpr (by push_cast; linarith [Int.lt_floor_add_one B])
      have hEq : ((⌊B⌋ + 1 - ⌈A⌉).toNat : ℤ) = ⌊B⌋ + 1 - ⌈A⌉ := Int.toNat_of_nonneg (by omega)
      have hEqR : ((⌊B⌋ + 1 - ⌈A⌉).toNat : ℝ) = (⌊B⌋ : ℝ) + 1 - (⌈A⌉ : ℝ) := by exact_mod_cast hEq
      linarith
    have hCardLo : (⌈B⌉ : ℝ) - ((⌊A⌋ : ℝ) + 1) ≤ (S.card : ℝ) := by
      have h1 := Finset.card_le_card hSubLo
      rw [Int.card_Ico] at h1
      have h1R : ((⌈B⌉ - (⌊A⌋ + 1)).toNat : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h1
      by_cases hPos : 0 ≤ ⌈B⌉ - (⌊A⌋ + 1)
      · have hEq : ((⌈B⌉ - (⌊A⌋ + 1)).toNat : ℤ) = ⌈B⌉ - (⌊A⌋ + 1) := Int.toNat_of_nonneg hPos
        have hEqR : ((⌈B⌉ - (⌊A⌋ + 1)).toNat : ℝ) = (⌈B⌉ : ℝ) - ((⌊A⌋ : ℝ) + 1) := by exact_mod_cast hEq
        linarith
      · have hNegR : (⌈B⌉ : ℝ) - ((⌊A⌋ : ℝ) + 1) ≤ 0 := by
          have : ⌈B⌉ - (⌊A⌋ + 1) ≤ 0 := by omega
          exact_mod_cast this
        linarith [Nat.cast_nonneg (α := ℝ) S.card]
    rw [max_eq_right (sub_nonneg.mpr hAB)]
    have hA1 := Int.le_ceil A; have hA2 := Int.floor_le A
    have hB1 := Int.le_ceil B; have hB2 := Int.floor_le B
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hEmp : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
      rcases hHi t ht with ⟨h1, h2⟩; linarith
    rw [hEmp, Finset.card_empty, Nat.cast_zero, max_eq_left (by linarith), sub_zero, abs_zero]
    norm_num

private lemma exists_int_param_det2 {e p : ℤ × ℤ} (he : IsPrimitiveVec e)
    (hp : det2 e p = 0) : ∃ t : ℤ, p = (t * e.1, t * e.2) := by
  refine ⟨Int.gcdA e.1 e.2 * p.1 + Int.gcdB e.1 e.2 * p.2, ?_⟩
  have hb := Int.gcd_eq_gcd_ab e.1 e.2
  change Int.gcd e.1 e.2 = 1 at he
  rw [he] at hb; norm_num at hb
  unfold det2 at hp
  refine Prod.ext ?_ ?_
  · linear_combination p.1 * hb - Int.gcdB e.1 e.2 * hp
  · linear_combination p.2 * hb + Int.gcdA e.1 e.2 * hp

/-- **EXACT COLLINEAR-PAIR CHORD APPROXIMATION (HORIZONTAL SECTOR)**:
    For any `w ≠ v` with `|(w.2 - v.2)| ≤ |(w.1 - v.1)|`, `w.2 ≠ v.2`, `RB2 < rInfVec (primVec (w - v))`,
    and axis-aligned rectangle `R = [x₁, x₂) × [y₁, y₂) ⊆ [0, 1)²`:
    ```
      |band3CollinearPairs RB2 v (latticeCellPts n R) {w}
        - gcdVec(w - v) * (n / rInfVec(w - v)) * rectChordLenH(x₁, x₂, y₁, y₂, v/n, s_w)| ≤ 5
    ```
    ZERO Lebesgue integration! -/
theorem card_collinear_rect_approx_chord_H {n RB2 : ℕ} (hn : 0 < n)
    {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : x₂ ≤ 1) (hy₁ : 0 ≤ y₁) (hy₂ : y₂ ≤ 1)
    (v w : Fin n × Fin n)
    (hd1 : (w.1.1 : ℤ) ≠ (v.1.1 : ℤ)) (hd2 : (w.2.1 : ℤ) ≠ (v.2.1 : ℤ))
    (hHoriz : ((w.2.1 : ℤ) - (v.2.1 : ℤ)).natAbs ≤ ((w.1.1 : ℤ) - (v.1.1 : ℤ)).natAbs)
    (hR : RB2 < rInfVec (primVec ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)))) :
    let d : ℤ × ℤ := ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ))
    let s_w : ℝ := (d.2 : ℝ) / (d.1 : ℝ)
    let R_lat := latticeCellPts n (Set.Ico x₁ x₂ ×ˢ Set.Ico y₁ y₂)
    |(band3CollinearPairs RB2 v R_lat {w} : ℝ) -
      (gcdVec d : ℝ) * ((n : ℝ) / (rInfVec d : ℝ)) *
        rectChordLenH x₁ x₂ y₁ y₂ ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) s_w| ≤ 5 := by
  intro d s_w R_lat
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd1Ne : d.1 ≠ 0 := by dsimp only [d]; omega
  have hd2Ne : d.2 ≠ 0 := by dsimp only [d]; omega
  have hdNe : d ≠ (0, 0) := fun h0 => hd1Ne (congrArg Prod.fst h0)
  have hvw : v ≠ w := fun h => hd1Ne (by dsimp only [d]; rw [h]; simp)
  let e : ℤ × ℤ := primVec d
  let g : ℕ := gcdVec d
  have hgPos : 0 < g := gcdVec_pos_of_ne_zero hdNe
  have hPrim : IsPrimitiveVec e := isPrimitiveVec_primVec hdNe
  have hMul : ((g : ℤ) * e.1, (g : ℤ) * e.2) = d := mul_primVec_eq d
  have hMul1 : (g : ℤ) * e.1 = d.1 := congrArg Prod.fst hMul
  have hMul2 : (g : ℤ) * e.2 = d.2 := congrArg Prod.snd hMul
  have he1Ne : e.1 ≠ 0 := fun h0 => hd1Ne (by rw [← hMul1, h0, mul_zero])
  have he2Ne : e.2 ≠ 0 := fun h0 => hd2Ne (by rw [← hMul2, h0, mul_zero])
  have hRinfD : rInfVec d = d.1.natAbs := max_eq_left hHoriz
  have hRinfE : rInfVec e = e.1.natAbs := by
    unfold rInfVec
    have hCmpE : e.2.natAbs ≤ e.1.natAbs := by
      have h1 : g * e.1.natAbs = d.1.natAbs := by rw [← hMul1, Int.natAbs_mul, Int.natAbs_natCast]
      have h2 : g * e.2.natAbs = d.2.natAbs := by rw [← hMul2, Int.natAbs_mul, Int.natAbs_natCast]
      nlinarith
    exact max_eq_left hCmpE
  have hMulAbs : (g : ℝ) * |(e.1 : ℝ)| = (rInfVec d : ℝ) := by
    have hNat : g * e.1.natAbs = rInfVec d := by
      rw [hRinfD, ← hMul1, Int.natAbs_mul, Int.natAbs_natCast]
    have hCast : (g : ℝ) * (e.1.natAbs : ℝ) = (rInfVec d : ℝ) := by exact_mod_cast hNat
    have hAbsE : (e.1.natAbs : ℝ) = |(e.1 : ℝ)| := by
      rcases le_total (0 : ℤ) e.1 with h | h
      · rw [abs_of_nonneg (by exact_mod_cast h : (0 : ℝ) ≤ (e.1 : ℝ))]
        have hPos : ((e.1.natAbs : ℤ) : ℝ) = (e.1 : ℝ) := by exact_mod_cast Int.natAbs_of_nonneg h
        simpa using hPos
      · rw [abs_of_nonpos (by exact_mod_cast h : (e.1 : ℝ) ≤ 0)]
        have hNeg : ((e.1.natAbs : ℤ) : ℝ) = - (e.1 : ℝ) := by
          exact_mod_cast Int.ofNat_natAbs_of_nonpos h
        simpa using hNeg
    rwa [hAbsE] at hCast
  have hsEq : s_w = (e.2 : ℝ) / (e.1 : ℝ) := by
    dsimp only [s_w]
    have h1 : (d.1 : ℝ) = (g : ℝ) * (e.1 : ℝ) := by exact_mod_cast hMul1.symm
    have h2 : (d.2 : ℝ) = (g : ℝ) * (e.2 : ℝ) := by exact_mod_cast hMul2.symm
    have hgNeR : (g : ℝ) ≠ 0 := (Nat.cast_pos.mpr hgPos).ne'
    have he1NeR : (e.1 : ℝ) ≠ 0 := by exact_mod_cast he1Ne
    rw [h1, h2]; field_simp [hgNeR, he1NeR]
  have hsNe : s_w ≠ 0 := by
    dsimp only [s_w]; exact div_ne_zero (by exact_mod_cast hd2Ne) (by exact_mod_cast hd1Ne)
  -- Biject `band3CollinearPairs RB2 v R_lat {w}` onto `S_t \ {0, g}`!
  let S_all : Finset ℤ := (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun t =>
    let rx : ℝ := ((v.1.1 : ℤ) + t * e.1 : ℤ) / (n : ℝ)
    let ry : ℝ := ((v.2.1 : ℤ) + t * e.2 : ℤ) / (n : ℝ)
    x₁ ≤ rx ∧ rx < x₂ ∧ y₁ ≤ ry ∧ ry < y₂
  have hBij : band3CollinearPairs RB2 v R_lat {w} = ((S_all.erase 0).erase (g : ℤ)).card := by
    unfold band3CollinearPairs
    refine Finset.card_bij (fun zw _ => ((zw.1.1.1 : ℤ) - (v.1.1 : ℤ)) / e.1) ?_ ?_ ?_
    · intro zw hzw
      rcases Finset.mem_filter.mp hzw with ⟨hProd, hvz, _, hzwNe, hCol, _⟩
      rcases Finset.mem_product.mp hProd with ⟨hzR, hwS⟩
      rw [Finset.mem_singleton] at hwS; subst hwS
      have hDet : det2 e ((zw.1.1.1 : ℤ) - (v.1.1 : ℤ), (zw.1.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 := by
        have hC := (collinear_iff_det2_eq_zero _ _ _).mp ((collinear_symm_23 _ _ _).mp hCol)
        change det2 d ((zw.1.1.1 : ℤ) - (v.1.1 : ℤ), (zw.1.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 at hC
        rw [← hMul, det2_smul_left] at hC
        exact (mul_eq_zero.mp hC).resolve_left (by exact_mod_cast hgPos.ne')
      obtain ⟨t, ht⟩ := exists_int_param_det2 hPrim hDet
      have ht1 : (zw.1.1.1 : ℤ) - (v.1.1 : ℤ) = t * e.1 := congrArg Prod.fst ht
      have ht2 : (zw.1.2.1 : ℤ) - (v.2.1 : ℤ) = t * e.2 := congrArg Prod.snd ht
      have hDiv : ((zw.1.1.1 : ℤ) - (v.1.1 : ℤ)) / e.1 = t := by rw [ht1, Int.mul_ediv_cancel _ he1Ne]
      have htNe0 : t ≠ 0 := fun h0 => hvz (Prod.ext (Fin.ext (by rw [h0, zero_mul] at ht1; omega))
        (Fin.ext (by rw [h0, zero_mul] at ht2; omega)))
      have htNeG : t ≠ (g : ℤ) := fun hG => hzwNe (Prod.ext
        (Fin.ext (by rw [hG] at ht1; dsimp only [d] at hMul1; omega))
        (Fin.ext (by rw [hG] at ht2; dsimp only [d] at hMul2; omega)))
      have htAbs : t.natAbs ≤ n := by
        have h1 : t.natAbs * e.1.natAbs = ((zw.1.1.1 : ℤ) - (v.1.1 : ℤ)).natAbs := by
          rw [← Int.natAbs_mul, ← ht1]
        have h2 : ((zw.1.1.1 : ℤ) - (v.1.1 : ℤ)).natAbs < n := by have := zw.1.1.2; have := v.1.2; omega
        have h3 : 1 ≤ e.1.natAbs := Int.natAbs_pos.mpr he1Ne
        nlinarith
      rw [hDiv]
      refine Finset.mem_erase.mpr ⟨htNeG, Finset.mem_erase.mpr ⟨htNe0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩⟩
      simp only [R_lat, latticeCellPts, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_prod, Set.mem_Ico] at hzR
      have hxEq : ((v.1.1 : ℤ) + t * e.1 : ℤ) = (zw.1.1.1 : ℤ) := by omega
      have hyEq : ((v.2.1 : ℤ) + t * e.2 : ℤ) = (zw.1.2.1 : ℤ) := by omega
      have hxR : (((v.1.1 : ℤ) + t * e.1 : ℤ) : ℝ) = (zw.1.1.1 : ℝ) := by exact_mod_cast hxEq
      have hyR : (((v.2.1 : ℤ) + t * e.2 : ℤ) : ℝ) = (zw.1.2.1 : ℝ) := by exact_mod_cast hyEq
      dsimp only; rw [hxR, hyR]
      exact ⟨hzR.1.1, hzR.1.2, hzR.2.1, hzR.2.2⟩
    · intro zw₁ hzw₁ zw₂ hzw₂ hEq
      have hw1 : zw₁.2 = w := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hzw₁).1).2
      have hw2 : zw₂.2 = w := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hzw₂).1).2
      have hDet1 : det2 e ((zw₁.1.1.1 : ℤ) - (v.1.1 : ℤ), (zw₁.1.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 := by
        have hCol := (Finset.mem_filter.mp hzw₁).2.2.2.2.1; rw [hw1] at hCol
        have hC := (collinear_iff_det2_eq_zero _ _ _).mp ((collinear_symm_23 _ _ _).mp hCol)
        change det2 d _ = 0 at hC; rw [← hMul, det2_smul_left] at hC
        exact (mul_eq_zero.mp hC).resolve_left (by exact_mod_cast hgPos.ne')
      have hDet2 : det2 e ((zw₂.1.1.1 : ℤ) - (v.1.1 : ℤ), (zw₂.1.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 := by
        have hCol := (Finset.mem_filter.mp hzw₂).2.2.2.2.1; rw [hw2] at hCol
        have hC := (collinear_iff_det2_eq_zero _ _ _).mp ((collinear_symm_23 _ _ _).mp hCol)
        change det2 d _ = 0 at hC; rw [← hMul, det2_smul_left] at hC
        exact (mul_eq_zero.mp hC).resolve_left (by exact_mod_cast hgPos.ne')
      obtain ⟨t₁, ht1⟩ := exists_int_param_det2 hPrim hDet1
      obtain ⟨t₂, ht2⟩ := exists_int_param_det2 hPrim hDet2
      have hx1 : (zw₁.1.1.1 : ℤ) - (v.1.1 : ℤ) = t₁ * e.1 := congrArg Prod.fst ht1
      have hy1 : (zw₁.1.2.1 : ℤ) - (v.2.1 : ℤ) = t₁ * e.2 := congrArg Prod.snd ht1
      have hx2 : (zw₂.1.1.1 : ℤ) - (v.1.1 : ℤ) = t₂ * e.1 := congrArg Prod.fst ht2
      have hy2 : (zw₂.1.2.1 : ℤ) - (v.2.1 : ℤ) = t₂ * e.2 := congrArg Prod.snd ht2
      have h1 : ((zw₁.1.1.1 : ℤ) - (v.1.1 : ℤ)) / e.1 = t₁ := by rw [hx1, Int.mul_ediv_cancel _ he1Ne]
      have h2 : ((zw₂.1.1.1 : ℤ) - (v.1.1 : ℤ)) / e.1 = t₂ := by rw [hx2, Int.mul_ediv_cancel _ he1Ne]
      have htEq : t₁ = t₂ := by linarith
      rw [htEq] at hx1 hy1
      exact Prod.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) (hw1.trans hw2.symm)
    · intro t ht
      rcases Finset.mem_erase.mp ht with ⟨htNeG, ht'⟩
      rcases Finset.mem_erase.mp ht' with ⟨htNe0, htAll⟩
      rcases Finset.mem_filter.mp htAll with ⟨_, hx1t, hx2t, hy1t, hy2t⟩
      have hzx0 : 0 ≤ (v.1.1 : ℤ) + t * e.1 := by
        have hR0 : (0 : ℝ) ≤ (((v.1.1 : ℤ) + t * e.1 : ℤ) : ℝ) / (n : ℝ) := le_trans hx₁ hx1t
        have hR1 : (0 : ℝ) ≤ (((v.1.1 : ℤ) + t * e.1 : ℤ) : ℝ) := by
          rcases div_nonneg_iff.mp hR0 with ⟨h, _⟩ | ⟨_, h⟩
          · exact h
          · linarith
        exact_mod_cast hR1
      have hzxN : (v.1.1 : ℤ) + t * e.1 < (n : ℤ) := by
        have hR0 : (((v.1.1 : ℤ) + t * e.1 : ℤ) : ℝ) / (n : ℝ) < 1 := lt_of_lt_of_le hx2t hx₂
        have hR1 : (((v.1.1 : ℤ) + t * e.1 : ℤ) : ℝ) < (n : ℝ) := by have := (div_lt_one hnPos).mp hR0; linarith
        exact_mod_cast hR1
      have hzy0 : 0 ≤ (v.2.1 : ℤ) + t * e.2 := by
        have hR0 : (0 : ℝ) ≤ (((v.2.1 : ℤ) + t * e.2 : ℤ) : ℝ) / (n : ℝ) := le_trans hy₁ hy1t
        have hR1 : (0 : ℝ) ≤ (((v.2.1 : ℤ) + t * e.2 : ℤ) : ℝ) := by
          rcases div_nonneg_iff.mp hR0 with ⟨h, _⟩ | ⟨_, h⟩
          · exact h
          · linarith
        exact_mod_cast hR1
      have hzyN : (v.2.1 : ℤ) + t * e.2 < (n : ℤ) := by
        have hR0 : (((v.2.1 : ℤ) + t * e.2 : ℤ) : ℝ) / (n : ℝ) < 1 := lt_of_lt_of_le hy2t hy₂
        have hR1 : (((v.2.1 : ℤ) + t * e.2 : ℤ) : ℝ) < (n : ℝ) := by have := (div_lt_one hnPos).mp hR0; linarith
        exact_mod_cast hR1
      let z : Fin n × Fin n :=
        (⟨((v.1.1 : ℤ) + t * e.1).toNat, (Int.toNat_lt hzx0).mpr hzxN⟩,
         ⟨((v.2.1 : ℤ) + t * e.2).toNat, (Int.toNat_lt hzy0).mpr hzyN⟩)
      have hz1 : (z.1.1 : ℤ) = (v.1.1 : ℤ) + t * e.1 := Int.toNat_of_nonneg hzx0
      have hz2 : (z.2.1 : ℤ) = (v.2.1 : ℤ) + t * e.2 := Int.toNat_of_nonneg hzy0
      have hvz : v ≠ z := fun hEq => htNe0 (by
        have h1 : (v.1.1 : ℤ) = (z.1.1 : ℤ) := by rw [hEq]
        exact (mul_eq_zero.mp (by omega : t * e.1 = 0)).resolve_right he1Ne)
      have hzw : z ≠ w := fun hEq => htNeG (by
        have h1 : (z.1.1 : ℤ) = (w.1.1 : ℤ) := by rw [hEq]
        have hSub : (t - (g : ℤ)) * e.1 = 0 := by dsimp only [d] at hMul1; linarith
        have h0 := (mul_eq_zero.mp hSub).resolve_right he1Ne; omega)
      have hCol : Collinear (Process.toZ v) (Process.toZ z) (Process.toZ w) := by
        rw [collinear_iff_det2_eq_zero]; unfold det2 Process.toZ; dsimp only
        rw [hz1, hz2]; dsimp only [d] at hMul1 hMul2; nlinarith
      have hPrimZ : rInfVec (primVec ((z.1.1 : ℤ) - (v.1.1 : ℤ), (z.2.1 : ℤ) - (v.2.1 : ℤ))) = rInfVec e := by
        have hdzNe : ((z.1.1 : ℤ) - (v.1.1 : ℤ), (z.2.1 : ℤ) - (v.2.1 : ℤ)) ≠ (0, 0) := fun h0 => hvz (Prod.ext
          (Fin.ext (by have := congrArg Prod.fst h0; dsimp only at this; omega))
          (Fin.ext (by have := congrArg Prod.snd h0; dsimp only at this; omega)))
        have hDet := (collinear_iff_det2_eq_zero _ _ _).mp hCol
        change det2 ((z.1.1 : ℤ) - (v.1.1 : ℤ), (z.2.1 : ℤ) - (v.2.1 : ℤ)) d = 0 at hDet
        exact primVec_rInf_eq_of_det2_zero hdzNe hdNe hDet
      refine ⟨(z, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_singleton_self w⟩,
        hvz, hvw, hzw, hCol, hPrimZ.symm ▸ hR⟩, ?_⟩
      · simp only [R_lat, latticeCellPts, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_prod, Set.mem_Ico]
        have hxR : (z.1.1 : ℝ) = (((v.1.1 : ℤ) + t * e.1 : ℤ) : ℝ) := by exact_mod_cast hz1
        have hyR : (z.2.1 : ℝ) = (((v.2.1 : ℤ) + t * e.2 : ℤ) : ℝ) := by exact_mod_cast hz2
        rw [hxR, hyR]; exact ⟨⟨hx1t, hx2t⟩, ⟨hy1t, hy2t⟩⟩
      · dsimp only; rw [hz1, add_sub_cancel_left, Int.mul_ediv_cancel _ he1Ne]
  -- Step 2: Compare `S_all.card` against `g * (n / rInf d) * rectChordLenH` via `card_int_sandwich_real_approx`!
  have hEraseDiff : |((band3CollinearPairs RB2 v R_lat {w} : ℝ)) - (S_all.card : ℝ)| ≤ 2 := by
    rw [hBij]
    have hLe : ((S_all.erase 0).erase (g : ℤ)).card ≤ S_all.card :=
      le_trans (Finset.card_erase_le) (Finset.card_erase_le)
    have hGe : S_all.card ≤ ((S_all.erase 0).erase (g : ℤ)).card + 2 := by
      have h1 : (S_all.erase 0).card ≤ ((S_all.erase 0).erase (g : ℤ)).card + 1 := by
        by_cases hgM : (g : ℤ) ∈ S_all.erase 0
        · rw [Finset.card_erase_of_mem hgM]; have := Finset.card_pos.mpr ⟨_, hgM⟩; omega
        · rw [Finset.erase_eq_of_notMem hgM]; omega
      have h2 : S_all.card ≤ (S_all.erase 0).card + 1 := by
        by_cases h0M : (0 : ℤ) ∈ S_all
        · rw [Finset.card_erase_of_mem h0M]; have := Finset.card_pos.mpr ⟨_, h0M⟩; omega
        · rw [Finset.erase_eq_of_notMem h0M]; omega
      omega
    have hLeR : (((S_all.erase 0).erase (g : ℤ)).card : ℝ) ≤ (S_all.card : ℝ) := by exact_mod_cast hLe
    have hGeR : (S_all.card : ℝ) ≤ (((S_all.erase 0).erase (g : ℤ)).card : ℝ) + 2 := by exact_mod_cast hGe
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Let `x_v = v.1 / n`, `y_v = v.2 / n`, and convert `rx ∈ [x₁, x₂) ∧ ry ∈ [y₁, y₂)` into a `t`-interval `[A_t, B_t]`!
  let xv : ℝ := (v.1.1 : ℝ) / (n : ℝ)
  let yv : ℝ := (v.2.1 : ℝ) / (n : ℝ)
  let A_x : ℝ := if 0 < s_w then max x₁ (xv + (y₁ - yv) / s_w) else max x₁ (xv + (y₂ - yv) / s_w)
  let B_x : ℝ := if 0 < s_w then min x₂ (xv + (y₂ - yv) / s_w) else min x₂ (xv + (y₁ - yv) / s_w)
  have hChordEq : rectChordLenH x₁ x₂ y₁ y₂ xv yv s_w = max 0 (B_x - A_x) := by
    unfold rectChordLenH; dsimp only [A_x, B_x]; split_ifs <;> rfl
  let step : ℝ := (e.1 : ℝ) / (n : ℝ)
  have hStepNe : step ≠ 0 := div_ne_zero (by exact_mod_cast he1Ne) hnPos.ne'
  have hScaleLen : (g : ℝ) * ((n : ℝ) / (rInfVec d : ℝ)) * max 0 (B_x - A_x) =
      max 0 ((B_x - A_x) / |step|) := by
    have hAbsStep : |step| = |(e.1 : ℝ)| / (n : ℝ) := by
      dsimp only [step]; rw [abs_div, abs_of_pos hnPos]
    have hInvStep : 1 / |step| = (g : ℝ) * ((n : ℝ) / (rInfVec d : ℝ)) := by
      have hePos : (0 : ℝ) < |(e.1 : ℝ)| := abs_pos.mpr (by exact_mod_cast he1Ne)
      have hrPos : (0 : ℝ) < (rInfVec d : ℝ) := by rw [← hMulAbs]; positivity
      rw [hAbsStep, ← hMulAbs]; field_simp [hnPos.ne', hePos.ne', (Nat.cast_pos.mpr hgPos).ne']
    have hEqDiv : (B_x - A_x) / |step| = (1 / |step|) * (B_x - A_x) := by ring
    rw [hEqDiv, hInvStep]
    rcases le_total 0 (B_x - A_x) with h | h
    · rw [max_eq_right h, max_eq_right (mul_nonneg (by positivity) h)]
    · rw [max_eq_left h, mul_zero, max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)]
  -- Express `S_all` via `t ∈ (A_t, B_t)` / `[A_t, B_t]` depending on sign of `step`!
  let A_t : ℝ := if 0 < step then (A_x - xv) / step else (B_x - xv) / step
  let B_t : ℝ := if 0 < step then (B_x - xv) / step else (A_x - xv) / step
  have hLenT : max 0 (B_t - A_t) = max 0 ((B_x - A_x) / |step|) := by
    dsimp only [A_t, B_t]
    by_cases hp : 0 < step
    · rw [if_pos hp, if_pos hp, abs_of_pos hp]; congr 1; ring
    · have hNeg : step < 0 := lt_of_le_of_ne (not_lt.mp hp) hStepNe
      rw [if_neg hp, if_neg hp, abs_of_neg hNeg]; congr 1; field_simp [hStepNe]; ring
  have hAllBounds : |(S_all.card : ℝ) - max 0 (B_t - A_t)| ≤ 2 := by
    -- Show `A_t < t < B_t → t ∈ S_all` and `t ∈ S_all → A_t ≤ t ≤ B_t`!
    have hRelY : ∀ t : ℤ, (((v.2.1 : ℤ) + t * e.2 : ℤ) : ℝ) / (n : ℝ) =
        yv + s_w * ((((v.1.1 : ℤ) + t * e.1 : ℤ) : ℝ) / (n : ℝ) - xv) := fun t => by
      dsimp only [xv, yv]; rw [hsEq]
      have he1R : (e.1 : ℝ) ≠ 0 := by exact_mod_cast he1Ne
      push_cast; field_simp [hnPos.ne', he1R]; ring
    have hRelX : ∀ t : ℤ, (((v.1.1 : ℤ) + t * e.1 : ℤ) : ℝ) / (n : ℝ) = xv + (t : ℝ) * step := fun t => by
      dsimp only [xv, step]; push_cast; field_simp [hnPos.ne']
    have hLoT : ∀ t : ℤ, A_t < (t : ℝ) → (t : ℝ) < B_t → t ∈ S_all := by
      intro t hA hB
      have hxIn : A_x < xv + (t : ℝ) * step ∧ xv + (t : ℝ) * step < B_x := by
        dsimp only [A_t, B_t] at hA hB
        by_cases hp : 0 < step
        · rw [if_pos hp] at hA hB
          have h1 := (div_lt_iff₀ hp).mp hA; have h2 := (lt_div_iff₀ hp).mp hB
          exact ⟨by linarith, by linarith⟩
        · have hNeg : step < 0 := lt_of_le_of_ne (not_lt.mp hp) hStepNe
          rw [if_neg hp] at hA hB
          have h1 := (div_lt_iff_of_neg hNeg).mp hA; have h2 := (lt_div_iff_of_neg hNeg).mp hB
          exact ⟨by linarith, by linarith⟩
      have hx12 : x₁ < xv + (t : ℝ) * step ∧ xv + (t : ℝ) * step < x₂ := by
        dsimp only [A_x, B_x] at hxIn
        split_ifs at hxIn
        · exact ⟨lt_of_le_of_lt (le_max_left _ _) hxIn.1, lt_of_lt_of_le hxIn.2 (min_le_left _ _)⟩
        · exact ⟨lt_of_le_of_lt (le_max_left _ _) hxIn.1, lt_of_lt_of_le hxIn.2 (min_le_left _ _)⟩
      have hy12 : y₁ < yv + s_w * (xv + (t : ℝ) * step - xv) ∧ yv + s_w * (xv + (t : ℝ) * step - xv) < y₂ := by
        dsimp only [A_x, B_x] at hxIn
        by_cases hsp : 0 < s_w
        · rw [if_pos hsp, if_pos hsp] at hxIn
          have h1 : xv + (y₁ - yv) / s_w < xv + (t : ℝ) * step := lt_of_le_of_lt (le_max_right _ _) hxIn.1
          have h2 : xv + (t : ℝ) * step < xv + (y₂ - yv) / s_w := lt_of_lt_of_le hxIn.2 (min_le_right _ _)
          have h1' := (div_lt_iff₀ hsp).mp (by linarith : (y₁ - yv) / s_w < (t : ℝ) * step)
          have h2' := (lt_div_iff₀ hsp).mp (by linarith : (t : ℝ) * step < (y₂ - yv) / s_w)
          exact ⟨by linarith, by linarith⟩
        · have hsn : s_w < 0 := lt_of_le_of_ne (not_lt.mp hsp) hsNe
          rw [if_neg hsp, if_neg hsp] at hxIn
          have h1 : xv + (y₂ - yv) / s_w < xv + (t : ℝ) * step := lt_of_le_of_lt (le_max_right _ _) hxIn.1
          have h2 : xv + (t : ℝ) * step < xv + (y₁ - yv) / s_w := lt_of_lt_of_le hxIn.2 (min_le_right _ _)
          have h1' := (div_lt_iff_of_neg hsn).mp (by linarith : (y₂ - yv) / s_w < (t : ℝ) * step)
          have h2' := (lt_div_iff_of_neg hsn).mp (by linarith : (t : ℝ) * step < (y₁ - yv) / s_w)
          exact ⟨by linarith, by linarith⟩
      have htIcc : t ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
        have h0x : 0 ≤ (v.1.1 : ℤ) + t * e.1 := by
          have : (0 : ℝ) ≤ (((v.1.1 : ℤ) + t * e.1 : ℤ) : ℝ) / (n : ℝ) := by rw [hRelX]; linarith
          have h1 : (0 : ℝ) ≤ (((v.1.1 : ℤ) + t * e.1 : ℤ) : ℝ) := by
            rcases div_nonneg_iff.mp this with ⟨h, _⟩ | ⟨_, h⟩
            · exact h
            · linarith
          exact_mod_cast h1
        have hNx : (v.1.1 : ℤ) + t * e.1 < (n : ℤ) := by
          have : (((v.1.1 : ℤ) + t * e.1 : ℤ) : ℝ) / (n : ℝ) < 1 := by rw [hRelX]; linarith
          have h1 : (((v.1.1 : ℤ) + t * e.1 : ℤ) : ℝ) < (n : ℝ) := by have := (div_lt_one hnPos).mp this; linarith
          exact_mod_cast h1
        have htAbs : t.natAbs ≤ n := by
          have h1 : t.natAbs * e.1.natAbs = (t * e.1).natAbs := (Int.natAbs_mul t e.1).symm
          have h2 : (t * e.1).natAbs < n := by have := v.1.2; omega
          have h3 : 1 ≤ e.1.natAbs := Int.natAbs_pos.mpr he1Ne
          nlinarith
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine Finset.mem_filter.mpr ⟨htIcc, ?_⟩
      dsimp only; rw [hRelY, hRelX]
      exact ⟨hx12.1.le, hx12.2, hy12.1.le, hy12.2⟩
    have hHiT : ∀ t ∈ S_all, A_t ≤ (t : ℝ) ∧ (t : ℝ) ≤ B_t := by
      intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨hx1t, hx2t, hy1t, hy2t⟩
      rw [hRelX] at hx1t hx2t; rw [hRelY, hRelX] at hy1t hy2t
      have hxIn : A_x ≤ xv + (t : ℝ) * step ∧ xv + (t : ℝ) * step ≤ B_x := by
        dsimp only [A_x, B_x]
        by_cases hsp : 0 < s_w
        · rw [if_pos hsp, if_pos hsp]
          refine ⟨max_le hx1t ?_, le_min hx2t.le ?_⟩
          · have := (div_le_iff₀ hsp).mpr (by linarith : y₁ - yv ≤ (t : ℝ) * step * s_w); linarith
          · have := (le_div_iff₀ hsp).mpr (by linarith : (t : ℝ) * step * s_w ≤ y₂ - yv); linarith
        · have hsn : s_w < 0 := lt_of_le_of_ne (not_lt.mp hsp) hsNe
          rw [if_neg hsp, if_neg hsp]
          refine ⟨max_le hx1t ?_, le_min hx2t.le ?_⟩
          · have := (div_le_iff_of_neg hsn).mpr (by linarith : (t : ℝ) * step * s_w ≤ y₂ - yv); linarith
          · have := (le_div_iff_of_neg hsn).mpr (by linarith : y₁ - yv ≤ (t : ℝ) * step * s_w); linarith
      dsimp only [A_t, B_t]
      by_cases hp : 0 < step
      · rw [if_pos hp, if_pos hp]
        exact ⟨(div_le_iff₀ hp).mpr (by linarith), (le_div_iff₀ hp).mpr (by linarith)⟩
      · have hNeg : step < 0 := lt_of_le_of_ne (not_lt.mp hp) hStepNe
        rw [if_neg hp, if_neg hp]
        exact ⟨(div_le_iff_of_neg hNeg).mpr (by linarith), (le_div_iff_of_neg hNeg).mpr (by linarith)⟩
    -- Choose sufficiently wide integer bounds `a₀, b₀` for `card_int_sandwich_real_approx`!
    exact card_int_sandwich_real_approx (a₀ := ⌊A_t - 1⌋) (b₀ := ⌈B_t + 1⌉)
      (Int.floor_le _) (Int.le_ceil _) hLoT hHiT
  rw [hChordEq, hScaleLen, ← hLenT]
  have hTri := abs_sub_le (band3CollinearPairs RB2 v R_lat {w} : ℝ) (S_all.card : ℝ) (max 0 (B_t - A_t))
  linarith

/-- Exact vertical counterpart via coordinate transposition `(p.1, p.2) ↦ (p.2, p.1)`. -/
theorem card_collinear_rect_approx_chord_V {n RB2 : ℕ} (hn : 0 < n)
    {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : x₂ ≤ 1) (hy₁ : 0 ≤ y₁) (hy₂ : y₂ ≤ 1)
    (v w : Fin n × Fin n)
    (hd1 : (w.1.1 : ℤ) ≠ (v.1.1 : ℤ)) (hd2 : (w.2.1 : ℤ) ≠ (v.2.1 : ℤ))
    (hVert : ((w.1.1 : ℤ) - (v.1.1 : ℤ)).natAbs ≤ ((w.2.1 : ℤ) - (v.2.1 : ℤ)).natAbs)
    (hR : RB2 < rInfVec (primVec ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)))) :
    let d : ℤ × ℤ := ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ))
    let s_w : ℝ := (d.1 : ℝ) / (d.2 : ℝ)
    let R_lat := latticeCellPts n (Set.Ico x₁ x₂ ×ˢ Set.Ico y₁ y₂)
    |(band3CollinearPairs RB2 v R_lat {w} : ℝ) -
      (gcdVec d : ℝ) * ((n : ℝ) / (rInfVec d : ℝ)) *
        rectChordLenV x₁ x₂ y₁ y₂ ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) s_w| ≤ 5 := by
  intro d s_w R_lat
  let sw : Fin n × Fin n → Fin n × Fin n := fun p => (p.2, p.1)
  have hRsw : RB2 < rInfVec (primVec (((sw w).1.1 : ℤ) - ((sw v).1.1 : ℤ), ((sw w).2.1 : ℤ) - ((sw v).2.1 : ℤ))) := by
    have hEq : rInfVec (primVec (((sw w).1.1 : ℤ) - ((sw v).1.1 : ℤ), ((sw w).2.1 : ℤ) - ((sw v).2.1 : ℤ))) =
        rInfVec (primVec d) := by
      unfold primVec gcdVec rInfVec sw; dsimp only [d]; rw [Nat.gcd_comm, max_comm]
    rwa [hEq]
  have hBase := card_collinear_rect_approx_chord_H hn hy₁ hy₂ hx₁ hx₂ (sw v) (sw w) hd2 hd1 hVert hRsw
  have hCountEq : band3CollinearPairs RB2 v R_lat {w} =
      band3CollinearPairs RB2 (sw v) (latticeCellPts n (Set.Ico y₁ y₂ ×ˢ Set.Ico x₁ x₂)) {sw w} := by
    unfold band3CollinearPairs
    refine Finset.card_bij (fun zw _ => (sw zw.1, sw zw.2)) ?_ ?_ ?_
    · intro zw hzw
      rcases Finset.mem_filter.mp hzw with ⟨hProd, h1, h2, h3, hCol, hRz⟩
      rcases Finset.mem_product.mp hProd with ⟨hzR, hwS⟩
      rw [Finset.mem_singleton] at hwS
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, by rw [hwS]; exact Finset.mem_singleton_self (sw w)⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [R_lat, latticeCellPts, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_prod, Set.mem_Ico] at hzR ⊢
        exact ⟨hzR.2, hzR.1⟩
      · intro h; apply h1; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro h; apply h2; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro h; apply h3; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · rw [collinear_iff_det2_eq_zero] at hCol ⊢; unfold det2 Process.toZ at hCol ⊢; dsimp only [sw] at hCol ⊢; linarith
      · have hEqR : rInfVec (primVec (((sw zw.1).1.1 : ℤ) - ((sw v).1.1 : ℤ), ((sw zw.1).2.1 : ℤ) - ((sw v).2.1 : ℤ))) =
            rInfVec (primVec ((zw.1.1.1 : ℤ) - (v.1.1 : ℤ), (zw.1.2.1 : ℤ) - (v.2.1 : ℤ))) := by
          unfold primVec gcdVec rInfVec sw; dsimp only; rw [Nat.gcd_comm, max_comm]
        rwa [hEqR]
    · intro a _ b _ hEq
      exact Prod.ext (Prod.ext (congrArg (fun x => x.1.2) hEq) (congrArg (fun x => x.1.1) hEq))
        (Prod.ext (congrArg (fun x => x.2.2) hEq) (congrArg (fun x => x.2.1) hEq))
    · intro zw hzw
      rcases Finset.mem_filter.mp hzw with ⟨hProd, h1, h2, h3, hCol, hRz⟩
      rcases Finset.mem_product.mp hProd with ⟨hzR, hwS⟩
      rw [Finset.mem_singleton] at hwS
      refine ⟨(sw zw.1, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_singleton_self w⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [R_lat, latticeCellPts, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_prod, Set.mem_Ico] at hzR ⊢
        exact ⟨hzR.2, hzR.1⟩
      · intro h; apply h1; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro h; apply h2; rw [hwS]; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro h; apply h3; rw [hwS]; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · rw [collinear_iff_det2_eq_zero] at hCol ⊢; rw [hwS] at hCol; unfold det2 Process.toZ at hCol ⊢; dsimp only [sw] at hCol ⊢; linarith
      · have hEqR : rInfVec (primVec (((sw zw.1).1.1 : ℤ) - (v.1.1 : ℤ), ((sw zw.1).2.1 : ℤ) - (v.2.1 : ℤ))) =
            rInfVec (primVec ((zw.1.1.1 : ℤ) - ((sw v).1.1 : ℤ), (zw.1.2.1 : ℤ) - ((sw v).2.1 : ℤ))) := by
          unfold primVec gcdVec rInfVec sw; dsimp only; rw [Nat.gcd_comm, max_comm]
        rwa [hEqR]
      · exact Prod.ext (Prod.ext rfl rfl) hwS.symm
  have hGcdEq : gcdVec (((sw w).1.1 : ℤ) - ((sw v).1.1 : ℤ), ((sw w).2.1 : ℤ) - ((sw v).2.1 : ℤ)) = gcdVec d := by
    unfold gcdVec sw; dsimp only [d]; exact Nat.gcd_comm _ _
  have hRinfEq : rInfVec (((sw w).1.1 : ℤ) - ((sw v).1.1 : ℤ), ((sw w).2.1 : ℤ) - ((sw v).2.1 : ℤ)) = rInfVec d := by
    unfold rInfVec sw; dsimp only [d]; exact max_comm _ _
  rw [hCountEq]; dsimp only [rectChordLenV, s_w]
  simpa only [hGcdEq, hRinfEq, sw] using hBase

/-! ### 3. Elementary `G ≪ L` Truncated Möbius Average on Lattice Rectangles -/

/-- Exact 1D congruence count in `[u₀, u₀ + L)`: `|#{x ∈ [u₀, u₀ + L) : d ∣ (x - v₀)} - L / d| ≤ 1`. -/
lemma card_div_in_Ico_approx {d : ℕ} (hd : 1 ≤ d) (u₀ L v₀ : ℕ) :
    |(((Finset.Ico u₀ (u₀ + L)).filter fun x : ℕ => (d : ℤ) ∣ ((x : ℤ) - (v₀ : ℤ))).card : ℝ) -
      (L : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdPos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let A : ℝ := ((u₀ : ℝ) - (v₀ : ℝ)) / (d : ℝ)
  let B : ℝ := ((u₀ : ℝ) + (L : ℝ) - (v₀ : ℝ)) / (d : ℝ)
  have hLen : max 0 (B - A) = (L : ℝ) / (d : ℝ) := by
    have hDiff : B - A = (L : ℝ) / (d : ℝ) := by dsimp only [A, B]; ring
    rw [hDiff, max_eq_right (by positivity)]
  let a₀ : ℤ := -((v₀ + u₀ + L + 2 : ℕ) : ℤ)
  let b₀ : ℤ := ((v₀ + u₀ + L + 2 : ℕ) : ℤ)
  have hBij : ((Finset.Ico u₀ (u₀ + L)).filter fun x : ℕ => (d : ℤ) ∣ ((x : ℤ) - (v₀ : ℤ))).card =
      ((Finset.Icc a₀ b₀).filter fun q : ℤ => A ≤ (q : ℝ) ∧ (q : ℝ) < B).card := by
    refine Finset.card_bij (fun x _ => ((x : ℤ) - (v₀ : ℤ)) / (d : ℤ)) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxI, ⟨q, hq⟩⟩
      rcases Finset.mem_Ico.mp hxI with ⟨hxLo, hxHi⟩
      have hDiv : ((x : ℤ) - (v₀ : ℤ)) / (d : ℤ) = q := by rw [hq, Int.mul_ediv_cancel_left _ (by omega)]
      rw [hDiv]
      have hqAbs : q.natAbs ≤ u₀ + L + v₀ := by
        have h1 : d * q.natAbs = ((x : ℤ) - (v₀ : ℤ)).natAbs := by rw [← Int.natAbs_natCast d, ← Int.natAbs_mul, ← hq]
        have h2 : ((x : ℤ) - (v₀ : ℤ)).natAbs ≤ u₀ + L + v₀ := by omega
        nlinarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
      · dsimp only [A]; rw [div_le_iff₀ hdPos]
        have : (u₀ : ℝ) - (v₀ : ℝ) ≤ (q : ℝ) * (d : ℝ) := by
          have h1 : ((u₀ : ℤ) - (v₀ : ℤ) : ℝ) ≤ ((d : ℤ) * q : ℝ) := by exact_mod_cast (by omega : (u₀ : ℤ) - (v₀ : ℤ) ≤ (d : ℤ) * q)
          push_cast at h1; linarith
        linarith
      · dsimp only [B]; rw [lt_div_iff₀ hdPos]
        have : (q : ℝ) * (d : ℝ) < (u₀ : ℝ) + (L : ℝ) - (v₀ : ℝ) := by
          have h1 : ((d : ℤ) * q : ℝ) < ((u₀ : ℤ) + (L : ℤ) - (v₀ : ℤ) : ℝ) := by
            exact_mod_cast (by omega : (d : ℤ) * q < (u₀ : ℤ) + (L : ℤ) - (v₀ : ℤ))
          push_cast at h1; linarith
        linarith
    · intro x₁ hx₁ x₂ hx₂ hEq
      rcases (Finset.mem_filter.mp hx₁).2 with ⟨q₁, hq1⟩
      rcases (Finset.mem_filter.mp hx₂).2 with ⟨q₂, hq2⟩
      have h1 : ((x₁ : ℤ) - (v₀ : ℤ)) / (d : ℤ) = q₁ := by rw [hq1, Int.mul_ediv_cancel_left _ (by omega)]
      have h2 : ((x₂ : ℤ) - (v₀ : ℤ)) / (d : ℤ) = q₂ := by rw [hq2, Int.mul_ediv_cancel_left _ (by omega)]
      have hqEq : q₁ = q₂ := by linarith
      rw [hqEq] at hq1; omega
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨_, hqA, hqB⟩
      have hLoZ : (u₀ : ℤ) ≤ (v₀ : ℤ) + (d : ℤ) * q := by
        dsimp only [A] at hqA; have h1 := (div_le_iff₀ hdPos).mp hqA
        have h2 : ((u₀ : ℤ) : ℝ) ≤ (((v₀ : ℤ) + (d : ℤ) * q : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast h2
      have hHiZ : (v₀ : ℤ) + (d : ℤ) * q < (u₀ : ℤ) + (L : ℤ) := by
        dsimp only [B] at hqB; have h1 := (lt_div_iff₀ hdPos).mp hqB
        have h2 : (((v₀ : ℤ) + (d : ℤ) * q : ℤ) : ℝ) < (((u₀ : ℤ) + (L : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast h2
      let x : ℕ := ((v₀ : ℤ) + (d : ℤ) * q).toNat
      have hxEq : (x : ℤ) = (v₀ : ℤ) + (d : ℤ) * q := Int.toNat_of_nonneg (by omega)
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ⟨q, by omega⟩⟩, ?_⟩
      rw [show (x : ℤ) - (v₀ : ℤ) = (d : ℤ) * q by omega, Int.mul_ediv_cancel_left _ (by omega)]
  rw [hBij, ← hLen]
  have haLe : (a₀ : ℝ) ≤ A := by
    dsimp only [a₀, A]; rw [le_div_iff₀ hdPos]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) v₀, Nat.cast_nonneg (α := ℝ) u₀, Nat.cast_nonneg (α := ℝ) L]
  have hbGe : B ≤ (b₀ : ℝ) := by
    dsimp only [b₀, B]; rw [div_le_iff₀ hdPos]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) v₀, Nat.cast_nonneg (α := ℝ) u₀, Nat.cast_nonneg (α := ℝ) L]
  exact card_int_Ico_real_approx haLe hbGe

/-- **ELEMENTARY `G ≪ L` TRUNCATED MÖBIUS AVERAGE ON ANY LATTICE RECTANGLE (`avg_gcd_cutoff_rect_approx`)**:
    For ANY `2 ≤ n`, `1 ≤ G ≤ n`, `1 ≤ K ≤ n`, ANY lattice rectangle
    `R = [u₀, u₀ + L₁) × [v₀, v₀ + L₂) ⊆ Fin n × Fin n` (`1 ≤ L₁, 1 ≤ L₂`), and ANY `v : Fin n × Fin n`:
    ```
      |(1 / (L₁ * L₂)) * (∑ w ∈ R, if 1 ≤ gcdVec(w - v) ∧ gcdVec(w - v) ≤ G then gcdVec(w - v) else 0)
        - (∑ g=1..G 1/g) * (∑ k=1..K μ(k)/k²)|
        ≤ ((G * (L₁ + L₂)) / (L₁ * L₂)) * (1 + ln K) + (G * K) / (L₁ * L₂)
          + (2 / K) * (1 + ln n) + (2 * G * n) / (L₁ * L₂)
    ```
    Notice the main term `(∑_{g=1}^G 1/g) * (∑_{k=1}^K μ(k)/k²)` is **100% INDEPENDENT OF `R` AND `v`**! -/
theorem avg_gcd_cutoff_rect_approx {n G K u₀ v₀ L₁ L₂ : ℕ}
    (hn2 : 2 ≤ n) (hG1 : 1 ≤ G) (hGn : G ≤ n) (hK1 : 1 ≤ K) (hKn : K ≤ n)
    (hL1 : 1 ≤ L₁) (hL2 : 1 ≤ L₂) (huN : u₀ + L₁ ≤ n) (hvN : v₀ + L₂ ≤ n)
    (v : Fin n × Fin n) :
    let R : Finset (Fin n × Fin n) := Finset.univ.filter fun w =>
      u₀ ≤ w.1.1 ∧ w.1.1 < u₀ + L₁ ∧ v₀ ≤ w.2.1 ∧ w.2.1 < v₀ + L₂
    |(1 / ((L₁ : ℝ) * (L₂ : ℝ))) *
      (∑ w ∈ R, if 1 ≤ gcdVec ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) ∧
                    gcdVec ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) ≤ G
                then (gcdVec ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) : ℝ) else 0) -
     (∑ g ∈ Finset.Icc 1 G, (1 : ℝ) / (g : ℝ)) * (∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) / ((k : ℝ) ^ 2))| ≤
      (((G : ℝ) * ((L₁ : ℝ) + (L₂ : ℝ))) / ((L₁ : ℝ) * (L₂ : ℝ))) * (1 + Real.log (n : ℝ)) +
      (2 * ((G : ℝ) ^ 2) * (K : ℝ)) / ((L₁ : ℝ) * (L₂ : ℝ)) +
      (1 / (K : ℝ)) * (1 + Real.log (n : ℝ)) +
      ((G : ℝ) * (n : ℝ)) / ((L₁ : ℝ) * (L₂ : ℝ)) := by
  intro R
  have hL1Pos : (0 : ℝ) < (L₁ : ℝ) := Nat.cast_pos.mpr hL1
  have hL2Pos : (0 : ℝ) < (L₂ : ℝ) := Nat.cast_pos.mpr hL2
  have hAreaPos : (0 : ℝ) < (L₁ : ℝ) * (L₂ : ℝ) := mul_pos hL1Pos hL2Pos
  have hKPos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  let gOf : Fin n × Fin n → ℕ := fun w => gcdVec ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ))
  -- Helper: count of `w ∈ R` divisible by `d ≥ 1` (`d ∣ (w.1 - v.1) ∧ d ∣ (w.2 - v.2)`), with `w ≠ v`!
  let multCnt : ℕ → ℕ := fun d =>
    (R.filter fun w => (d : ℤ) ∣ ((w.1.1 : ℤ) - (v.1.1 : ℤ)) ∧ (d : ℤ) ∣ ((w.2.1 : ℤ) - (v.2.1 : ℤ))).card
  let multCntNe : ℕ → ℕ := fun d =>
    (R.filter fun w => w ≠ v ∧ (d : ℤ) ∣ ((w.1.1 : ℤ) - (v.1.1 : ℤ)) ∧ (d : ℤ) ∣ ((w.2.1 : ℤ) - (v.2.1 : ℤ))).card
  have hMultProd : ∀ d : ℕ, multCnt d =
      ((Finset.Ico u₀ (u₀ + L₁)).filter fun x : ℕ => (d : ℤ) ∣ ((x : ℤ) - (v.1.1 : ℤ))).card *
      ((Finset.Ico v₀ (v₀ + L₂)).filter fun y : ℕ => (d : ℤ) ∣ ((y : ℤ) - (v.2.1 : ℤ))).card := fun d => by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun w _ => (w.1.1, w.2.1)) ?_ ?_ ?_
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwR, hd1, hd2⟩
      have hB := (Finset.mem_filter.mp hwR).2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hB.1, hB.2.1⟩, hd1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hB.2.2.1, hB.2.2.2⟩, hd2⟩⟩
    · intro w₁ _ w₂ _ hEq
      exact Prod.ext (Fin.ext (congrArg Prod.fst hEq)) (Fin.ext (congrArg Prod.snd hEq))
    · intro xy hxy
      rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
      rcases Finset.mem_filter.mp hx with ⟨hxI, hd1⟩
      rcases Finset.mem_filter.mp hy with ⟨hyI, hd2⟩
      rcases Finset.mem_Ico.mp hxI with ⟨hx1, hx2⟩
      rcases Finset.mem_Ico.mp hyI with ⟨hy1, hy2⟩
      exact ⟨(⟨xy.1, by omega⟩, ⟨xy.2, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hx2, hy1, hy2⟩, hd1, hd2⟩, rfl⟩
  have hMultApprox : ∀ d : ℕ, 1 ≤ d →
      |(multCnt d : ℝ) - ((L₁ : ℝ) * (L₂ : ℝ)) / ((d : ℝ) ^ 2)| ≤
        ((L₁ : ℝ) + (L₂ : ℝ)) / (d : ℝ) + 1 := by
    intro d hd
    rw [hMultProd d]; push_cast
    set cx : ℝ := (((Finset.Ico u₀ (u₀ + L₁)).filter fun x : ℕ => (d : ℤ) ∣ ((x : ℤ) - (v.1.1 : ℤ))).card : ℝ)
    set cy : ℝ := (((Finset.Ico v₀ (v₀ + L₂)).filter fun y : ℕ => (d : ℤ) ∣ ((y : ℤ) - (v.2.1 : ℤ))).card : ℝ)
    have hx := card_div_in_Ico_approx hd u₀ L₁ v.1.1
    have hy := card_div_in_Ico_approx hd v₀ L₂ v.2.1
    set δx : ℝ := cx - (L₁ : ℝ) / (d : ℝ)
    set δy : ℝ := cy - (L₂ : ℝ) / (d : ℝ)
    have hEq : cx * cy - ((L₁ : ℝ) * (L₂ : ℝ)) / ((d : ℝ) ^ 2) =
        ((L₁ : ℝ) / (d : ℝ)) * δy + ((L₂ : ℝ) / (d : ℝ)) * δx + δx * δy := by
      dsimp only [δx, δy]; field_simp [(Nat.cast_pos.mpr hd).ne']; ring
    rw [hEq]
    have h1 := abs_add_le (((L₁ : ℝ) / (d : ℝ)) * δy + ((L₂ : ℝ) / (d : ℝ)) * δx) (δx * δy)
    have h2 := abs_add_le (((L₁ : ℝ) / (d : ℝ)) * δy) (((L₂ : ℝ) / (d : ℝ)) * δx)
    have hT1 : |((L₁ : ℝ) / (d : ℝ)) * δy| ≤ (L₁ : ℝ) / (d : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_right (by positivity) hy
    have hT2 : |((L₂ : ℝ) / (d : ℝ)) * δx| ≤ (L₂ : ℝ) / (d : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_right (by positivity) hx
    have hT3 : |δx * δy| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg δx, abs_nonneg δy]
    have hAdd : ((L₁ : ℝ) + (L₂ : ℝ)) / (d : ℝ) = (L₁ : ℝ) / (d : ℝ) + (L₂ : ℝ) / (d : ℝ) := by ring
    linarith
  -- Step 1: Rewrite the weighted sum over `R` as `∑ g ∈ Icc 1 G, g * #{w ∈ R : gOf w = g}`!
  have hStep1 : (∑ w ∈ R, if 1 ≤ gOf w ∧ gOf w ≤ G then (gOf w : ℝ) else 0) =
      ∑ g ∈ Finset.Icc 1 G, (g : ℝ) * ((R.filter fun w => gOf w = g).card : ℝ) := by
    rw [← Finset.sum_filter]
    have hMaps : ∀ w ∈ R.filter (fun w => 1 ≤ gOf w ∧ gOf w ≤ G), gOf w ∈ Finset.Icc 1 G := fun w hw =>
      Finset.mem_Icc.mpr (Finset.mem_filter.mp hw).2
    rw [← Finset.sum_fiberwise_of_maps_to hMaps (fun w => (gOf w : ℝ))]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hEqF : (R.filter (fun w => 1 ≤ gOf w ∧ gOf w ≤ G)).filter (fun w => gOf w = g) =
        R.filter (fun w => gOf w = g) := by
      ext w; simp only [Finset.mem_filter]; rcases Finset.mem_Icc.mp hg with ⟨h1, h2⟩
      constructor
      · exact fun ⟨⟨hw, _⟩, heq⟩ => ⟨hw, heq⟩
      · exact fun ⟨hw, heq⟩ => ⟨⟨hw, by omega, by omega⟩, heq⟩
    rw [hEqF, Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2],
        Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step 2: For each `g ∈ Icc 1 G`, compare `(R.filter (gOf w = g)).card` against `∑ k ∈ Icc 1 K, μ k * multCntNe (g * k)`!
  have hMobPerG : ∀ g ∈ Finset.Icc 1 G,
      |((R.filter fun w => gOf w = g).card : ℝ) -
        ∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) * (multCntNe (g * k) : ℝ)| ≤
      ∑ k ∈ Finset.Icc (K + 1) (n / g), (multCntNe (g * k) : ℝ) := by
    intro g hg
    have hgPos : 0 < g := by have := (Finset.mem_Icc.mp hg).1; omega
    have hDivIff : ∀ (w : Fin n × Fin n) (d : ℕ),
        d ∣ gOf w ↔ ((d : ℤ) ∣ ((w.1.1 : ℤ) - (v.1.1 : ℤ)) ∧ (d : ℤ) ∣ ((w.2.1 : ℤ) - (v.2.1 : ℤ))) := fun w d => by
      dsimp only [gOf]; unfold gcdVec
      rw [Nat.dvd_gcd_iff, Int.natCast_dvd, Int.natCast_dvd]
    have hEqCard : ((R.filter fun w => gOf w = g).card : ℝ) =
        ∑ w ∈ R.filter (fun w => w ≠ v ∧ g ∣ gOf w), if gOf w / g = 1 then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext w; simp only [Finset.mem_filter]
      constructor
      · intro ⟨hw, hEq⟩
        have hwNe : w ≠ v := fun h0 => by subst h0; dsimp only [gOf] at hEq; unfold gcdVec at hEq; simp at hEq; omega
        exact ⟨⟨hw, hwNe, hEq ▸ dvd_refl g⟩, by rw [hEq, Nat.div_self hgPos]⟩
      · rintro ⟨⟨hw, _, ⟨q, hq⟩⟩, hq1⟩
        have hqEq : q = 1 := by rw [hq, Nat.mul_div_cancel_left _ hgPos] at hq1; exact hq1
        exact ⟨hw, by rw [hq, hqEq, mul_one]⟩
    have hEqSum : ∀ S : Finset ℕ, ∀ f : ℕ → ℝ,
        (∑ k ∈ S, f k * (multCntNe (g * k) : ℝ)) =
        ∑ w ∈ R.filter (fun w => w ≠ v ∧ g ∣ gOf w), ∑ k ∈ S.filter (· ∣ gOf w / g), f k := fun S f => by
      have hEach : ∀ k ∈ S, f k * (multCntNe (g * k) : ℝ) =
          ∑ w ∈ R.filter (fun w => w ≠ v ∧ g ∣ gOf w), if k ∣ gOf w / g then f k else 0 := fun k _ => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        dsimp only [multCntNe]
        congr 1; congr 1; congr 1; ext w
        simp only [Finset.mem_filter, ← hDivIff]
        constructor
        · rintro ⟨hw, hwNe, hgk⟩
          have hgD : g ∣ gOf w := dvd_trans (dvd_mul_right g k) hgk
          exact ⟨⟨hw, hwNe, hgD⟩, (Nat.dvd_div_iff_mul_dvd hgD).mpr hgk⟩
        · rintro ⟨⟨hw, hwNe, hgD⟩, hkD⟩
          exact ⟨hw, hwNe, (Nat.dvd_div_iff_mul_dvd hgD).mp hkD⟩
      rw [Finset.sum_congr rfl hEach, Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => (Finset.sum_filter _ _).symm
    rw [hEqCard, hEqSum (Finset.Icc 1 K) (fun k => (μ k : ℝ)),
        show (∑ k ∈ Finset.Icc (K + 1) (n / g), (multCntNe (g * k) : ℝ)) =
          ∑ k ∈ Finset.Icc (K + 1) (n / g), (1 : ℝ) * (multCntNe (g * k) : ℝ) by simp,
        hEqSum (Finset.Icc (K + 1) (n / g)) (fun _ => (1 : ℝ)), ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun w hw => ?_)
    rcases Finset.mem_filter.mp hw with ⟨_, hwNe, hgD⟩
    set m := gOf w / g
    have hmPos : 0 < m := by
      have hGPos : 0 < gOf w := gcdVec_pos_of_ne_zero (fun h0 => hwNe (Prod.ext
        (Fin.ext (by have := congrArg Prod.fst h0; dsimp only at this; omega))
        (Fin.ext (by have := congrArg Prod.snd h0; dsimp only at this; omega))))
      exact Nat.div_pos (Nat.le_of_dvd hGPos hgD) hgPos
    have hmLe : m ≤ n / g := by
      have hGlt : gOf w < n := by
        have h1 : gOf w ≤ rInfVec ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) := by
          dsimp only [gOf]; unfold gcdVec rInfVec
          have hNon0 : ((w.1.1 : ℤ) - (v.1.1 : ℤ)).natAbs ≠ 0 ∨ ((w.2.1 : ℤ) - (v.2.1 : ℤ)).natAbs ≠ 0 := by
            by_contra h; push Not at h
            exact hwNe (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
          rcases hNon0 with h1 | h2
          · exact le_trans (Nat.gcd_le_left _ (Nat.pos_of_ne_zero h1)) (le_max_left _ _)
          · exact le_trans (Nat.gcd_le_right _ (Nat.pos_of_ne_zero h2)) (le_max_right _ _)
        have h2 : rInfVec ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) < n := by
          unfold rInfVec; have := w.1.2; have := w.2.2; have := v.1.2; have := v.2.2; omega
        omega
      exact Nat.div_le_div_right hGlt.le
    have hMobEq : (if m = 1 then (1 : ℝ) else 0) = ∑ k ∈ m.divisors, (μ k : ℝ) := by
      have h := sum_moebius_divisors_eq m
      have hR : ((if m = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) = ((∑ k ∈ m.divisors, μ k : ℤ) : ℝ) := by exact_mod_cast h.symm
      rw [Int.cast_sum] at hR; convert hR using 1; split_ifs <;> simp
    have hDivSplit : m.divisors = ((Finset.Icc 1 K).filter (· ∣ m)) ∪ ((Finset.Icc (K + 1) (n / g)).filter (· ∣ m)) := by
      ext k; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro ⟨hkD, hm0⟩
        have hkPos : 1 ≤ k := Nat.pos_of_dvd_of_pos hkD hmPos
        have hkLe : k ≤ m := Nat.le_of_dvd hmPos hkD
        by_cases hle : k ≤ K
        · left; exact ⟨⟨hkPos, hle⟩, hkD⟩
        · right; exact ⟨⟨by omega, le_trans hkLe hmLe⟩, hkD⟩
      · rintro (⟨_, hkD⟩ | ⟨_, hkD⟩) <;> exact ⟨hkD, hmPos.ne'⟩
    have hDisj : Disjoint ((Finset.Icc 1 K).filter (· ∣ m)) ((Finset.Icc (K + 1) (n / g)).filter (· ∣ m)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1; omega
    rw [hMobEq, hDivSplit, Finset.sum_union hDisj, add_sub_cancel_left]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => abs_moebius_real_le_one k)
  -- Step 3: Compare `multCntNe (g * k)` to `multCnt (g * k)` (differs by at most `1` since `w = v` is 1 point!) and `L₁ * L₂ / (g * k)²`!
  have hNeDiff : ∀ d : ℕ, |(multCntNe d : ℝ) - (multCnt d : ℝ)| ≤ 1 := fun d => by
    have hLe : multCntNe d ≤ multCnt d := Finset.card_le_card (fun w hw => by
      rcases Finset.mem_filter.mp hw with ⟨hwR, _, hd1, hd2⟩; exact Finset.mem_filter.mpr ⟨hwR, hd1, hd2⟩)
    have hGe : multCnt d ≤ multCntNe d + 1 := by
      have hSub : R.filter (fun w => (d : ℤ) ∣ ((w.1.1 : ℤ) - (v.1.1 : ℤ)) ∧ (d : ℤ) ∣ ((w.2.1 : ℤ) - (v.2.1 : ℤ))) ⊆
          insert v (R.filter fun w => w ≠ v ∧ (d : ℤ) ∣ ((w.1.1 : ℤ) - (v.1.1 : ℤ)) ∧ (d : ℤ) ∣ ((w.2.1 : ℤ) - (v.2.1 : ℤ))) := by
        intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, hd1, hd2⟩
        by_cases hwv : w = v
        · subst hwv; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwR, hwv, hd1, hd2⟩)
      exact le_trans (Finset.card_le_card hSub) (Finset.card_insert_le _ _)
    have hLeR : (multCntNe d : ℝ) ≤ (multCnt d : ℝ) := by exact_mod_cast hLe
    have hGeR : (multCnt d : ℝ) ≤ (multCntNe d : ℝ) + 1 := by exact_mod_cast hGe
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Step 4: Telescoping tail bound `∑ k ∈ Icc (K + 1) M, 1 / k² ≤ 1 / K` (by induction on `M`).
  have hInvSqTail : ∀ M : ℕ, (∑ k ∈ Finset.Icc (K + 1) M, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 1 / (K : ℝ) := by
    intro M
    have hBound : ∀ M' : ℕ, (∑ k ∈ Finset.Icc (K + 1) M', (1 : ℝ) / ((k : ℝ) ^ 2)) ≤
        1 / (K : ℝ) - 1 / ((max K M' : ℕ) : ℝ) := by
      intro M'
      induction M' with
      | zero =>
        have hEmp : Finset.Icc (K + 1) 0 = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hEmp, Finset.sum_empty, Nat.max_zero, sub_self]
      | succ m ih =>
        by_cases hm : m < K
        · have hEmp : Finset.Icc (K + 1) (m + 1) = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hEmp, Finset.sum_empty, max_eq_left (by omega : m + 1 ≤ K), sub_self]
        · have hKlem : K ≤ m := by omega
          have hIns : Finset.Icc (K + 1) (m + 1) = insert (m + 1) (Finset.Icc (K + 1) m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hNotMem : m + 1 ∉ Finset.Icc (K + 1) m := by simp only [Finset.mem_Icc]; omega
          rw [hIns, Finset.sum_insert hNotMem]
          rw [max_eq_right hKlem] at ih
          rw [max_eq_right (by omega : K ≤ m + 1)]
          have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          have hm1Pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hStep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
            have hEq : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
              push_cast; field_simp [hmPos.ne', hm1Pos.ne']; ring
            rw [hEq]
            refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hmPos hm1Pos) ?_
            push_cast; nlinarith
          linarith
    have hMaxPos : (0 : ℝ) < ((max K M : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [hBound M, div_pos (by norm_num : (0 : ℝ) < 1) hMaxPos]
  -- Step 5: Assemble main-term vs error bound across `g ∈ Icc 1 G`!
  have hMainEq : (∑ g ∈ Finset.Icc 1 G, (1 : ℝ) / (g : ℝ)) * (∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) / ((k : ℝ) ^ 2)) =
      (1 / ((L₁ : ℝ) * (L₂ : ℝ))) *
        ∑ g ∈ Finset.Icc 1 G, (g : ℝ) * ∑ k ∈ Finset.Icc 1 K,
          (μ k : ℝ) * (((L₁ : ℝ) * (L₂ : ℝ)) / (((g * k : ℕ) : ℝ) ^ 2)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hgPos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hg).1; omega)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    push_cast; field_simp [hgPos.ne', hkPos.ne', hL1Pos.ne', hL2Pos.ne']
  rw [hStep1, hMainEq, ← mul_sub, abs_mul, abs_of_pos (div_pos (by norm_num) hAreaPos),
      ← Finset.sum_sub_distrib]
  have hPerG : ∀ g ∈ Finset.Icc 1 G,
      |(g : ℝ) * ((R.filter fun w => gOf w = g).card : ℝ) -
        (g : ℝ) * ∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) * (((L₁ : ℝ) * (L₂ : ℝ)) / (((g * k : ℕ) : ℝ) ^ 2))| ≤
      (g : ℝ) * (∑ k ∈ Finset.Icc 1 K, (((L₁ : ℝ) + (L₂ : ℝ)) / ((g * k : ℕ) : ℝ) + 2)) +
      (g : ℝ) * (∑ k ∈ Finset.Icc (K + 1) (n / g),
        (((L₁ : ℝ) * (L₂ : ℝ)) / (((g * k : ℕ) : ℝ) ^ 2) + ((L₁ : ℝ) + (L₂ : ℝ)) / ((g * k : ℕ) : ℝ) + 1)) := by
    intro g hg
    have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
    have hgPos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg1
    rw [← mul_sub, abs_mul, abs_of_pos hgPos, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hgPos.le
    have hTri := abs_sub_le
      ((R.filter fun w => gOf w = g).card : ℝ)
      (∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) * (multCntNe (g * k) : ℝ))
      (∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) * (((L₁ : ℝ) * (L₂ : ℝ)) / (((g * k : ℕ) : ℝ) ^ 2)))
    have hPart1 : |∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) * (multCntNe (g * k) : ℝ) -
        ∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) * (((L₁ : ℝ) * (L₂ : ℝ)) / (((g * k : ℕ) : ℝ) ^ 2))| ≤
        ∑ k ∈ Finset.Icc 1 K, (((L₁ : ℝ) + (L₂ : ℝ)) / ((g * k : ℕ) : ℝ) + 2) := by
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k hk => ?_)
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hgk1 : 1 ≤ g * k := Nat.mul_pos hg1 hk1
      rw [← mul_sub, abs_mul]
      have hDiff : |(multCntNe (g * k) : ℝ) - ((L₁ : ℝ) * (L₂ : ℝ)) / (((g * k : ℕ) : ℝ) ^ 2)| ≤
          ((L₁ : ℝ) + (L₂ : ℝ)) / ((g * k : ℕ) : ℝ) + 2 := by
        have h1 := abs_sub_le (multCntNe (g * k) : ℝ) (multCnt (g * k) : ℝ)
          (((L₁ : ℝ) * (L₂ : ℝ)) / (((g * k : ℕ) : ℝ) ^ 2))
        linarith [hNeDiff (g * k), hMultApprox (g * k) hgk1]
      calc |(μ k : ℝ)| * |(multCntNe (g * k) : ℝ) - _|
          ≤ 1 * (((L₁ : ℝ) + (L₂ : ℝ)) / ((g * k : ℕ) : ℝ) + 2) :=
            mul_le_mul (abs_moebius_real_le_one k) hDiff (abs_nonneg _) (by norm_num)
        _ = _ := one_mul _
    have hPart2 : (∑ k ∈ Finset.Icc (K + 1) (n / g), (multCntNe (g * k) : ℝ)) ≤
        ∑ k ∈ Finset.Icc (K + 1) (n / g),
          (((L₁ : ℝ) * (L₂ : ℝ)) / (((g * k : ℕ) : ℝ) ^ 2) + ((L₁ : ℝ) + (L₂ : ℝ)) / ((g * k : ℕ) : ℝ) + 1) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hgk1 : 1 ≤ g * k := Nat.mul_pos hg1 hk1
      have hLeC : (multCntNe (g * k) : ℝ) ≤ (multCnt (g * k) : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun w hw => by
          rcases Finset.mem_filter.mp hw with ⟨hwR, _, hd1, hd2⟩; exact Finset.mem_filter.mpr ⟨hwR, hd1, hd2⟩)
      linarith [(abs_le.mp (hMultApprox (g * k) hgk1)).2]
    linarith [hMobPerG g hg]
  have hHarmN : ∀ M : ℕ, M ≤ n → (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
    intro M hMn
    by_cases hM0 : M = 0
    · subst hM0; simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
      have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      linarith
    · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
      have hLog := Real.log_le_log (Nat.cast_pos.mpr hM1) (by exact_mod_cast hMn : (M : ℝ) ≤ (n : ℝ))
      linarith [(harmonic_sum_bounds hM1).2]
  have hSumTot : (∑ g ∈ Finset.Icc 1 G,
      |(g : ℝ) * ((R.filter fun w => gOf w = g).card : ℝ) -
        (g : ℝ) * ∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) * (((L₁ : ℝ) * (L₂ : ℝ)) / (((g * k : ℕ) : ℝ) ^ 2))|) ≤
      (G : ℝ) * ((L₁ : ℝ) + (L₂ : ℝ)) * (1 + Real.log (n : ℝ)) +
      2 * ((G : ℝ) ^ 2) * (K : ℝ) +
      ((L₁ : ℝ) * (L₂ : ℝ)) * (1 / (K : ℝ)) * (1 + Real.log (n : ℝ)) +
      (G : ℝ) * (n : ℝ) := by
    refine le_trans (Finset.sum_le_sum hPerG) ?_
    have hPerGSimp : ∀ g ∈ Finset.Icc 1 G,
        (g : ℝ) * (∑ k ∈ Finset.Icc 1 K, (((L₁ : ℝ) + (L₂ : ℝ)) / ((g * k : ℕ) : ℝ) + 2)) +
        (g : ℝ) * (∑ k ∈ Finset.Icc (K + 1) (n / g),
          (((L₁ : ℝ) * (L₂ : ℝ)) / (((g * k : ℕ) : ℝ) ^ 2) + ((L₁ : ℝ) + (L₂ : ℝ)) / ((g * k : ℕ) : ℝ) + 1)) ≤
        ((L₁ : ℝ) + (L₂ : ℝ)) * (1 + Real.log (n : ℝ)) +
        2 * (G : ℝ) * (K : ℝ) +
        (((L₁ : ℝ) * (L₂ : ℝ)) * (1 / (K : ℝ))) * ((1 : ℝ) / (g : ℝ)) +
        (n : ℝ) := by
      intro g hg
      rcases Finset.mem_Icc.mp hg with ⟨hg1, hgG⟩
      have hgPos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg1
      have hGge : (g : ℝ) ≤ (G : ℝ) := by exact_mod_cast hgG
      have hT1 : (g : ℝ) * (∑ k ∈ Finset.Icc 1 K, (((L₁ : ℝ) + (L₂ : ℝ)) / ((g * k : ℕ) : ℝ))) +
          (g : ℝ) * (∑ k ∈ Finset.Icc (K + 1) (n / g), (((L₁ : ℝ) + (L₂ : ℝ)) / ((g * k : ℕ) : ℝ))) ≤
          ((L₁ : ℝ) + (L₂ : ℝ)) * (1 + Real.log (n : ℝ)) := by
        have hSimp : ∀ S : Finset ℕ, (g : ℝ) * (∑ k ∈ S, (((L₁ : ℝ) + (L₂ : ℝ)) / ((g * k : ℕ) : ℝ))) =
            ((L₁ : ℝ) + (L₂ : ℝ)) * (∑ k ∈ S, (1 : ℝ) / (k : ℝ)) := fun S => by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          push_cast; field_simp [hgPos.ne']
        rw [hSimp, hSimp, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hDisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (n / g)) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
        rw [← Finset.sum_union hDisj]
        have hSub : Finset.Icc 1 K ∪ Finset.Icc (K + 1) (n / g) ⊆ Finset.Icc 1 n := by
          intro k hk; rcases Finset.mem_union.mp hk with h1 | h2
          · rcases Finset.mem_Icc.mp h1 with ⟨a, b⟩; exact Finset.mem_Icc.mpr ⟨a, le_trans b hKn⟩
          · rcases Finset.mem_Icc.mp h2 with ⟨a, b⟩
            exact Finset.mem_Icc.mpr ⟨by omega, le_trans b (Nat.div_le_self n g)⟩
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)) (hHarmN n le_rfl)
      have hT2 : (g : ℝ) * (∑ _k ∈ Finset.Icc 1 K, (2 : ℝ)) ≤ 2 * (G : ℝ) * (K : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul]
        nlinarith [Nat.cast_nonneg (α := ℝ) K]
      have hT3 : (g : ℝ) * (∑ k ∈ Finset.Icc (K + 1) (n / g), (((L₁ : ℝ) * (L₂ : ℝ)) / (((g * k : ℕ) : ℝ) ^ 2))) ≤
          (((L₁ : ℝ) * (L₂ : ℝ)) * (1 / (K : ℝ))) * ((1 : ℝ) / (g : ℝ)) := by
        have hEq : (g : ℝ) * (∑ k ∈ Finset.Icc (K + 1) (n / g), (((L₁ : ℝ) * (L₂ : ℝ)) / (((g * k : ℕ) : ℝ) ^ 2))) =
            (((L₁ : ℝ) * (L₂ : ℝ)) * ((1 : ℝ) / (g : ℝ))) *
              (∑ k ∈ Finset.Icc (K + 1) (n / g), (1 : ℝ) / ((k : ℝ) ^ 2)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          push_cast; field_simp [hgPos.ne']
        rw [hEq]
        calc (((L₁ : ℝ) * (L₂ : ℝ)) * ((1 : ℝ) / (g : ℝ))) * _
            ≤ (((L₁ : ℝ) * (L₂ : ℝ)) * ((1 : ℝ) / (g : ℝ))) * (1 / (K : ℝ)) :=
              mul_le_mul_of_nonneg_left (hInvSqTail (n / g)) (by positivity)
          _ = (((L₁ : ℝ) * (L₂ : ℝ)) * (1 / (K : ℝ))) * ((1 : ℝ) / (g : ℝ)) := by ring
      have hT4 : (g : ℝ) * (∑ _k ∈ Finset.Icc (K + 1) (n / g), (1 : ℝ)) ≤ (n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hCard : (Finset.Icc (K + 1) (n / g)).card ≤ n / g := by
          calc (Finset.Icc (K + 1) (n / g)).card
              ≤ (Finset.Icc 1 (n / g)).card := Finset.card_le_card (Finset.Icc_subset_Icc (by omega) le_rfl)
            _ = n / g := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel _ 1
        have hMul : g * (Finset.Icc (K + 1) (n / g)).card ≤ n :=
          le_trans (Nat.mul_le_mul_left g hCard) (Nat.mul_div_le n g)
        exact_mod_cast hMul
      have hSplit1 : (g : ℝ) * (∑ k ∈ Finset.Icc 1 K, (((L₁ : ℝ) + (L₂ : ℝ)) / ((g * k : ℕ) : ℝ) + 2)) =
          (g : ℝ) * (∑ k ∈ Finset.Icc 1 K, (((L₁ : ℝ) + (L₂ : ℝ)) / ((g * k : ℕ) : ℝ))) +
          (g : ℝ) * (∑ _k ∈ Finset.Icc 1 K, (2 : ℝ)) := by
        rw [Finset.sum_add_distrib, mul_add]
      have hSplit2 : (g : ℝ) * (∑ k ∈ Finset.Icc (K + 1) (n / g),
            (((L₁ : ℝ) * (L₂ : ℝ)) / (((g * k : ℕ) : ℝ) ^ 2) + ((L₁ : ℝ) + (L₂ : ℝ)) / ((g * k : ℕ) : ℝ) + 1)) =
          (g : ℝ) * (∑ k ∈ Finset.Icc (K + 1) (n / g), (((L₁ : ℝ) * (L₂ : ℝ)) / (((g * k : ℕ) : ℝ) ^ 2))) +
          (g : ℝ) * (∑ k ∈ Finset.Icc (K + 1) (n / g), (((L₁ : ℝ) + (L₂ : ℝ)) / ((g * k : ℕ) : ℝ))) +
          (g : ℝ) * (∑ _k ∈ Finset.Icc (K + 1) (n / g), (1 : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add]
      linarith
    refine le_trans (Finset.sum_le_sum hPerGSimp) ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.sum_const, Finset.sum_const, ← Finset.mul_sum,
        Nat.card_Icc, show G + 1 - 1 = G by omega, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    have hHarmG := hHarmN G hGn
    have h3 : (((L₁ : ℝ) * (L₂ : ℝ)) * (1 / (K : ℝ))) * (∑ g ∈ Finset.Icc 1 G, (1 : ℝ) / (g : ℝ)) ≤
        ((L₁ : ℝ) * (L₂ : ℝ)) * (1 / (K : ℝ)) * (1 + Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hHarmG (by positivity)
    linarith [show (G : ℝ) * (2 * (G : ℝ) * (K : ℝ)) = 2 * ((G : ℝ) ^ 2) * (K : ℝ) by ring,
              show (G : ℝ) * (((L₁ : ℝ) + (L₂ : ℝ)) * (1 + Real.log (n : ℝ))) =
                (G : ℝ) * ((L₁ : ℝ) + (L₂ : ℝ)) * (1 + Real.log (n : ℝ)) by ring]
  have hFin := le_trans (Finset.abs_sum_le_sum_abs _ _) hSumTot
  calc (1 / ((L₁ : ℝ) * (L₂ : ℝ))) * |∑ g ∈ Finset.Icc 1 G, _|
      ≤ (1 / ((L₁ : ℝ) * (L₂ : ℝ))) * _ := mul_le_mul_of_nonneg_left hFin (by positivity)
    _ = (((G : ℝ) * ((L₁ : ℝ) + (L₂ : ℝ))) / ((L₁ : ℝ) * (L₂ : ℝ))) * (1 + Real.log (n : ℝ)) +
        (2 * ((G : ℝ) ^ 2) * (K : ℝ)) / ((L₁ : ℝ) * (L₂ : ℝ)) +
        (1 / (K : ℝ)) * (1 + Real.log (n : ℝ)) +
        ((G : ℝ) * (n : ℝ)) / ((L₁ : ℝ) * (L₂ : ℝ)) := by
      field_simp [hL1Pos.ne', hL2Pos.ne']

end NoThreeInLine.Closure
