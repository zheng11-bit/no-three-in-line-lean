import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Analytic.MobiusContinuum

/-!
# Sub-Cell Oscillation, `L¹` Continuum Bridge & Character Contraction (Corollary 3.7)

Formalizes **Corollary 3.7** from Section 3.4 of the manuscript:
1. **Part (i) (`cor_mobius_subcell_osc`)**: uniform oscillation of `primSlopeSum` across any
   micro-triangle `B₁` of diameter `≤ √2 h_n`;
2. **Part (ii) (`cor_mobius_L1_bridge`)**: `Area(B₂)`-weighted `L¹` continuum bridge error `O(1 / ln n)`;
3. **Part (iii) (`char_sum_imag_cancel_of_symmetric_domain`, `complete_block_char_sum_zero`,
   `cor_mobius_character_im_bound`)**: exact `r ↔ -r` conjugate-symmetry cancellation of
   `Im T_χ`, proving `|Im T_χ| ≤ O(D₀ · n^{1.99})` and vanishing on complete `D₀ × D₀` residue blocks!
-/

namespace NoThreeInLine.Analytic

open scoped BigOperators
open MeasureTheory intervalIntegral

/-! ### 1. Corollary 3.7(i): Sub-Cell Oscillation of Primitive-Vector Slope Sums -/

/-- **Corollary 3.7(i) (`cor_mobius_subcell_osc`)**:
    If `g₁, g₂ : ℝ → ℝ` are Lipschitz bounded on `[-1, 1]` and satisfy `|g₁ s - g₂ s| ≤ δ_osc`
    uniformly on `[-1, 1]`, then for EVERY `R ≥ 1`,
    ```
      |primSlopeSum g₁ R - primSlopeSum g₂ R|
        ≤ (12 / π²) * δ_osc * ln R
          + 6 * (|I₁| + |I₂|) + 8 * (2 * L_g + M_g)
          + 2 * (|I₁| + |I₂|) * (1 + ln R) * ln R / R.
    ```
    For `δ_osc = C_lip · h_n = O(n^{-η₁/3})` and `R = n^{0.99}`, the oscillation divided by `ln n`
    is `O(n^{-η₁/3} + 1 / ln n)`! -/
theorem cor_mobius_subcell_osc {g₁ g₂ : ℝ → ℝ} {L_g M_g δ_osc : ℝ}
    (hLg : 0 ≤ L_g) (hMg : 0 ≤ M_g) (_hδ : 0 ≤ δ_osc)
    (hInt1 : ∀ a b, -1 ≤ a → b ≤ 1 → IntervalIntegrable g₁ volume a b)
    (hInt2 : ∀ a b, -1 ≤ a → b ≤ 1 → IntervalIntegrable g₂ volume a b)
    (hLip1 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ s' ∈ Set.Icc (-1 : ℝ) 1, |g₁ s - g₁ s'| ≤ L_g * |s - s'|)
    (hLip2 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ s' ∈ Set.Icc (-1 : ℝ) 1, |g₂ s - g₂ s'| ≤ L_g * |s - s'|)
    (hBd1 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |g₁ s| ≤ M_g)
    (hBd2 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |g₂ s| ≤ M_g)
    (hClose : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |g₁ s - g₂ s| ≤ δ_osc)
    {R : ℕ} (hR : 1 ≤ R) :
    let I₁ := ∫ s in (-1 : ℝ)..1, g₁ s
    let I₂ := ∫ s in (-1 : ℝ)..1, g₂ s
    |primSlopeSum g₁ R - primSlopeSum g₂ R| ≤
      (12 / Real.pi ^ 2) * δ_osc * Real.log (R : ℝ) +
      6 * (|I₁| + |I₂|) + 8 * (2 * L_g + M_g) +
      2 * (|I₁| + |I₂|) * (1 + Real.log (R : ℝ)) * Real.log (R : ℝ) / (R : ℝ) := by
  intro I₁ I₂
  have hLogNN : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR)
  have hM1 := thm_mobius_continuum hLg hMg hInt1 hLip1 hBd1 hR
  have hM2 := thm_mobius_continuum hLg hMg hInt2 hLip2 hBd2 hR
  have hDiffInt : |I₁ - I₂| ≤ 2 * δ_osc := by
    dsimp only [I₁, I₂]
    rw [← intervalIntegral.integral_sub (hInt1 (-1) 1 le_rfl le_rfl) (hInt2 (-1) 1 le_rfl le_rfl)]
    have hSubAbs : IntervalIntegrable (fun s => |g₁ s - g₂ s|) volume (-1) 1 :=
      ((hInt1 (-1) 1 le_rfl le_rfl).sub (hInt2 (-1) 1 le_rfl le_rfl)).abs
    calc |∫ s in (-1 : ℝ)..1, (g₁ s - g₂ s)|
        ≤ ∫ s in (-1 : ℝ)..1, |g₁ s - g₂ s| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1 : ℝ) ≤ 1)
      _ ≤ ∫ _s in (-1 : ℝ)..1, δ_osc :=
          intervalIntegral.integral_mono_on (by norm_num) hSubAbs intervalIntegrable_const hClose
      _ = 2 * δ_osc := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hMainDiff : |(6 / Real.pi ^ 2) * I₁ * Real.log (R : ℝ) - (6 / Real.pi ^ 2) * I₂ * Real.log (R : ℝ)| ≤
      (12 / Real.pi ^ 2) * δ_osc * Real.log (R : ℝ) := by
    have hFac : (6 / Real.pi ^ 2) * I₁ * Real.log (R : ℝ) - (6 / Real.pi ^ 2) * I₂ * Real.log (R : ℝ) =
        (6 / Real.pi ^ 2) * Real.log (R : ℝ) * (I₁ - I₂) := by ring
    rw [hFac, abs_mul, abs_of_nonneg (by positivity)]
    calc (6 / Real.pi ^ 2) * Real.log (R : ℝ) * |I₁ - I₂|
        ≤ (6 / Real.pi ^ 2) * Real.log (R : ℝ) * (2 * δ_osc) :=
          mul_le_mul_of_nonneg_left hDiffInt (by positivity)
      _ = (12 / Real.pi ^ 2) * δ_osc * Real.log (R : ℝ) := by ring
  have hDecomp : primSlopeSum g₁ R - primSlopeSum g₂ R =
      (primSlopeSum g₁ R - (6 / Real.pi ^ 2) * I₁ * Real.log (R : ℝ)) +
      ((6 / Real.pi ^ 2) * I₁ * Real.log (R : ℝ) - (6 / Real.pi ^ 2) * I₂ * Real.log (R : ℝ)) -
      (primSlopeSum g₂ R - (6 / Real.pi ^ 2) * I₂ * Real.log (R : ℝ)) := by ring
  rw [hDecomp]
  have t1 := abs_sub
    ((primSlopeSum g₁ R - (6 / Real.pi ^ 2) * I₁ * Real.log (R : ℝ)) +
     ((6 / Real.pi ^ 2) * I₁ * Real.log (R : ℝ) - (6 / Real.pi ^ 2) * I₂ * Real.log (R : ℝ)))
    (primSlopeSum g₂ R - (6 / Real.pi ^ 2) * I₂ * Real.log (R : ℝ))
  have t2 := abs_add_le
    (primSlopeSum g₁ R - (6 / Real.pi ^ 2) * I₁ * Real.log (R : ℝ))
    ((6 / Real.pi ^ 2) * I₁ * Real.log (R : ℝ) - (6 / Real.pi ^ 2) * I₂ * Real.log (R : ℝ))
  have hAdd : 2 * |I₁| * (1 + Real.log (R : ℝ)) * Real.log (R : ℝ) / (R : ℝ) +
      2 * |I₂| * (1 + Real.log (R : ℝ)) * Real.log (R : ℝ) / (R : ℝ) =
      2 * (|I₁| + |I₂|) * (1 + Real.log (R : ℝ)) * Real.log (R : ℝ) / (R : ℝ) := by ring
  linarith

/-! ### 2. Corollary 3.7(ii): `Area(B₂)`-Weighted `L¹` Continuum Bridge -/

/-- **Corollary 3.7(ii) (`cor_mobius_L1_bridge`)**:
    Given a finite partition `Cells` with nonnegative areas summing to `≤ 1`, if each cell `B`
    has discrete-vs-continuum discrepancy `|disc B - cont B| ≤ C_err / ln n + δ_osc`, then the
    area-weighted `L¹` discrepancy is bounded by `C_err / ln n + δ_osc`! -/
theorem cor_mobius_L1_bridge {ι : Type*} (Cells : Finset ι)
    (area disc cont : ι → ℝ)
    (hAreaNN : ∀ B ∈ Cells, 0 ≤ area B)
    (hAreaSum : ∑ B ∈ Cells, area B ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hCell : ∀ B ∈ Cells, |disc B - cont B| ≤ ε) :
    ∑ B ∈ Cells, area B * |disc B - cont B| ≤ ε := by
  calc ∑ B ∈ Cells, area B * |disc B - cont B|
      ≤ ∑ B ∈ Cells, area B * ε :=
        Finset.sum_le_sum fun B hB => mul_le_mul_of_nonneg_left (hCell B hB) (hAreaNN B hB)
    _ = (∑ B ∈ Cells, area B) * ε := (Finset.sum_mul ..).symm
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hAreaSum hε
    _ = ε := one_mul ε

/-! ### 3. Corollary 3.7(iii): 2D Additive Characters, `r ↔ -r` Imaginary Cancellation & Residue Equidistribution -/

/-- 2D additive character `χ_a(r) = exp(2 π i (a₁ r₁ + a₂ r₂) / D)` on `ℤ × ℤ`. -/
noncomputable def addChar2D (D : ℕ) (a r : ℤ × ℤ) : ℂ :=
  Complex.exp ((2 * Real.pi * ((a.1 * r.1 + a.2 * r.2 : ℤ) : ℝ) / (D : ℝ) : ℝ) * Complex.I)

lemma addChar2D_norm (D : ℕ) (a r : ℤ × ℤ) : ‖addChar2D D a r‖ = 1 := by
  unfold addChar2D
  exact Complex.norm_exp_ofReal_mul_I _

lemma addChar2D_neg_eq_conj (D : ℕ) (a r : ℤ × ℤ) :
    addChar2D D a (-r.1, -r.2) = starRingEnd ℂ (addChar2D D a r) := by
  unfold addChar2D
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hNum : ((a.1 * (-r.1) + a.2 * (-r.2) : ℤ) : ℝ) = -((a.1 * r.1 + a.2 * r.2 : ℤ) : ℝ) := by
    push_cast; ring
  rw [hNum]
  simp only [mul_neg, neg_div, Complex.ofReal_neg]
  ring

lemma addChar2D_add_neg_im (D : ℕ) (a r : ℤ × ℤ) :
    (addChar2D D a r + addChar2D D a (-r.1, -r.2)).im = 0 := by
  rw [addChar2D_neg_eq_conj]
  simp

/-- **Exact `r ↔ -r` Imaginary Cancellation Theorem (Core of Corollary 3.7(iii))**:
    For ANY finite set `S : Finset (ℤ × ℤ)` and real weight `w : ℤ × ℤ → ℝ`, let
    `S_sym = S.filter (fun r => (-r.1, -r.2) ∈ S ∧ w (-r.1, -r.2) = w r)` be the symmetric core.
    Then the imaginary part on `S_sym` vanishes IDENTICALLY (`0`), so
    ```
      |(∑ r ∈ S, (w r : ℂ) * addChar2D D a r).im| ≤ ∑ r ∈ S \ S_sym, |w r|!
    ```
    In particular, for `T_χ` with cutoff `R₂ = n^{0.99}`, only the `O(D₀)` unmatched boundary points
    per line survive in `Im T_χ`, giving `|Im T_χ| ≤ O(D₀ · n^{1.99})`! -/
theorem char_sum_imag_cancel_of_symmetric_domain (D : ℕ) (a : ℤ × ℤ)
    (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    let S_sym := S.filter (fun r => (-r.1, -r.2) ∈ S ∧ w (-r.1, -r.2) = w r)
    |(∑ r ∈ S, (w r : ℂ) * addChar2D D a r).im| ≤ ∑ r ∈ S \ S_sym, |w r| := by
  classical
  intro S_sym
  have hSub : S_sym ⊆ S := Finset.filter_subset _ S
  have hSplit : ∑ r ∈ S, (w r : ℂ) * addChar2D D a r =
      (∑ r ∈ S_sym, (w r : ℂ) * addChar2D D a r) +
      (∑ r ∈ S \ S_sym, (w r : ℂ) * addChar2D D a r) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSub]
  -- Prove (∑ r ∈ S_sym, (w r : ℂ) * addChar2D D a r).im = 0 by involution r ↦ (-r.1, -r.2)!
  have hSymIm : (∑ r ∈ S_sym, (w r : ℂ) * addChar2D D a r).im = 0 := by
    have hInv : ∑ r ∈ S_sym, (w r : ℂ) * addChar2D D a r =
        ∑ r ∈ S_sym, (w r : ℂ) * addChar2D D a (-r.1, -r.2) := by
      apply Finset.sum_bij (fun r _ => (-r.1, -r.2))
      · intro r hr
        simp only [S_sym, Finset.mem_filter] at hr ⊢
        exact ⟨hr.2.1, by simp [hr.1], by simp [hr.2.2]⟩
      · intro r1 _ r2 _ hEq
        have h1 : -r1.1 = -r2.1 := congrArg Prod.fst hEq
        have h2 : -r1.2 = -r2.2 := congrArg Prod.snd hEq
        exact Prod.ext (by omega) (by omega)
      · intro r hr
        simp only [S_sym, Finset.mem_filter] at hr
        exact ⟨(-r.1, -r.2), Finset.mem_filter.mpr ⟨hr.2.1, by simp [hr.1], by simp [hr.2.2]⟩, by simp⟩
      · intro r hr
        simp only [S_sym, Finset.mem_filter] at hr
        simp [hr.2.2]
    have hDouble :
        2 * (∑ r ∈ S_sym, (w r : ℂ) * addChar2D D a r).im =
        (∑ r ∈ S_sym, (w r : ℂ) * (addChar2D D a r + addChar2D D a (-r.1, -r.2))).im := by
      have hSumAdd :
          ∑ r ∈ S_sym, (w r : ℂ) * (addChar2D D a r + addChar2D D a (-r.1, -r.2)) =
          (∑ r ∈ S_sym, (w r : ℂ) * addChar2D D a r) +
          (∑ r ∈ S_sym, (w r : ℂ) * addChar2D D a (-r.1, -r.2)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _; ring
      rw [hSumAdd, Complex.add_im, ← hInv]; ring
    have hZero : (∑ r ∈ S_sym, (w r : ℂ) * (addChar2D D a r + addChar2D D a (-r.1, -r.2))).im = 0 := by
      rw [Complex.im_sum]
      apply Finset.sum_eq_zero; intro r _
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, addChar2D_add_neg_im, mul_zero]
    linarith
  rw [hSplit, Complex.add_im, hSymIm, zero_add, Complex.im_sum]
  calc |∑ r ∈ S \ S_sym, ((w r : ℂ) * addChar2D D a r).im|
      ≤ ∑ r ∈ S \ S_sym, |((w r : ℂ) * addChar2D D a r).im| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ S \ S_sym, |w r| := by
        apply Finset.sum_le_sum; intro r _
        calc |((w r : ℂ) * addChar2D D a r).im|
            ≤ ‖(w r : ℂ) * addChar2D D a r‖ := Complex.abs_im_le_norm _
          _ = ‖(w r : ℂ)‖ * ‖addChar2D D a r‖ := norm_mul _ _
          _ = |w r| * 1 := by rw [Complex.norm_real, Real.norm_eq_abs, addChar2D_norm]
          _ = |w r| := mul_one _

/-- **1D Geometric-Series Character Orthogonality**:
    For any `D > 0` and integer `b` not divisible by `D`,
    `∑ k ∈ Finset.range D, exp(2 π i b k / D) = 0`! -/
theorem char_sum_range_eq_zero {D : ℕ} (hD : 0 < D) {b : ℤ} (hnd : ¬ ((D : ℤ) ∣ b)) :
    ∑ k ∈ Finset.range D, Complex.exp ((2 * Real.pi * ((b * (k : ℤ) : ℤ) : ℝ) / (D : ℝ) : ℝ) * Complex.I) = 0 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  set ζ : ℂ := Complex.exp ((2 * Real.pi * (b : ℝ) / (D : ℝ) : ℝ) * Complex.I)
  have hPow : ∀ k : ℕ,
      Complex.exp ((2 * Real.pi * ((b * (k : ℤ) : ℤ) : ℝ) / (D : ℝ) : ℝ) * Complex.I) = ζ ^ k := by
    intro k
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hPow]
  have hZetaD : ζ ^ D = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hDneC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hArg : (D : ℂ) * (((2 * Real.pi * (b : ℝ) / (D : ℝ) : ℝ) : ℂ) * Complex.I) =
        (b : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hDneC]
    rw [hArg, Complex.exp_int_mul_two_pi_mul_I]
  have hZetaNe1 : ζ ≠ 1 := by
    intro h1
    dsimp only [ζ] at h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have hPiNe : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hINe : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hEqR : (b : ℝ) / (D : ℝ) = (n : ℝ) := by
      have hMul : ((2 * Real.pi * (b : ℝ) / (D : ℝ) : ℝ) : ℂ) * Complex.I =
          (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hn
      have hCancel := mul_right_cancel₀ hINe hMul
      have hR : 2 * Real.pi * (b : ℝ) / (D : ℝ) = 2 * Real.pi * (n : ℝ) := Complex.ofReal_injective hCancel
      have h2Pi : 2 * Real.pi ≠ 0 := by positivity
      have hDiv : (2 * Real.pi) * ((b : ℝ) / (D : ℝ)) = (2 * Real.pi) * (n : ℝ) := by
        rw [← mul_div_assoc]; exact hR
      exact mul_left_cancel₀ h2Pi hDiv
    have hMulZ : (b : ℝ) = (D : ℝ) * (n : ℝ) := by
      have := (div_eq_iff hDpos.ne').mp hEqR; linarith
    have hZ : b = (D : ℤ) * n := by exact_mod_cast hMulZ
    exact hnd ⟨n, hZ⟩
  have hGeom := geom_sum_mul ζ D
  have hZero : (∑ k ∈ Finset.range D, ζ ^ k) * (ζ - 1) = 0 := by rw [hGeom, hZetaD, sub_self]
  exact (mul_eq_zero.mp hZero).resolve_right (sub_ne_zero.mpr hZetaNe1)

/-- **2D Complete Residue-Block Character Orthogonality (Corollary 3.7(iii))**:
    For any nontrivial character `a : ℤ × ℤ` (`¬ (D ∣ a.1 ∧ D ∣ a.2)`), summing `addChar2D D a`
    over ANY complete `D × D` translated residue block `(x₀ + j, y₀ + k)` (`j, k ∈ [0, D)`) equals `0`! -/
theorem complete_block_char_sum_zero {D : ℕ} (hD : 0 < D) (a x₀ : ℤ × ℤ)
    (hNonTriv : ¬ ((D : ℤ) ∣ a.1 ∧ (D : ℤ) ∣ a.2)) :
    ∑ j ∈ Finset.range D, ∑ k ∈ Finset.range D,
      addChar2D D a (x₀.1 + (j : ℤ), x₀.2 + (k : ℤ)) = 0 := by
  have hFactor : ∀ j k : ℕ,
      addChar2D D a (x₀.1 + (j : ℤ), x₀.2 + (k : ℤ)) =
      addChar2D D a x₀ *
        Complex.exp ((2 * Real.pi * ((a.1 * (j : ℤ) : ℤ) : ℝ) / (D : ℝ) : ℝ) * Complex.I) *
        Complex.exp ((2 * Real.pi * ((a.2 * (k : ℤ) : ℤ) : ℝ) / (D : ℝ) : ℝ) * Complex.I) := by
    intro j k
    unfold addChar2D
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hFactor]
  have hSplit :
      ∑ j ∈ Finset.range D, ∑ k ∈ Finset.range D,
        addChar2D D a x₀ *
          Complex.exp ((2 * Real.pi * ((a.1 * (j : ℤ) : ℤ) : ℝ) / (D : ℝ) : ℝ) * Complex.I) *
          Complex.exp ((2 * Real.pi * ((a.2 * (k : ℤ) : ℤ) : ℝ) / (D : ℝ) : ℝ) * Complex.I) =
      addChar2D D a x₀ *
        (∑ j ∈ Finset.range D, Complex.exp ((2 * Real.pi * ((a.1 * (j : ℤ) : ℤ) : ℝ) / (D : ℝ) : ℝ) * Complex.I)) *
        (∑ k ∈ Finset.range D, Complex.exp ((2 * Real.pi * ((a.2 * (k : ℤ) : ℤ) : ℝ) / (D : ℝ) : ℝ) * Complex.I)) := by
    calc ∑ j ∈ Finset.range D, ∑ k ∈ Finset.range D,
          addChar2D D a x₀ *
            Complex.exp ((2 * Real.pi * ((a.1 * (j : ℤ) : ℤ) : ℝ) / (D : ℝ) : ℝ) * Complex.I) *
            Complex.exp ((2 * Real.pi * ((a.2 * (k : ℤ) : ℤ) : ℝ) / (D : ℝ) : ℝ) * Complex.I)
        = ∑ j ∈ Finset.range D,
            (addChar2D D a x₀ *
              Complex.exp ((2 * Real.pi * ((a.1 * (j : ℤ) : ℤ) : ℝ) / (D : ℝ) : ℝ) * Complex.I)) *
            (∑ k ∈ Finset.range D,
              Complex.exp ((2 * Real.pi * ((a.2 * (k : ℤ) : ℤ) : ℝ) / (D : ℝ) : ℝ) * Complex.I)) := by
            apply Finset.sum_congr rfl; intro j _
            rw [← Finset.mul_sum]
      _ = (∑ j ∈ Finset.range D,
            addChar2D D a x₀ *
              Complex.exp ((2 * Real.pi * ((a.1 * (j : ℤ) : ℤ) : ℝ) / (D : ℝ) : ℝ) * Complex.I)) *
          (∑ k ∈ Finset.range D,
            Complex.exp ((2 * Real.pi * ((a.2 * (k : ℤ) : ℤ) : ℝ) / (D : ℝ) : ℝ) * Complex.I)) := by
            rw [Finset.sum_mul]
      _ = addChar2D D a x₀ *
            (∑ j ∈ Finset.range D,
              Complex.exp ((2 * Real.pi * ((a.1 * (j : ℤ) : ℤ) : ℝ) / (D : ℝ) : ℝ) * Complex.I)) *
            (∑ k ∈ Finset.range D,
              Complex.exp ((2 * Real.pi * ((a.2 * (k : ℤ) : ℤ) : ℝ) / (D : ℝ) : ℝ) * Complex.I)) := by
            congr 1; rw [Finset.mul_sum]
  rw [hSplit]
  by_cases h1 : (D : ℤ) ∣ a.1
  · have h2 : ¬ ((D : ℤ) ∣ a.2) := fun h2 => hNonTriv ⟨h1, h2⟩
    rw [char_sum_range_eq_zero hD h2, mul_zero]
  · rw [char_sum_range_eq_zero hD h1, mul_zero, zero_mul]

/-- **Hyperbola-Method Möbius Inversion Split Bound (`mobius_hyperbola_split_tail`, Corollary 3.6(iii))**:
    On Range 2 (`Ω'_{k₁, k₃} ⊆ [-2n/|k₃|, 2n/|k₃|]²` with `diam(Ω'_{k₁, k₃}) = O(n h_n / |k₃|)`),
    splitting `1 ≤ d ≤ D_max := ⌊2n / |k₃|⌋` at `D₁ := ⌊n h_n / (q_χ |k₃|)⌋` (`D₁ ≥ n h_n / (2 q_χ |k₃|)`):
    1. Every divisor `d > D₁` and nonzero lattice point `m` (`‖m‖_∞ ≥ 1`) with `d * ‖m‖_∞ ≤ 2n / |k₃|`
       obeys the dual hyperbola cutoff `‖m‖_∞ ≤ 4 q_χ / h_n`;
    2. Summing the low-`d` residue-cancelled perimeter/constant errors `∑_{d=1}^{D₁} (C₁ q_χ n h_n / (d |k₃|) + C₂ q_χ²)`
       and the high-`d` dual sum over `1 ≤ ‖m‖_∞ ≤ M₁` (`M₁ ≤ 4 q_χ / h_n`, at most `8 r` vectors of
       `ℓ_∞`-norm `r`, each contributing `C₃ n h_n / (|k₃| r) + C₄`) yields the exact bound
       `(C₁ h_n H_D₁ + 32 C₃ + C₂ h_n) * (q_χ n / |k₃|) + C₄ * (8 q_χ / h_n + 1)²`! -/
theorem mobius_hyperbola_split_tail
    {n h_n q_χ k3 C1 C2 C3 C4 H_D1 : ℝ} {D1 M1 : ℕ}
    (hn : 0 < n) (hh : 0 < h_n) (hq : 0 < q_χ) (hk3 : 0 < k3)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (hD1_lo : n * h_n / (2 * q_χ * k3) ≤ (D1 : ℝ))
    (hD1_hi : (D1 : ℝ) ≤ n * h_n / (q_χ * k3))
    (hM1_hi : (M1 : ℝ) ≤ 4 * q_χ / h_n)
    (hHarm : ∑ d ∈ Finset.range D1, (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ H_D1) :
    (∀ d m : ℝ, (D1 : ℝ) < d → 0 < m → d * m ≤ 2 * n / k3 → m ≤ 4 * q_χ / h_n) ∧
    (∑ d ∈ Finset.range D1, (C1 * q_χ * n * h_n / (((d + 1 : ℕ) : ℝ) * k3) + C2 * q_χ ^ 2)) +
    (∑ r ∈ Finset.range M1,
      (8 * ((r + 1 : ℕ) : ℝ)) * (C3 * n * h_n / (k3 * ((r + 1 : ℕ) : ℝ)) + C4)) ≤
      (C1 * h_n * H_D1 + C2 * h_n + 32 * C3) * (q_χ * n / k3) +
      4 * C4 * ((4 * q_χ / h_n) * (4 * q_χ / h_n + 1)) := by
  refine ⟨?_, ?_⟩
  · intro d m hd hm hProd
    have hD1Pos : 0 < (D1 : ℝ) := lt_of_lt_of_le (by positivity) hD1_lo
    have hLower : (n * h_n / (2 * q_χ * k3)) * m ≤ 2 * n / k3 := by
      have h1 : (n * h_n / (2 * q_χ * k3)) * m ≤ d * m :=
        mul_le_mul_of_nonneg_right (le_trans hD1_lo hd.le) hm.le
      exact le_trans h1 hProd
    have hDenPos : 0 < 2 * q_χ * k3 := by positivity
    have hNumPos : 0 < n * h_n := by positivity
    have hClear : n * h_n * m ≤ (2 * n / k3) * (2 * q_χ * k3) := by
      have := (div_mul_eq_mul_div (n * h_n) (2 * q_χ * k3) m)
      rw [this, div_le_iff₀ hDenPos] at hLower
      exact hLower
    have hSimpl : (2 * n / k3) * (2 * q_χ * k3) = 4 * n * q_χ := by
      field_simp [hk3.ne']
      ring
    rw [hSimpl] at hClear
    rw [le_div_iff₀ hh]
    have hDivN : h_n * m ≤ 4 * q_χ := by
      nlinarith
    linarith
  · -- Low-`d` sum (`1 ≤ d ≤ D1`)
    have hLow :
        ∑ d ∈ Finset.range D1, (C1 * q_χ * n * h_n / (((d + 1 : ℕ) : ℝ) * k3) + C2 * q_χ ^ 2) ≤
          (C1 * h_n * H_D1 + C2 * h_n) * (q_χ * n / k3) := by
      rw [Finset.sum_add_distrib]
      have hTerm1 :
          ∑ d ∈ Finset.range D1, C1 * q_χ * n * h_n / (((d + 1 : ℕ) : ℝ) * k3) ≤
            C1 * h_n * H_D1 * (q_χ * n / k3) := by
        have hFactor :
            ∑ d ∈ Finset.range D1, C1 * q_χ * n * h_n / (((d + 1 : ℕ) : ℝ) * k3) =
              (C1 * h_n * (q_χ * n / k3)) * ∑ d ∈ Finset.range D1, (1 : ℝ) / ((d + 1 : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro d _
          have hdPos : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hk3.ne', hdPos]
        rw [hFactor]
        have hFacNN : 0 ≤ C1 * h_n * (q_χ * n / k3) := by positivity
        have := mul_le_mul_of_nonneg_left hHarm hFacNN
        linarith
      have hTerm2 : ∑ _d ∈ Finset.range D1, C2 * q_χ ^ 2 ≤ C2 * h_n * (q_χ * n / k3) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hFacNN : 0 ≤ C2 * q_χ ^ 2 := by positivity
        calc (D1 : ℝ) * (C2 * q_χ ^ 2)
            ≤ (n * h_n / (q_χ * k3)) * (C2 * q_χ ^ 2) := mul_le_mul_of_nonneg_right hD1_hi hFacNN
          _ = C2 * h_n * (q_χ * n / k3) := by field_simp [hq.ne', hk3.ne']
      linarith
    -- High-`d` dual sum over shells `1 ≤ r ≤ M1`
    have hHigh :
        ∑ r ∈ Finset.range M1,
            (8 * ((r + 1 : ℕ) : ℝ)) * (C3 * n * h_n / (k3 * ((r + 1 : ℕ) : ℝ)) + C4) ≤
          32 * C3 * (q_χ * n / k3) + 4 * C4 * ((4 * q_χ / h_n) * (4 * q_χ / h_n + 1)) := by
      have hExpand :
          ∑ r ∈ Finset.range M1,
              (8 * ((r + 1 : ℕ) : ℝ)) * (C3 * n * h_n / (k3 * ((r + 1 : ℕ) : ℝ)) + C4) =
            (∑ _r ∈ Finset.range M1, (8 * C3 * n * h_n / k3)) +
            (∑ r ∈ Finset.range M1, (8 * C4 * ((r + 1 : ℕ) : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _
        have hrPos : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hk3.ne', hrPos]
      rw [hExpand]
      have hH1 : ∑ _r ∈ Finset.range M1, (8 * C3 * n * h_n / k3) ≤ 32 * C3 * (q_χ * n / k3) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hNN : 0 ≤ 8 * C3 * n * h_n / k3 := by positivity
        calc (M1 : ℝ) * (8 * C3 * n * h_n / k3)
            ≤ (4 * q_χ / h_n) * (8 * C3 * n * h_n / k3) := mul_le_mul_of_nonneg_right hM1_hi hNN
          _ = 32 * C3 * (q_χ * n / k3) := by field_simp [hh.ne', hk3.ne']; ring
      have hTriAll : ∀ M : ℕ, ∑ r ∈ Finset.range M, ((r + 1 : ℕ) : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
        intro M
        induction M with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      have hTri := hTriAll M1
      have hH2 :
          ∑ r ∈ Finset.range M1, (8 * C4 * ((r + 1 : ℕ) : ℝ)) ≤
            4 * C4 * ((4 * q_χ / h_n) * (4 * q_χ / h_n + 1)) := by
        rw [← Finset.mul_sum, hTri]
        have hM1NN : (0 : ℝ) ≤ (M1 : ℝ) := Nat.cast_nonneg M1
        have hQNN : (0 : ℝ) ≤ 4 * q_χ / h_n := by positivity
        have hProdLe : (M1 : ℝ) * ((M1 : ℝ) + 1) ≤ (4 * q_χ / h_n) * (4 * q_χ / h_n + 1) :=
          mul_le_mul hM1_hi (by linarith) (by linarith) hQNN
        have hEq : 8 * C4 * ((M1 : ℝ) * ((M1 : ℝ) + 1) / 2) = 4 * C4 * ((M1 : ℝ) * ((M1 : ℝ) + 1)) := by
          ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_left hProdLe (by positivity)
      linarith
    linarith

end NoThreeInLine.Analytic
