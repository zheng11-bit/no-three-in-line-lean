import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Analytic.TwoStepKernel
import NoThreeInLine.Analytic.PathArithSmooth

/-!
# Complete Two-Step Modulated Kernel Fourier Estimates & Lemma 3.8(i) (`PathArithSmoothKernel`)

Formalizes ALL FIVE analytic estimates **(a)–(e)** from the proof of **Lemma 3.8(i)–(ii)** in
Section 3.4 of the manuscript for general ray-constant unit-modulus modulated kernels
`K_0^φ(w) = K_0(w) * φ(primVec w)` (`‖φ e‖ ≤ 1`), with **ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **1D Distance-to-Integer, Dirichlet Kernel & Vaughan's Spacing Lemma**:
   - `distToInt`, `norm_geom_sum_exp_le`, `harmonic_sum_le`, `vaughan_spacing_sum_le`,
     `linear_step_sum_le`;
2. **Modulated Kernel Estimates (a)–(e)**:
   - **(a)** `L^∞` bounds for `K̂_≤^φ`, `K̂_>^φ`, `B̂_≤^φ`;
   - **(b)** `L²` Parseval bound for `B_≤^φ` and `L^∞` bound for `K̂_{>,∥}^{(2),φ}`;
   - **(c)** Exact steep `L⁴` Parseval bound (`∑_{d ≤ N} τ(d)² / d² ≤ 16`, `(K_> * K_>)(w)` bound,
     `N⁻² ∑_ξ ‖K̂_>^φ(ξ)‖⁴ ≤ C * δ⁴ * n⁶ * (ln n)⁴`);
   - **(d)** Major-arc decay `|K̂_≤^φ(ξ)| ≤ O((ln(2 + ‖β‖_∞) / (q * max 1 ‖β‖_∞)) n² ln n + q n^{2 - δ})`;
   - **(e)** Minor-arc power saving `|K̂_≤^φ(ξ)| ≤ O(n^{-δ / 20} n² ln n)`;
3. **Master Closure (`k ≥ 4`) & Lemma 3.8(i) + Fixed-Frequency Shifted 9-Block Smoothness**:
   - `iterConv_K2_O1_bound` (`r ≥ 8`, Lemma 3.8(i)) and
   - `shifted_nine_block_mod_D0_diff_le` (the core harmonic-analysis engine of Lemma 3.8(ii))!
-/

namespace NoThreeInLine.Analytic

open scoped BigOperators
open Classical NoThreeInLine.Geometry

/-! ### 1. Distance to Nearest Integer, 1D Geometric Sums & Vaughan's Spacing Lemma -/

/-- Distance `‖x‖_{ℝ/ℤ} = min({x}, 1 - {x}) ∈ [0, 1/2]` to the nearest integer. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x :=
  le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])

lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  unfold distToInt
  rcases le_total (Int.fract x) (1 / 2) with h | h
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

lemma distToInt_add_int (x : ℝ) (m : ℤ) : distToInt (x + (m : ℝ)) = distToInt x := by
  unfold distToInt; rw [Int.fract_add_intCast]

lemma distToInt_sub_int (x : ℝ) (m : ℤ) : distToInt (x - (m : ℝ)) = distToInt x := by
  unfold distToInt; rw [Int.fract_sub_intCast]

lemma distToInt_le_abs (x : ℝ) : distToInt x ≤ |x| := by
  by_cases hHalf : |x| ≤ 1 / 2
  · rcases le_or_gt 0 x with hx | hx
    · have hLt1 : x < 1 := by linarith [abs_of_nonneg hx]
      have hFr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx, hLt1⟩
      unfold distToInt; rw [hFr]; exact le_trans (min_le_left _ _) (le_abs_self x)
    · have hGe : -1 ≤ x := by linarith [abs_of_neg hx]
      have hFr : Int.fract x = x + 1 := by
        rw [← Int.fract_add_intCast x 1]
        exact Int.fract_eq_self.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      unfold distToInt; rw [hFr]
      exact le_trans (min_le_right _ _) (by linarith [abs_of_neg hx])
  · exact le_trans (distToInt_le_half x) (by linarith)

lemma distToInt_eq_abs_sub_round (x : ℝ) :
    ∃ m : ℤ, distToInt x = |x - (m : ℝ)| := by
  unfold distToInt
  rcases le_total (Int.fract x) (1 - Int.fract x) with h | h
  · rw [min_eq_left h]
    refine ⟨⌊x⌋, ?_⟩
    have h0 : 0 ≤ x - (⌊x⌋ : ℝ) := Int.fract_nonneg x
    rw [Int.fract, abs_of_nonneg h0]
  · rw [min_eq_right h]
    refine ⟨⌊x⌋ + 1, ?_⟩
    have hNeg : x - ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ 0 := by
      push_cast; linarith [Int.lt_floor_add_one x]
    rw [abs_of_nonpos hNeg, Int.fract]; push_cast; ring

lemma distToInt_le_abs_sub_int (x : ℝ) (m : ℤ) : distToInt x ≤ |x - (m : ℝ)| := by
  rw [← distToInt_sub_int x m]; exact distToInt_le_abs _

lemma distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  obtain ⟨m, hm⟩ := distToInt_eq_abs_sub_round x
  obtain ⟨k, hk⟩ := distToInt_eq_abs_sub_round (-x)
  apply le_antisymm
  · calc distToInt (-x) ≤ |-x - ((-m : ℤ) : ℝ)| := distToInt_le_abs_sub_int (-x) (-m)
      _ = |-(x - (m : ℝ))| := by push_cast; ring_nf
      _ = |x - (m : ℝ)| := abs_neg _
      _ = distToInt x := hm.symm
  · calc distToInt x ≤ |x - ((-k : ℤ) : ℝ)| := distToInt_le_abs_sub_int x (-k)
      _ = |-(-x - (k : ℝ))| := by push_cast; ring_nf
      _ = |-x - (k : ℝ)| := abs_neg _
      _ = distToInt (-x) := hk.symm

lemma distToInt_add_le (x y : ℝ) : distToInt (x + y) ≤ distToInt x + distToInt y := by
  obtain ⟨mx, hmx⟩ := distToInt_eq_abs_sub_round x
  obtain ⟨my, hmy⟩ := distToInt_eq_abs_sub_round y
  calc distToInt (x + y) ≤ |(x + y) - ((mx + my : ℤ) : ℝ)| := distToInt_le_abs_sub_int (x + y) (mx + my)
    _ = |(x - (mx : ℝ)) + (y - (my : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (mx : ℝ)| + |y - (my : ℝ)| := abs_add_le _ _
    _ = distToInt x + distToInt y := by rw [hmx, hmy]

lemma distToInt_sub_ge (x y : ℝ) : distToInt x - distToInt y ≤ distToInt (x + y) := by
  have h := distToInt_add_le (x + y) (-y)
  rw [add_neg_cancel_right, distToInt_neg] at h
  linarith

lemma distToInt_eq_zero_iff (x : ℝ) : distToInt x = 0 ↔ ∃ m : ℤ, x = (m : ℝ) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := distToInt_eq_abs_sub_round x
    rw [h] at hm
    have h0 : x - (m : ℝ) = 0 := abs_eq_zero.mp hm.symm
    exact ⟨m, by linarith⟩
  · rintro ⟨m, rfl⟩
    have h := distToInt_le_abs_sub_int (m : ℝ) m
    rw [sub_self, abs_zero] at h
    exact le_antisymm h (distToInt_nonneg _)

/-- Elementary Jordan inequality `2 * t ≤ sin (π * t)` for `t ∈ [0, 1/2]`. -/
lemma two_mul_le_sin_pi_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    2 * t ≤ Real.sin (Real.pi * t) := by
  have h1 := Real.mul_le_sin (x := Real.pi * t) (by positivity) (by nlinarith [Real.pi_pos])
  have hEq : (2 / Real.pi) * (Real.pi * t) = 2 * t := by field_simp [Real.pi_ne_zero]
  linarith

/-- Lower bound `4 * ‖x‖_{ℝ/ℤ} ≤ ‖exp(2 π i x) - 1‖`! -/
lemma four_distToInt_le_norm_exp_sub_one (x : ℝ) :
    4 * distToInt x ≤ ‖Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) - 1‖ := by
  obtain ⟨m, hm⟩ := distToInt_eq_abs_sub_round x
  set y : ℝ := x - (m : ℝ)
  have hyAbs : |y| = distToInt x := hm.symm
  have hExpEq : Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * y : ℝ) * Complex.I) := by
    have hSplit : ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I + (m : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp [y]; push_cast; ring
    rw [hSplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hExpEq]
  have hFactor : Complex.exp ((2 * Real.pi * y : ℝ) * Complex.I) - 1 =
      Complex.exp ((Real.pi * y : ℝ) * Complex.I) *
        (Complex.exp ((Real.pi * y : ℝ) * Complex.I) - Complex.exp ((-(Real.pi * y) : ℝ) * Complex.I)) := by
    symm
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    · push_cast; ring
    · have h0 : ((Real.pi * y : ℝ) : ℂ) * Complex.I + ((-(Real.pi * y) : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero]
  rw [hFactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hSin : Complex.exp ((Real.pi * y : ℝ) * Complex.I) - Complex.exp ((-(Real.pi * y) : ℝ) * Complex.I) =
      ((2 * Real.sin (Real.pi * y) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hSin, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hSinAbs : |Real.sin (Real.pi * y)| = Real.sin (Real.pi * |y|) := by
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by have := distToInt_le_half x; rw [← hyAbs, abs_of_nonneg hy] at this; nlinarith [Real.pi_pos])
    · have hNegPos : 0 ≤ -y := by linarith
      have hNegLe : -y ≤ 1 / 2 := by rw [← abs_of_neg hy, hyAbs]; exact distToInt_le_half x
      have hSinPos : 0 ≤ Real.sin (Real.pi * (-y)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      rw [show Real.pi * (-y) = -(Real.pi * y) by ring, Real.sin_neg] at hSinPos
      rw [abs_of_neg hy, show Real.pi * (-y) = -(Real.pi * y) by ring, Real.sin_neg, abs_of_nonpos (by linarith)]
  rw [hSinAbs, hyAbs]
  linarith [two_mul_le_sin_pi_mul (distToInt_nonneg x) (distToInt_le_half x)]

/-- **1D Dirichlet Kernel Bound**:
    For every `G : ℕ` and `α : ℝ`, `‖∑_{g=1}^G e(g α)‖ ≤ G`, and whenever `distToInt α > 0`,
    `‖∑_{g=1}^G e(g α)‖ ≤ 1 / (2 * distToInt α)`! -/
theorem norm_geom_sum_exp_le (G : ℕ) (α : ℝ) :
    ‖∑ g ∈ Finset.Icc 1 G, Complex.exp ((2 * Real.pi * ((g : ℝ) * α) : ℝ) * Complex.I)‖ ≤ (G : ℝ) ∧
    (0 < distToInt α →
      ‖∑ g ∈ Finset.Icc 1 G, Complex.exp ((2 * Real.pi * ((g : ℝ) * α) : ℝ) * Complex.I)‖ ≤
        1 / (2 * distToInt α)) := by
  set ζ : ℂ := Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I)
  have hζNorm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hPow : ∀ g : ℕ, Complex.exp ((2 * Real.pi * ((g : ℝ) * α) : ℝ) * Complex.I) = ζ ^ g := fun g => by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hPow]
  constructor
  · calc ‖∑ g ∈ Finset.Icc 1 G, ζ ^ g‖
        ≤ ∑ g ∈ Finset.Icc 1 G, ‖ζ ^ g‖ := norm_sum_le _ _
      _ = ∑ _g ∈ Finset.Icc 1 G, (1 : ℝ) := Finset.sum_congr rfl fun g _ => by rw [norm_pow, hζNorm, one_pow]
      _ = (G : ℝ) := by simp
  · intro hDistPos
    have hDenGe : 4 * distToInt α ≤ ‖ζ - 1‖ := four_distToInt_le_norm_exp_sub_one α
    have hDenPos : 0 < ‖ζ - 1‖ := lt_of_lt_of_le (by positivity) hDenGe
    have hSumEq : (∑ g ∈ Finset.Icc 1 G, ζ ^ g) = ζ * ∑ k ∈ Finset.range G, ζ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun g _ => g - 1) ?_ ?_ ?_ ?_
      · intro g hg; rcases Finset.mem_Icc.mp hg with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
      · intro g₁ hg₁ g₂ hg₂ hEq
        rcases Finset.mem_Icc.mp hg₁ with ⟨h1, _⟩; rcases Finset.mem_Icc.mp hg₂ with ⟨h2, _⟩; omega
      · intro k hk; refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
      · intro g hg; rcases Finset.mem_Icc.mp hg with ⟨h1, _⟩
        rw [← pow_succ', Nat.sub_add_cancel h1]
    have hGeom : (∑ g ∈ Finset.Icc 1 G, ζ ^ g) * (ζ - 1) = ζ * (ζ ^ G - 1) := by
      rw [hSumEq, mul_assoc, geom_sum_mul]
    have hNormMul : ‖∑ g ∈ Finset.Icc 1 G, ζ ^ g‖ * ‖ζ - 1‖ ≤ 2 := by
      rw [← norm_mul, hGeom, norm_mul, hζNorm, one_mul]
      calc ‖ζ ^ G - 1‖ ≤ ‖ζ ^ G‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, hζNorm, one_pow, norm_one]
        _ = 2 := by norm_num
    calc ‖∑ g ∈ Finset.Icc 1 G, ζ ^ g‖
        ≤ 2 / ‖ζ - 1‖ := (le_div_iff₀ hDenPos).mpr hNormMul
      _ ≤ 2 / (4 * distToInt α) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hDenGe
      _ = 1 / (2 * distToInt α) := by ring

/-- Safe truncated Dirichlet kernel majorant `dirKernCap H α := min H (1 / (2 ‖α‖))` (or `H` if `‖α‖ = 0`). -/
noncomputable def dirKernCap (H α : ℝ) : ℝ :=
  if distToInt α = 0 then H else min H (1 / (2 * distToInt α))

lemma dirKernCap_nonneg {H : ℝ} (hH : 0 ≤ H) (α : ℝ) : 0 ≤ dirKernCap H α := by
  unfold dirKernCap; split_ifs with h0
  · exact hH
  · exact le_min hH (div_nonneg zero_le_one (mul_nonneg zero_le_two (distToInt_nonneg α)))

lemma dirKernCap_le_H {H : ℝ} (α : ℝ) : dirKernCap H α ≤ H := by
  unfold dirKernCap; split_ifs; exact le_rfl; exact min_le_left _ _

lemma norm_geom_sum_exp_le_dirKernCap (G : ℕ) (α : ℝ) :
    ‖∑ g ∈ Finset.Icc 1 G, Complex.exp ((2 * Real.pi * ((g : ℝ) * α) : ℝ) * Complex.I)‖ ≤
      dirKernCap (G : ℝ) α := by
  unfold dirKernCap
  rcases norm_geom_sum_exp_le G α with ⟨h1, h2⟩
  split_ifs with h0
  · exact h1
  · exact le_min h1 (h2 (lt_of_le_of_ne (distToInt_nonneg α) (Ne.symm h0)))

/-- Elementary harmonic bound `∑_{k=1}^M (1 / k) ≤ 1 + ln M` for all `M ≥ 1`! -/
lemma harmonic_sum_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1 : 1 ≤ m := by omega
      have hIns : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIns, Finset.sum_insert (by simp)]
      have hStep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hm1Pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hm1Pos.ne' hmPos.ne']
        have h1 : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hm1Pos.ne']; ring
        have hExp := Real.add_one_le_exp (-((1 : ℝ) / ((m + 1 : ℕ) : ℝ)))
        have hLe : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) := by linarith
        have hInv : Real.exp ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
          rw [Real.exp_neg] at hLe
          have h1' := inv_anti₀ (div_pos hmPos hm1Pos) hLe
          rw [inv_inv, inv_div] at h1'; exact h1'
        have hLog := Real.log_le_log (Real.exp_pos _) hInv
        rwa [Real.log_exp] at hLog
      linarith [ih hm1]

/-- **Vaughan's Spacing Lemma (1D Dirichlet Kernel Sum over an Interval)**:
    If `|α - a / q| ≤ 1 / q²` with `1 ≤ q` and `gcd(|a|, q) = 1`, then for EVERY interval
    `Finset.Icc A B`, `θ : ℝ`, and `H ≥ 0`:
    `∑ x ∈ Icc A B, dirKernCap H (α * x + θ) ≤ ((Icc A B).card / q + 1) * (5 * H + q * (1 + ln q))`! -/
theorem vaughan_spacing_sum_le {α θ H : ℝ} {a : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hCop : Nat.Coprime a.natAbs q) (hH : 0 ≤ H)
    (hApprox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2))
    (A B : ℤ) :
    ∑ x ∈ Finset.Icc A B, dirKernCap H (α * (x : ℝ) + θ) ≤
      (((Finset.Icc A B).card : ℝ) / (q : ℝ) + 1) * (5 * H + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  -- First prove the bound on ANY single length-`q` block `{x₀ + j | j ∈ range q}`:
  have hBlock : ∀ x₀ : ℤ,
      ∑ j ∈ Finset.range q, dirKernCap H (α * ((x₀ + (j : ℤ) : ℤ) : ℝ) + θ) ≤
        5 * H + (q : ℝ) * (1 + Real.log (q : ℝ)) := fun x₀ => by
    set γ : ℝ := α - (a : ℝ) / (q : ℝ)
    set θ₀ : ℝ := Int.fract (α * (x₀ : ℝ) + θ)
    have hθ0 : 0 ≤ θ₀ ∧ θ₀ < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    set m₀ : ℕ := Nat.floor ((q : ℝ) * θ₀)
    have hm0Lt : m₀ < q := (Nat.floor_lt (by positivity)).mpr (by nlinarith)
    set δ₀ : ℝ := θ₀ - (m₀ : ℝ) / (q : ℝ)
    have hδ0 : 0 ≤ δ₀ ∧ δ₀ < 1 / (q : ℝ) := by
      have h1 : (m₀ : ℝ) ≤ (q : ℝ) * θ₀ := Nat.floor_le (by positivity)
      have h2 : (q : ℝ) * θ₀ < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      dsimp only [δ₀]; constructor
      · rw [sub_nonneg, div_le_iff₀ hqPos]; linarith
      · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hqPos]; linarith
    -- Bijection `j ↦ ((m₀ + a * j) mod q).toNat : Finset.range q → Finset.range q`:
    let rMap : ℕ → ℕ := fun j => Int.toNat (((m₀ : ℤ) + a * (j : ℤ)) % (q : ℤ))
    have hRMapMem : ∀ j ∈ Finset.range q, rMap j ∈ Finset.range q := fun j _ => by
      dsimp only [rMap]; refine Finset.mem_range.mpr ?_
      have hModPos : 0 ≤ ((m₀ : ℤ) + a * (j : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by omega)
      have hModLt : ((m₀ : ℤ) + a * (j : ℤ)) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega
    have hRMapInj : Set.InjOn rMap (Finset.range q) := by
      intro j₁ hj₁ j₂ hj₂ hEq
      have hLt1 : j₁ < q := Finset.mem_range.mp hj₁
      have hLt2 : j₂ < q := Finset.mem_range.mp hj₂
      have hModEq : ((m₀ : ℤ) + a * (j₁ : ℤ)) % (q : ℤ) = ((m₀ : ℤ) + a * (j₂ : ℤ)) % (q : ℤ) := by
        have h1 : 0 ≤ ((m₀ : ℤ) + a * (j₁ : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by omega)
        have h2 : 0 ≤ ((m₀ : ℤ) + a * (j₂ : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by omega)
        dsimp only [rMap] at hEq; omega
      have hDiv : (q : ℤ) ∣ a * ((j₁ : ℤ) - (j₂ : ℤ)) := by
        have h1 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hModEq
        have hSub : ((m₀ : ℤ) + a * (j₁ : ℤ)) - ((m₀ : ℤ) + a * (j₂ : ℤ)) = a * ((j₁ : ℤ) - (j₂ : ℤ)) := by ring
        rw [hSub] at h1; exact Int.dvd_of_emod_eq_zero h1
      have hCopZ : IsCoprime (q : ℤ) a := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        simpa [Int.gcd] using hCop.symm
      have hDivDiff : (q : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) := hCopZ.dvd_of_dvd_mul_left hDiv
      rcases hDivDiff with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : k ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ k := by omega
          nlinarith
      rw [hk0, mul_zero] at hk; omega
    -- Bound each term using `t = rMap j`:
    have hPerJ : ∀ j ∈ Finset.range q,
        dirKernCap H (α * ((x₀ + (j : ℤ) : ℤ) : ℝ) + θ) ≤
        let d := min (rMap j) (q - rMap j)
        if d ≤ 2 then H else (q : ℝ) / (2 * ((d - 2 : ℕ) : ℝ)) := fun j hj => by
      have hjLt : j < q := Finset.mem_range.mp hj
      dsimp only
      split_ifs with hd2
      · exact dirKernCap_le_H _
      · push Not at hd2
        set t : ℕ := rMap j
        set d : ℕ := min t (q - t)
        have htLt : t < q := Finset.mem_range.mp (hRMapMem j hj)
        have hDistMain : distToInt ((t : ℝ) / (q : ℝ)) = (d : ℝ) / (q : ℝ) := by
          have h0 : 0 ≤ (t : ℝ) / (q : ℝ) := by positivity
          have h1 : (t : ℝ) / (q : ℝ) < 1 := (div_lt_one hqPos).mpr (by exact_mod_cast htLt)
          unfold distToInt; rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]
          have hSub : 1 - (t : ℝ) / (q : ℝ) = ((q - t : ℕ) : ℝ) / (q : ℝ) := by
            rw [Nat.cast_sub htLt.le]; field_simp [hqPos.ne']
          rw [hSub]
          dsimp [d]; rcases le_total t (q - t) with hle | hle
          · rw [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hle) hqPos.le)]
          · rw [min_eq_right hle, min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast hle) hqPos.le)]
        have hShiftEq : ∃ kInt : ℤ, α * ((x₀ + (j : ℤ) : ℤ) : ℝ) + θ =
            (t : ℝ) / (q : ℝ) + (δ₀ + γ * (j : ℝ)) + (kInt : ℝ) := by
          have hModNonneg : 0 ≤ ((m₀ : ℤ) + a * (j : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by omega)
          have hTInt : (t : ℤ) = ((m₀ : ℤ) + a * (j : ℤ)) % (q : ℤ) := Int.toNat_of_nonneg hModNonneg
          set qDiv : ℤ := ((m₀ : ℤ) + a * (j : ℤ)) / (q : ℤ)
          have hDivMod : (m₀ : ℤ) + a * (j : ℤ) = (q : ℤ) * qDiv + (t : ℤ) := by
            rw [hTInt]; exact (Int.mul_ediv_add_emod _ _).symm
          set fl₀ : ℤ := ⌊α * (x₀ : ℝ) + θ⌋
          refine ⟨fl₀ + qDiv, ?_⟩
          have hFracEq : α * (x₀ : ℝ) + θ = θ₀ + (fl₀ : ℝ) := by
            dsimp [θ₀, fl₀]; rw [Int.fract]; ring
          have hRDiv : ((m₀ : ℝ) + (a : ℝ) * (j : ℝ)) / (q : ℝ) = (qDiv : ℝ) + (t : ℝ) / (q : ℝ) := by
            have hCast : (m₀ : ℝ) + (a : ℝ) * (j : ℝ) = (q : ℝ) * (qDiv : ℝ) + (t : ℝ) := by exact_mod_cast hDivMod
            rw [hCast]; field_simp [hqPos.ne']
          push_cast; dsimp only [γ, δ₀]
          calc α * ((x₀ : ℝ) + (j : ℝ)) + θ
              = (α * (x₀ : ℝ) + θ) + ((a : ℝ) / (q : ℝ) + (α - (a : ℝ) / (q : ℝ))) * (j : ℝ) := by ring
            _ = (θ₀ + (fl₀ : ℝ)) + ((a : ℝ) * (j : ℝ)) / (q : ℝ) + (α - (a : ℝ) / (q : ℝ)) * (j : ℝ) := by
                rw [hFracEq]; ring
            _ = ((m₀ : ℝ) + (a : ℝ) * (j : ℝ)) / (q : ℝ) + (θ₀ - (m₀ : ℝ) / (q : ℝ)) +
                  (α - (a : ℝ) / (q : ℝ)) * (j : ℝ) + (fl₀ : ℝ) := by ring
            _ = _ := by rw [hRDiv]; ring
        rcases hShiftEq with ⟨kInt, hkInt⟩
        have hErrLe : distToInt (δ₀ + γ * (j : ℝ)) ≤ 2 / (q : ℝ) := by
          calc distToInt (δ₀ + γ * (j : ℝ)) ≤ |δ₀ + γ * (j : ℝ)| := distToInt_le_abs _
            _ ≤ |δ₀| + |γ * (j : ℝ)| := abs_add_le _ _
            _ = δ₀ + |γ| * (j : ℝ) := by rw [abs_of_nonneg hδ0.1, abs_mul, Nat.abs_cast]
            _ ≤ 1 / (q : ℝ) + (1 / ((q : ℝ) ^ 2)) * (q : ℝ) := by
                have hJLe : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast hjLt.le
                have h1 : |γ| * (j : ℝ) ≤ (1 / ((q : ℝ) ^ 2)) * (q : ℝ) :=
                  mul_le_mul hApprox hJLe (Nat.cast_nonneg j) (by positivity)
                linarith [hδ0.2]
            _ = 2 / (q : ℝ) := by field_simp [hqPos.ne']; ring
        have hDistGe : ((d - 2 : ℕ) : ℝ) / (q : ℝ) ≤ distToInt (α * ((x₀ + (j : ℤ) : ℤ) : ℝ) + θ) := by
          rw [hkInt, distToInt_add_int]
          have hTri := distToInt_sub_ge ((t : ℝ) / (q : ℝ)) (δ₀ + γ * (j : ℝ))
          rw [hDistMain] at hTri
          have hSub : ((d - 2 : ℕ) : ℝ) / (q : ℝ) = (d : ℝ) / (q : ℝ) - 2 / (q : ℝ) := by
            rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat, sub_div]
          linarith
        have hd2Pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hDistPos : 0 < distToInt (α * ((x₀ + (j : ℤ) : ℤ) : ℝ) + θ) :=
          lt_of_lt_of_le (div_pos hd2Pos hqPos) hDistGe
        unfold dirKernCap; simp only [hDistPos.ne', ↓reduceIte]
        refine le_trans (min_le_right _ _) ?_
        calc 1 / (2 * distToInt (α * ((x₀ + (j : ℤ) : ℤ) : ℝ) + θ))
            ≤ 1 / (2 * (((d - 2 : ℕ) : ℝ) / (q : ℝ))) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hDistGe zero_le_two)
          _ = (q : ℝ) / (2 * ((d - 2 : ℕ) : ℝ)) := by field_simp [hqPos.ne', hd2Pos.ne']
    -- Push sum forward along bijection `rMap` onto `Finset.range q`:
    have hBijSum : (∑ j ∈ Finset.range q,
          let d := min (rMap j) (q - rMap j)
          if d ≤ 2 then H else (q : ℝ) / (2 * ((d - 2 : ℕ) : ℝ))) =
        ∑ t ∈ Finset.range q,
          let d := min t (q - t)
          if d ≤ 2 then H else (q : ℝ) / (2 * ((d - 2 : ℕ) : ℝ)) := by
      have hImgEq : (Finset.range q).image rMap = Finset.range q :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hRMapMem)
          (by rw [Finset.card_image_of_injOn hRMapInj])
      conv_rhs => rw [← hImgEq]
      exact (Finset.sum_image (f := fun t => let d := min t (q - t); if d ≤ 2 then H else (q : ℝ) / (2 * ((d - 2 : ℕ) : ℝ)))
        (fun a ha b hb h => hRMapInj ha hb h)).symm
    have hSmallCard : ((Finset.range q).filter fun t => min t (q - t) ≤ 2).card ≤ 5 := by
      have hSub : (Finset.range q).filter (fun t => min t (q - t) ≤ 2) ⊆
          ({0, 1, 2, q - 2, q - 1} : Finset ℕ) := by
        intro t ht
        have htLt : t < q := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
        have hMin : min t (q - t) ≤ 2 := (Finset.mem_filter.mp ht).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases le_total t (q - t) with hle | hle
        · rw [min_eq_left hle] at hMin; omega
        · rw [min_eq_right hle] at hMin; omega
      exact le_trans (Finset.card_le_card hSub) (by
        calc ({0, 1, 2, q - 2, q - 1} : Finset ℕ).card ≤ 1 + ({1, 2, q - 2, q - 1} : Finset ℕ).card := by
              linarith [Finset.card_insert_le 0 ({1, 2, q - 2, q - 1} : Finset ℕ)]
          _ ≤ 2 + ({2, q - 2, q - 1} : Finset ℕ).card := by
              linarith [Finset.card_insert_le 1 ({2, q - 2, q - 1} : Finset ℕ)]
          _ ≤ 3 + ({q - 2, q - 1} : Finset ℕ).card := by
              linarith [Finset.card_insert_le 2 ({q - 2, q - 1} : Finset ℕ)]
          _ ≤ 4 + ({q - 1} : Finset ℕ).card := by
              linarith [Finset.card_insert_le (q - 2) ({q - 1} : Finset ℕ)]
          _ = 5 := by simp)
    have hLargeSum : (∑ t ∈ (Finset.range q).filter (fun t => ¬ (min t (q - t) ≤ 2)),
          (q : ℝ) / (2 * ((min t (q - t) - 2 : ℕ) : ℝ))) ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by
      -- Split into `t ≤ q - t` (`t ∈ Icc 3 q`) and `q - t < t` (`q - t ∈ Icc 3 q`), each bounded by `(q/2) * ∑_{k=1}^q (1/k)`:
      set S_L := ((Finset.range q).filter (fun t => ¬ (min t (q - t) ≤ 2))).filter fun t => t ≤ q - t
      set S_R := ((Finset.range q).filter (fun t => ¬ (min t (q - t) ≤ 2))).filter fun t => ¬ (t ≤ q - t)
      have hPart : (Finset.range q).filter (fun t => ¬ (min t (q - t) ≤ 2)) = S_L ∪ S_R := by
        ext t; simp only [S_L, S_R, Finset.mem_union, Finset.mem_filter]; tauto
      have hDisj : Disjoint S_L S_R := Finset.disjoint_left.mpr fun t h1 h2 =>
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hPart, Finset.sum_union hDisj]
      have hSL : (∑ t ∈ S_L, (q : ℝ) / (2 * ((min t (q - t) - 2 : ℕ) : ℝ))) ≤
          ((q : ℝ) / 2) * ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) := by
        have hEq1 : (∑ t ∈ S_L, (q : ℝ) / (2 * ((min t (q - t) - 2 : ℕ) : ℝ))) =
            ((q : ℝ) / 2) * ∑ t ∈ S_L, (1 : ℝ) / ((t - 2 : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht => ?_
          rw [min_eq_left (Finset.mem_filter.mp ht).2]; ring
        rw [hEq1]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hInj : Set.InjOn (fun t : ℕ => t - 2) S_L := fun t₁ ht₁ t₂ ht₂ hEq => by
          dsimp only at hEq
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
          rw [min_eq_left (Finset.mem_filter.mp ht₁).2] at h1
          rw [min_eq_left (Finset.mem_filter.mp ht₂).2] at h2
          omega
        have hSub : S_L.image (fun t => t - 2) ⊆ Finset.Icc 1 q := fun k hk => by
          rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
          have htLt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
          rw [min_eq_left (Finset.mem_filter.mp ht).2] at h1
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) (fun a ha b hb h => hInj ha hb h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      have hSR : (∑ t ∈ S_R, (q : ℝ) / (2 * ((min t (q - t) - 2 : ℕ) : ℝ))) ≤
          ((q : ℝ) / 2) * ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) := by
        have hEq1 : (∑ t ∈ S_R, (q : ℝ) / (2 * ((min t (q - t) - 2 : ℕ) : ℝ))) =
            ((q : ℝ) / 2) * ∑ t ∈ S_R, (1 : ℝ) / ((q - t - 2 : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht => ?_
          rw [min_eq_right (le_of_not_ge (Finset.mem_filter.mp ht).2)]; ring
        rw [hEq1]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hInj : Set.InjOn (fun t : ℕ => q - t - 2) S_R := fun t₁ ht₁ t₂ ht₂ hEq => by
          dsimp only at hEq
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
          rw [min_eq_right (le_of_not_ge (Finset.mem_filter.mp ht₁).2)] at h1
          rw [min_eq_right (le_of_not_ge (Finset.mem_filter.mp ht₂).2)] at h2
          omega
        have hSub : S_R.image (fun t => q - t - 2) ⊆ Finset.Icc 1 q := fun k hk => by
          rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
          rw [min_eq_right (le_of_not_ge (Finset.mem_filter.mp ht).2)] at h1
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) (fun a ha b hb h => hInj ha hb h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      have hHarm := harmonic_sum_le hq
      nlinarith
    calc ∑ j ∈ Finset.range q, dirKernCap H (α * ((x₀ + (j : ℤ) : ℤ) : ℝ) + θ)
        ≤ ∑ j ∈ Finset.range q, (let d := min (rMap j) (q - rMap j); if d ≤ 2 then H else (q : ℝ) / (2 * ((d - 2 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hPerJ
      _ = ∑ t ∈ Finset.range q, (let d := min t (q - t); if d ≤ 2 then H else (q : ℝ) / (2 * ((d - 2 : ℕ) : ℝ))) := hBijSum
      _ = (∑ _t ∈ (Finset.range q).filter (fun t => min t (q - t) ≤ 2), H) +
          (∑ t ∈ (Finset.range q).filter (fun t => ¬ (min t (q - t) ≤ 2)), (q : ℝ) / (2 * ((min t (q - t) - 2 : ℕ) : ℝ))) := by
          rw [Finset.sum_ite]
      _ ≤ 5 * H + (q : ℝ) * (1 + Real.log (q : ℝ)) := by
          have hS : (∑ _t ∈ (Finset.range q).filter (fun t => min t (q - t) ≤ 2), H) ≤ 5 * H := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSmallCard) hH
          linarith
  -- Cover `Finset.Icc A B` by `K := (Finset.Icc A B).card / q + 1` contiguous length-`q` blocks:
  set K : ℕ := (Finset.Icc A B).card / q + 1
  have hSub : Finset.Icc A B ⊆ (Finset.range K).biUnion fun b =>
      (Finset.range q).image fun j : ℕ => A + (b : ℤ) * (q : ℤ) + (j : ℤ) := by
    intro x hx
    rcases Finset.mem_Icc.mp hx with ⟨hAx, hxB⟩
    set d : ℕ := (x - A).toNat
    have hdLt : d < (Finset.Icc A B).card := by
      rw [Int.card_Icc]; omega
    have hbLt : d / q < K := by
      dsimp only [K]; exact Nat.lt_succ_of_le (Nat.div_le_div_right hdLt.le)
    refine Finset.mem_biUnion.mpr ⟨d / q, Finset.mem_range.mpr hbLt,
      Finset.mem_image.mpr ⟨d % q, Finset.mem_range.mpr (Nat.mod_lt d hq), ?_⟩⟩
    have hDivMod : d / q * q + d % q = d := by rw [mul_comm]; exact Nat.div_add_mod d q
    have hCast : ((d / q : ℕ) : ℤ) * (q : ℤ) + ((d % q : ℕ) : ℤ) = (d : ℤ) := by exact_mod_cast hDivMod
    have hdZ : (d : ℤ) = x - A := Int.toNat_of_nonneg (by omega)
    linarith
  have hKLe : (K : ℝ) ≤ ((Finset.Icc A B).card : ℝ) / (q : ℝ) + 1 := by
    dsimp only [K]; push_cast; linarith [Nat.cast_div_le (m := (Finset.Icc A B).card) (n := q) (α := ℝ)]
  calc ∑ x ∈ Finset.Icc A B, dirKernCap H (α * (x : ℝ) + θ)
      ≤ ∑ b ∈ Finset.range K, ∑ x ∈ (Finset.range q).image (fun j : ℕ => A + (b : ℤ) * (q : ℤ) + (j : ℤ)),
          dirKernCap H (α * (x : ℝ) + θ) :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => dirKernCap_nonneg hH _))
          (Geometry.sum_biUnion_le_sum _ _ _ fun _ => dirKernCap_nonneg hH _)
    _ ≤ ∑ b ∈ Finset.range K, ∑ j ∈ Finset.range q, dirKernCap H (α * (((A + (b : ℤ) * (q : ℤ)) + (j : ℤ) : ℤ) : ℝ) + θ) :=
        Finset.sum_le_sum fun b _ => Finset.sum_image_le_of_nonneg fun _ _ => dirKernCap_nonneg hH _
    _ ≤ ∑ _b ∈ Finset.range K, (5 * H + (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        Finset.sum_le_sum fun b _ => hBlock (A + (b : ℤ) * (q : ℤ))
    _ = (K : ℝ) * (5 * H + (q : ℝ) * (1 + Real.log (q : ℝ))) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (((Finset.Icc A B).card : ℝ) / (q : ℝ) + 1) * (5 * H + (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        mul_le_mul_of_nonneg_right hKLe (by
          have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq); positivity)

/-- **1D Linear-Spacing Dirichlet Kernel Sum Bound**:
    For ANY step size `0 < |s| ≤ 1 / 4`, `H ≥ 0`, `θ : ℝ`, and `M : ℕ`:
    `∑ m ∈ range M, dirKernCap H (θ + s * m) ≤ (2 * M * |s| + 1) * (4 * H + (2 / |s|) * (1 + ln(2 / |s|)))`! -/
theorem linear_step_sum_le {s θ H : ℝ} (hsPos : 0 < |s|) (hsLe : |s| ≤ 1 / 4) (hH : 0 ≤ H) (M : ℕ) :
    ∑ m ∈ Finset.range M, dirKernCap H (θ + s * (m : ℝ)) ≤
      (2 * (M : ℝ) * |s| + 1) * (4 * H + (2 / |s|) * (1 + Real.log (2 / |s|))) := by
  set a : ℝ := |s|
  set P : ℕ := Nat.floor (1 / a)
  have hPGe4 : 4 ≤ P := (Nat.le_floor_iff (by positivity)).mpr (by rw [Nat.cast_ofNat, le_div_iff₀ hsPos]; linarith)
  have hPLe : (P : ℝ) ≤ 1 / a := Nat.floor_le (by positivity)
  have hPGe : 1 / (2 * a) ≤ (P : ℝ) := by
    have h1 : 1 / a - 1 < (P : ℝ) := Nat.sub_one_lt_floor (1 / a)
    have h2 : (1 : ℝ) ≤ 1 / (2 * a) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hEq : 1 / a = 2 * (1 / (2 * a)) := by ring
    linarith
  have hInvPos : 0 < 2 / a := by positivity
  -- Bound on ANY single period `{m₀ + j | j ∈ range P}` (total phase span `(P - 1) * a < 1`):
  have hPeriod : ∀ m₀ : ℕ,
      ∑ j ∈ Finset.range P, dirKernCap H (θ + s * ((m₀ + j : ℕ) : ℝ)) ≤
        4 * H + (2 / a) * (1 + Real.log (2 / a)) := fun m₀ => by
    -- By sign symmetry `distToInt(-x) = distToInt x`, WLOG `s > 0` (`s = a`):
    have hPosCase : ∀ (θ' : ℝ),
        ∑ j ∈ Finset.range P, dirKernCap H (θ' + a * (j : ℝ)) ≤
          4 * H + (2 / a) * (1 + Real.log (2 / a)) := fun θ' => by
      set φ : ℝ := Int.fract θ'
      have hφ : 0 ≤ φ ∧ φ < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      -- Every `φ + a * j ∈ [0, 2)`, so nearest integer is `0`, `1`, or `2`; group by `j₀ := ⌊(1 - φ)/a⌋`:
      set j₁ : ℕ := Nat.floor ((1 - φ) / a)
      have hDistJ : ∀ j ∈ Finset.range P,
          dirKernCap H (θ' + a * (j : ℝ)) ≤
          if j ≤ 1 ∨ j₁ ≤ j ∧ j ≤ j₁ + 1 then H
          else if j < j₁ then (1 / (2 * a)) * (1 / ((min (j - 1) (j₁ - j) : ℕ) : ℝ))
          else (1 / (2 * a)) * (1 / ((min (j - (j₁ + 1)) (P - j) : ℕ) : ℝ)) := fun j hj => by
        have hjLt : j < P := Finset.mem_range.mp hj
        split_ifs with hNear hLeft
        · exact dirKernCap_le_H _
        · push Not at hNear
          have hjGe2 : 2 ≤ j := by omega
          have hjLt1 : j < j₁ := hLeft
          have hVal0 : 0 ≤ φ + a * (j : ℝ) := by positivity
          have hVal1 : φ + a * (j : ℝ) ≤ 1 := by
            have h1 : (j : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hjLt1.le
            have h2 : (j₁ : ℝ) ≤ (1 - φ) / a := Nat.floor_le (div_nonneg (by linarith [hφ.2]) hsPos.le)
            have h3 : a * (j : ℝ) ≤ 1 - φ := by
              have := mul_le_mul_of_nonneg_left (le_trans h1 h2) hsPos.le
              rwa [mul_div_cancel₀ _ hsPos.ne'] at this
            linarith
          have hLower1 : ((j - 1 : ℕ) : ℝ) * a ≤ φ + a * (j : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]; nlinarith [hφ.1]
          have hLower2 : ((j₁ - j : ℕ) : ℝ) * a ≤ 1 - (φ + a * (j : ℝ)) := by
            have h1 : (1 - φ) / a - 1 < (j₁ : ℝ) := Nat.sub_one_lt_floor _
            have h2 : 1 - φ - a < a * (j₁ : ℝ) := by
              have := mul_lt_mul_of_pos_left h1 hsPos
              rwa [mul_sub, mul_div_cancel₀ _ hsPos.ne', mul_one] at this
            have hSub : ((j₁ - j : ℕ) : ℝ) = (j₁ : ℝ) - (j : ℝ) := Nat.cast_sub hjLt1.le
            -- Actually `j₁ - j ≥ 1`; wait: `(j₁ - j - 1) * a ≤ 1 - φ - j * a` if `j₁` rounded down, wait:
            -- `j₁ ≤ (1 - φ) / a` gives `j₁ * a ≤ 1 - φ`, so `(j₁ - j) * a = j₁ * a - j * a ≤ 1 - φ - j * a`!!
            have h3 : (j₁ : ℝ) * a ≤ 1 - φ := (le_div_iff₀ hsPos).mp (Nat.floor_le (div_nonneg (by linarith [hφ.2]) hsPos.le))
            rw [hSub]; nlinarith
          have hDistEq : distToInt (θ' + a * (j : ℝ)) = min (φ + a * (j : ℝ)) (1 - (φ + a * (j : ℝ))) := by
            have hEqT : θ' + a * (j : ℝ) = (φ + a * (j : ℝ)) + (⌊θ'⌋ : ℝ) := by dsimp [φ]; rw [Int.fract]; ring
            rw [hEqT, distToInt_add_int]
            by_cases hEq1 : φ + a * (j : ℝ) = 1
            · rw [hEq1, sub_self, min_eq_right zero_le_one]
              exact (distToInt_eq_zero_iff 1).mpr ⟨1, by simp⟩
            · unfold distToInt; rw [Int.fract_eq_self.mpr ⟨hVal0, lt_of_le_of_ne hVal1 hEq1⟩]
          have hMinGe : ((min (j - 1) (j₁ - j) : ℕ) : ℝ) * a ≤ distToInt (θ' + a * (j : ℝ)) := by
            rw [hDistEq]
            rcases le_total (j - 1) (j₁ - j) with hle | hle
            · rw [min_eq_left hle]; exact le_min hLower1 (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hsPos.le) hLower2)
            · rw [min_eq_right hle]; exact le_min (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hsPos.le) hLower1) hLower2
          have hmPos : (0 : ℝ) < ((min (j - 1) (j₁ - j) : ℕ) : ℝ) := Nat.cast_pos.mpr (lt_min (by omega) (by omega))
          have hDistPos : 0 < distToInt (θ' + a * (j : ℝ)) := lt_of_lt_of_le (mul_pos hmPos hsPos) hMinGe
          unfold dirKernCap; simp only [hDistPos.ne', ↓reduceIte]
          refine le_trans (min_le_right _ _) ?_
          calc 1 / (2 * distToInt (θ' + a * (j : ℝ)))
              ≤ 1 / (2 * (((min (j - 1) (j₁ - j) : ℕ) : ℝ) * a)) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hMinGe zero_le_two)
            _ = (1 / (2 * a)) * (1 / ((min (j - 1) (j₁ - j) : ℕ) : ℝ)) := by ring
        · push Not at hNear hLeft
          have hjGe : j₁ + 2 ≤ j := by omega
          have hValGe1 : 1 ≤ φ + a * (j : ℝ) := by
            have h1 : (1 - φ) / a < (j₁ : ℝ) + 1 := Nat.lt_floor_add_one _
            have h2 : 1 - φ < a * ((j₁ : ℝ) + 1) := by
              have := mul_lt_mul_of_pos_left h1 hsPos; rwa [mul_div_cancel₀ _ hsPos.ne'] at this
            have h3 : (j₁ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : j₁ + 1 ≤ j)
            nlinarith
          have hValLt2 : φ + a * (j : ℝ) < 2 := by
            have h1 : (j : ℝ) < (P : ℝ) := by exact_mod_cast hjLt
            have h2 : a * (j : ℝ) < 1 := by
              calc a * (j : ℝ) < a * (P : ℝ) := mul_lt_mul_of_pos_left h1 hsPos
                _ ≤ a * (1 / a) := mul_le_mul_of_nonneg_left hPLe hsPos.le
                _ = 1 := mul_one_div_cancel hsPos.ne'
            linarith [hφ.2]
          have hLower1 : ((j - (j₁ + 1) : ℕ) : ℝ) * a ≤ (φ + a * (j : ℝ)) - 1 := by
            have h1 : 1 - φ < a * ((j₁ : ℝ) + 1) := by
              have := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one ((1 - φ) / a)) hsPos
              rwa [mul_div_cancel₀ _ hsPos.ne'] at this
            rw [Nat.cast_sub (by omega : j₁ + 1 ≤ j), Nat.cast_add, Nat.cast_one]; nlinarith
          have hLower2 : ((P - j : ℕ) : ℝ) * a ≤ 2 - (φ + a * (j : ℝ)) := by
            have h1 : a * (P : ℝ) ≤ 1 := by
              calc a * (P : ℝ) ≤ a * (1 / a) := mul_le_mul_of_nonneg_left hPLe hsPos.le
                _ = 1 := mul_one_div_cancel hsPos.ne'
            rw [Nat.cast_sub hjLt.le]; nlinarith [hφ.2]
          have hDistEq : distToInt (θ' + a * (j : ℝ)) = min ((φ + a * (j : ℝ)) - 1) (2 - (φ + a * (j : ℝ))) := by
            have hEqT : θ' + a * (j : ℝ) = ((φ + a * (j : ℝ)) - 1) + ((⌊θ'⌋ + 1 : ℤ) : ℝ) := by
              dsimp [φ]; rw [Int.fract]; push_cast; ring
            rw [hEqT, distToInt_add_int]; unfold distToInt
            rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]; congr 1; ring
          have hMinGe : ((min (j - (j₁ + 1)) (P - j) : ℕ) : ℝ) * a ≤ distToInt (θ' + a * (j : ℝ)) := by
            rw [hDistEq]
            rcases le_total (j - (j₁ + 1)) (P - j) with hle | hle
            · rw [min_eq_left hle]; exact le_min hLower1 (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hsPos.le) hLower2)
            · rw [min_eq_right hle]; exact le_min (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hsPos.le) hLower1) hLower2
          have hmPos : (0 : ℝ) < ((min (j - (j₁ + 1)) (P - j) : ℕ) : ℝ) := Nat.cast_pos.mpr (lt_min (by omega) (by omega))
          have hDistPos : 0 < distToInt (θ' + a * (j : ℝ)) := lt_of_lt_of_le (mul_pos hmPos hsPos) hMinGe
          unfold dirKernCap; simp only [hDistPos.ne', ↓reduceIte]
          refine le_trans (min_le_right _ _) ?_
          calc 1 / (2 * distToInt (θ' + a * (j : ℝ)))
              ≤ 1 / (2 * (((min (j - (j₁ + 1)) (P - j) : ℕ) : ℝ) * a)) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hMinGe zero_le_two)
            _ = (1 / (2 * a)) * (1 / ((min (j - (j₁ + 1)) (P - j) : ℕ) : ℝ)) := by ring
      -- Bound the sum of the RHS: at most 4 near terms (`≤ 4 H`) + 4 harmonic tails (`≤ (2/a) * (1 + ln P)`):
      have hSumFour :
          ∑ j ∈ Finset.range P,
            (if j ≤ 1 ∨ j₁ ≤ j ∧ j ≤ j₁ + 1 then H
             else if j < j₁ then (1 / (2 * a)) * (1 / ((min (j - 1) (j₁ - j) : ℕ) : ℝ))
             else (1 / (2 * a)) * (1 / ((min (j - (j₁ + 1)) (P - j) : ℕ) : ℝ))) ≤
          4 * H + (2 / a) * (∑ k ∈ Finset.Icc 1 P, (1 : ℝ) / (k : ℝ)) := by
        -- Upper-bound every non-near term by sum of the 4 injective harmonic maps:
        have hPt : ∀ j ∈ Finset.range P,
            (if j ≤ 1 ∨ j₁ ≤ j ∧ j ≤ j₁ + 1 then H
             else if j < j₁ then (1 / (2 * a)) * (1 / ((min (j - 1) (j₁ - j) : ℕ) : ℝ))
             else (1 / (2 * a)) * (1 / ((min (j - (j₁ + 1)) (P - j) : ℕ) : ℝ))) ≤
            (if j ≤ 1 ∨ j₁ ≤ j ∧ j ≤ j₁ + 1 then H else 0) +
            (1 / (2 * a)) *
              ((if 2 ≤ j then (1 : ℝ) / ((j - 1 : ℕ) : ℝ) else 0) +
               (if j < j₁ then (1 : ℝ) / ((j₁ - j : ℕ) : ℝ) else 0) +
               (if j₁ + 2 ≤ j then (1 : ℝ) / ((j - (j₁ + 1) : ℕ) : ℝ) else 0) +
               (1 : ℝ) / ((P - j : ℕ) : ℝ)) := fun j hj => by
          have hjLt := Finset.mem_range.mp hj
          by_cases hNear : j ≤ 1 ∨ j₁ ≤ j ∧ j ≤ j₁ + 1
          · simp only [hNear, ↓reduceIte]
            have : (0 : ℝ) ≤ (1 / (2 * a)) * ((if 2 ≤ j then (1 : ℝ) / ((j - 1 : ℕ) : ℝ) else 0) +
                (if j < j₁ then (1 : ℝ) / ((j₁ - j : ℕ) : ℝ) else 0) +
                (if j₁ + 2 ≤ j then (1 : ℝ) / ((j - (j₁ + 1) : ℕ) : ℝ) else 0) +
                (1 : ℝ) / ((P - j : ℕ) : ℝ)) := by
              refine mul_nonneg (by positivity) (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) (by positivity)) <;>
                split_ifs <;> positivity
            linarith
          · simp only [hNear, ↓reduceIte, zero_add]
            by_cases hLeft : j < j₁
            · simp only [hLeft, ↓reduceIte]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have h2j : 2 ≤ j := by omega
              simp only [h2j, ↓reduceIte]
              have hRest0 : 0 ≤ (if j₁ + 2 ≤ j then (1 : ℝ) / ((j - (j₁ + 1) : ℕ) : ℝ) else 0) + (1 : ℝ) / ((P - j : ℕ) : ℝ) :=
                add_nonneg (by split_ifs <;> positivity) (by positivity)
              rcases le_total (j - 1) (j₁ - j) with hle | hle
              · rw [min_eq_left hle]; linarith [show (0 : ℝ) ≤ 1 / ((j₁ - j : ℕ) : ℝ) by positivity]
              · rw [min_eq_right hle]; linarith [show (0 : ℝ) ≤ 1 / ((j - 1 : ℕ) : ℝ) by positivity]
            · simp only [hLeft, ↓reduceIte]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hj2 : j₁ + 2 ≤ j := by omega
              simp only [hj2, ↓reduceIte]
              have hRest1 : 0 ≤ (if 2 ≤ j then (1 : ℝ) / ((j - 1 : ℕ) : ℝ) else 0) := by split_ifs <;> positivity
              rcases le_total (j - (j₁ + 1)) (P - j) with hle | hle
              · rw [min_eq_left hle]; linarith [show (0 : ℝ) ≤ 1 / ((P - j : ℕ) : ℝ) by positivity]
              · rw [min_eq_right hle]; linarith [show (0 : ℝ) ≤ 1 / ((j - (j₁ + 1) : ℕ) : ℝ) by positivity]
        have hNearCard : ((Finset.range P).filter fun j => j ≤ 1 ∨ j₁ ≤ j ∧ j ≤ j₁ + 1).card ≤ 4 := by
          have hSub : (Finset.range P).filter (fun j => j ≤ 1 ∨ j₁ ≤ j ∧ j ≤ j₁ + 1) ⊆
              ({0, 1, j₁, j₁ + 1} : Finset ℕ) := fun j hj => by
            have := (Finset.mem_filter.mp hj).2; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          exact le_trans (Finset.card_le_card hSub) (by
            linarith [Finset.card_insert_le 0 ({1, j₁, j₁ + 1} : Finset ℕ),
              Finset.card_insert_le 1 ({j₁, j₁ + 1} : Finset ℕ),
              Finset.card_insert_le j₁ ({j₁ + 1} : Finset ℕ),
              show ({j₁ + 1} : Finset ℕ).card = 1 by simp])
        have hNearSum : (∑ j ∈ Finset.range P, if j ≤ 1 ∨ j₁ ≤ j ∧ j ≤ j₁ + 1 then H else 0) ≤ 4 * H := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hNearCard) hH
        have hMap1 : (∑ j ∈ Finset.range P, if 2 ≤ j then (1 : ℝ) / ((j - 1 : ℕ) : ℝ) else 0) ≤
            ∑ k ∈ Finset.Icc 1 P, (1 : ℝ) / (k : ℝ) := by
          rw [← Finset.sum_filter]
          have hInj : Set.InjOn (fun j : ℕ => j - 1) ((Finset.range P).filter fun j => 2 ≤ j) := fun a ha b hb h => by
            dsimp only at h; have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
          have hSub : ((Finset.range P).filter fun j => 2 ≤ j).image (fun j => j - 1) ⊆ Finset.Icc 1 P := fun k hk => by
            rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
            have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; have h2 := (Finset.mem_filter.mp hj).2
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) (fun a ha b hb h => hInj ha hb h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
        have hMap2 : (∑ j ∈ Finset.range P, if j < j₁ then (1 : ℝ) / ((j₁ - j : ℕ) : ℝ) else 0) ≤
            ∑ k ∈ Finset.Icc 1 P, (1 : ℝ) / (k : ℝ) := by
          rw [← Finset.sum_filter]
          have hj1LeP : j₁ ≤ P := by
            have h1 : (1 - φ) / a ≤ 1 / a := div_le_div_of_nonneg_right (by linarith [hφ.1]) hsPos.le
            exact Nat.floor_mono h1
          have hInj : Set.InjOn (fun j : ℕ => j₁ - j) ((Finset.range P).filter fun j => j < j₁) := fun a ha b hb h => by
            dsimp only at h; have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
          have hSub : ((Finset.range P).filter fun j => j < j₁).image (fun j => j₁ - j) ⊆ Finset.Icc 1 P := fun k hk => by
            rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
            have h2 := (Finset.mem_filter.mp hj).2
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) (fun a ha b hb h => hInj ha hb h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
        have hMap3 : (∑ j ∈ Finset.range P, if j₁ + 2 ≤ j then (1 : ℝ) / ((j - (j₁ + 1) : ℕ) : ℝ) else 0) ≤
            ∑ k ∈ Finset.Icc 1 P, (1 : ℝ) / (k : ℝ) := by
          rw [← Finset.sum_filter]
          have hInj : Set.InjOn (fun j : ℕ => j - (j₁ + 1)) ((Finset.range P).filter fun j => j₁ + 2 ≤ j) := fun a ha b hb h => by
            dsimp only at h; have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
          have hSub : ((Finset.range P).filter fun j => j₁ + 2 ≤ j).image (fun j => j - (j₁ + 1)) ⊆ Finset.Icc 1 P := fun k hk => by
            rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
            have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; have h2 := (Finset.mem_filter.mp hj).2
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) (fun a ha b hb h => hInj ha hb h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
        have hMap4 : (∑ j ∈ Finset.range P, (1 : ℝ) / ((P - j : ℕ) : ℝ)) ≤
            ∑ k ∈ Finset.Icc 1 P, (1 : ℝ) / (k : ℝ) := by
          have hInj : Set.InjOn (fun j : ℕ => P - j) (Finset.range P) := fun a ha b hb h => by
            dsimp only at h; have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
          have hSub : (Finset.range P).image (fun j => P - j) ⊆ Finset.Icc 1 P := fun k hk => by
            rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
            have h1 := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) (fun a ha b hb h => hInj ha hb h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
        calc _ ≤ (∑ j ∈ Finset.range P, if j ≤ 1 ∨ j₁ ≤ j ∧ j ≤ j₁ + 1 then H else 0) +
                (1 / (2 * a)) * ((∑ j ∈ Finset.range P, if 2 ≤ j then (1 : ℝ) / ((j - 1 : ℕ) : ℝ) else 0) +
                  (∑ j ∈ Finset.range P, if j < j₁ then (1 : ℝ) / ((j₁ - j : ℕ) : ℝ) else 0) +
                  (∑ j ∈ Finset.range P, if j₁ + 2 ≤ j then (1 : ℝ) / ((j - (j₁ + 1) : ℕ) : ℝ) else 0) +
                  (∑ j ∈ Finset.range P, (1 : ℝ) / ((P - j : ℕ) : ℝ))) := by
              have hSum := Finset.sum_le_sum hPt
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hSum
              exact hSum
          _ ≤ 4 * H + (1 / (2 * a)) * (4 * ∑ k ∈ Finset.Icc 1 P, (1 : ℝ) / (k : ℝ)) := by
              have hSum4 :
                  (∑ j ∈ Finset.range P, if 2 ≤ j then (1 : ℝ) / ((j - 1 : ℕ) : ℝ) else 0) +
                  (∑ j ∈ Finset.range P, if j < j₁ then (1 : ℝ) / ((j₁ - j : ℕ) : ℝ) else 0) +
                  (∑ j ∈ Finset.range P, if j₁ + 2 ≤ j then (1 : ℝ) / ((j - (j₁ + 1) : ℕ) : ℝ) else 0) +
                  (∑ j ∈ Finset.range P, (1 : ℝ) / ((P - j : ℕ) : ℝ)) ≤
                  4 * ∑ k ∈ Finset.Icc 1 P, (1 : ℝ) / (k : ℝ) := by linarith [hMap1, hMap2, hMap3, hMap4]
              have hM := mul_le_mul_of_nonneg_left hSum4 (show 0 ≤ 1 / (2 * a) by positivity)
              linarith
          _ = 4 * H + (2 / a) * ∑ k ∈ Finset.Icc 1 P, (1 : ℝ) / (k : ℝ) := by ring
      have hLogP : Real.log (P : ℝ) ≤ Real.log (2 / a) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega))
          (le_trans hPLe (div_le_div_of_nonneg_right (by norm_num) hsPos.le))
      calc _ ≤ 4 * H + (2 / a) * ∑ k ∈ Finset.Icc 1 P, (1 : ℝ) / (k : ℝ) :=
            le_trans (Finset.sum_le_sum hDistJ) hSumFour
        _ ≤ 4 * H + (2 / a) * (1 + Real.log (P : ℝ)) := by
            linarith [mul_le_mul_of_nonneg_left (harmonic_sum_le (by omega : 1 ≤ P)) (show 0 ≤ 2 / a by positivity)]
        _ ≤ 4 * H + (2 / a) * (1 + Real.log (2 / a)) := by
            linarith [mul_le_mul_of_nonneg_left hLogP (show 0 ≤ 2 / a by positivity)]
    rcases le_or_gt 0 s with hs0 | hs0
    · have hsa : s = a := (abs_of_nonneg hs0).symm
      rw [hsa]
      simpa only [Nat.cast_add, mul_add, ← add_assoc] using hPosCase (θ + a * (m₀ : ℝ))
    · have hsa : s = -a := by dsimp [a]; rw [abs_of_neg hs0]; ring
      have hNegEq : ∀ j : ℕ, dirKernCap H (θ + s * ((m₀ + j : ℕ) : ℝ)) =
          dirKernCap H (-(θ - a * (m₀ : ℝ)) + a * (j : ℝ)) := fun j => by
        rw [hsa]; unfold dirKernCap
        have hArg : -(θ - a * (m₀ : ℝ)) + a * (j : ℝ) = -(θ + -a * ((m₀ + j : ℕ) : ℝ)) := by push_cast; ring
        rw [hArg, distToInt_neg]
      simp_rw [hNegEq]; exact hPosCase (-(θ - a * (m₀ : ℝ)))
  -- Cover `Finset.range M` by `K := M / P + 1` blocks of length `P`:
  set K : ℕ := M / P + 1
  have hSub : Finset.range M ⊆ (Finset.range K).biUnion fun b =>
      (Finset.range P).image fun j => b * P + j := by
    intro m hm
    have hmLt : m < M := Finset.mem_range.mp hm
    refine Finset.mem_biUnion.mpr ⟨m / P, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hmLt.le)),
      Finset.mem_image.mpr ⟨m % P, Finset.mem_range.mpr (Nat.mod_lt m (by omega)), ?_⟩⟩
    rw [mul_comm]; exact Nat.div_add_mod m P
  have hKLe : (K : ℝ) ≤ 2 * (M : ℝ) * a + 1 := by
    dsimp only [K]; push_cast
    have h1 : ((M / P : ℕ) : ℝ) ≤ (M : ℝ) / (P : ℝ) := Nat.cast_div_le
    have h2 : (M : ℝ) / (P : ℝ) ≤ 2 * (M : ℝ) * a := by
      calc (M : ℝ) / (P : ℝ) ≤ (M : ℝ) / (1 / (2 * a)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) hPGe
        _ = 2 * (M : ℝ) * a := by field_simp [hsPos.ne']
    linarith
  have hLogGe0 : 0 ≤ Real.log (2 / a) := Real.log_nonneg (by rw [le_div_iff₀ hsPos]; linarith)
  have hPerNN : 0 ≤ 4 * H + (2 / a) * (1 + Real.log (2 / a)) := by positivity
  calc ∑ m ∈ Finset.range M, dirKernCap H (θ + s * (m : ℝ))
      ≤ ∑ b ∈ Finset.range K, ∑ m ∈ (Finset.range P).image (fun j => b * P + j),
          dirKernCap H (θ + s * (m : ℝ)) :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => dirKernCap_nonneg hH _))
          (Geometry.sum_biUnion_le_sum _ _ _ fun _ => dirKernCap_nonneg hH _)
    _ ≤ ∑ b ∈ Finset.range K, ∑ j ∈ Finset.range P,
          dirKernCap H (θ + s * ((b * P + j : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun b _ => Finset.sum_image_le_of_nonneg fun _ _ => dirKernCap_nonneg hH _
    _ ≤ ∑ _b ∈ Finset.range K, (4 * H + (2 / a) * (1 + Real.log (2 / a))) :=
        Finset.sum_le_sum fun b _ => hPeriod (b * P)
    _ = (K : ℝ) * (4 * H + (2 / a) * (1 + Real.log (2 / a))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * (M : ℝ) * a + 1) * (4 * H + (2 / a) * (1 + Real.log (2 / a))) :=
        mul_le_mul_of_nonneg_right hKLe hPerNN

/-! ### 2A. Ray-Constant Modulated Kernels & Estimates (a), (b), (c) -/

/-- Ray-constant modulated height kernel `K₀^φ(w) = K₀(w) * φ(primVec w)`. -/
noncomputable def K0Mod (n : ℕ) (E_lo : ℝ) (φ : ℤ × ℤ → ℂ) (w : ℤ × ℤ) : ℂ :=
  (K0 n E_lo w : ℂ) * φ (primVec w)

/-- Ray-constant modulated low-height kernel `K_≤^φ(w) = K_≤(w) * φ(primVec w)`. -/
noncomputable def K_leMod (n : ℕ) (E_lo E_max : ℝ) (φ : ℤ × ℤ → ℂ) (w : ℤ × ℤ) : ℂ :=
  (K_le n E_lo E_max w : ℂ) * φ (primVec w)

/-- Ray-constant modulated steep kernel `K_>^φ(w) = K_>(w) * φ(primVec w)`. -/
noncomputable def K_gtMod (n : ℕ) (E_lo E_max : ℝ) (φ : ℤ × ℤ → ℂ) (w : ℤ × ℤ) : ℂ :=
  (K_gt n E_lo E_max w : ℂ) * φ (primVec w)

lemma K0Mod_eq_add (n : ℕ) (E_lo E_max : ℝ) (φ : ℤ × ℤ → ℂ) (w : ℤ × ℤ) :
    K0Mod n E_lo φ w = K_leMod n E_lo E_max φ w + K_gtMod n E_lo E_max φ w := by
  unfold K0Mod K_leMod K_gtMod
  rw [K0_eq_K_le_add_K_gt n E_lo E_max w, Complex.ofReal_add, add_mul]

lemma norm_K0Mod_le {n : ℕ} {E_lo : ℝ} {φ : ℤ × ℤ → ℂ} (hφ : ∀ e, ‖φ e‖ ≤ 1) (w : ℤ × ℤ) :
    ‖K0Mod n E_lo φ w‖ ≤ K0 n E_lo w := by
  unfold K0Mod
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (K0_nonneg n E_lo w)]
  exact mul_le_of_le_one_right (K0_nonneg n E_lo w) (hφ _)

lemma norm_K_leMod_le {n : ℕ} {E_lo E_max : ℝ} {φ : ℤ × ℤ → ℂ} (hφ : ∀ e, ‖φ e‖ ≤ 1) (w : ℤ × ℤ) :
    ‖K_leMod n E_lo E_max φ w‖ ≤ K_le n E_lo E_max w := by
  unfold K_leMod
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (K_le_nonneg n E_lo E_max w)]
  exact mul_le_of_le_one_right (K_le_nonneg n E_lo E_max w) (hφ _)

lemma norm_K_gtMod_le {n : ℕ} {E_lo E_max : ℝ} {φ : ℤ × ℤ → ℂ} (hφ : ∀ e, ‖φ e‖ ≤ 1) (w : ℤ × ℤ) :
    ‖K_gtMod n E_lo E_max φ w‖ ≤ K_gt n E_lo E_max w := by
  unfold K_gtMod
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (K_gt_nonneg n E_lo E_max w)]
  exact mul_le_of_le_one_right (K_gt_nonneg n E_lo E_max w) (hφ _)

lemma K0Mod_eq_zero_of_not_box {n : ℕ} {E_lo : ℝ} {φ : ℤ × ℤ → ℂ} {w : ℤ × ℤ}
    (hw : ¬ (w.1.natAbs < n ∧ w.2.natAbs < n)) : K0Mod n E_lo φ w = 0 := by
  unfold K0Mod; rw [K0_eq_zero_of_not_box hw]; simp

lemma K_leMod_eq_zero_of_not_box {n : ℕ} {E_lo E_max : ℝ} {φ : ℤ × ℤ → ℂ} {w : ℤ × ℤ}
    (hw : ¬ (w.1.natAbs < n ∧ w.2.natAbs < n)) : K_leMod n E_lo E_max φ w = 0 := by
  unfold K_leMod; rw [K_le_eq_zero_of_not_box hw]; simp

lemma K_gtMod_eq_zero_of_not_box {n : ℕ} {E_lo E_max : ℝ} {φ : ℤ × ℤ → ℂ} {w : ℤ × ℤ}
    (hw : ¬ (w.1.natAbs < n ∧ w.2.natAbs < n)) : K_gtMod n E_lo E_max φ w = 0 := by
  unfold K_gtMod; rw [K_gt_eq_zero_of_not_box hw]; simp

/-- Zero wrap-around embedding of a complex function supported on `(-2n, 2n)²` into `𝕋_N² → ℂ`. -/
noncomputable def embedTorusC (N n : ℕ) (f : ℤ × ℤ → ℂ) (z : ZMod N × ZMod N) : ℂ :=
  ∑ w ∈ openBox (2 * n), if toTorus N w = z then f w else 0

lemma embedTorusC_ofReal (N n : ℕ) (f : ℤ × ℤ → ℝ) :
    embedTorusC N n (fun w => (f w : ℂ)) = embedTorus N n f := rfl

lemma embedTorusC_add (N n : ℕ) (f g : ℤ × ℤ → ℂ) (z : ZMod N × ZMod N) :
    embedTorusC N n (fun w => f w + g w) z = embedTorusC N n f z + embedTorusC N n g z := by
  unfold embedTorusC; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp

lemma embedTorusC_toTorus {N n : ℕ} (hN : 4 * n ≤ N) (f : ℤ × ℤ → ℂ)
    {w : ℤ × ℤ} (hw : w ∈ openBox (2 * n)) :
    embedTorusC N n f (toTorus N w) = f w := by
  unfold embedTorusC
  rw [Finset.sum_eq_single w]
  · simp
  · intro u hu huw
    have hNe : toTorus N u ≠ toTorus N w := fun hEq =>
      huw (toTorus_injOn_open2n hN (mem_openBox_iff.mp hu) (mem_openBox_iff.mp hw) hEq)
    simp [hNe]
  · intro h; exact absurd hw h

lemma sum_normSq_embedTorusC {N n : ℕ} [NeZero N] (hN : 4 * n ≤ N) (f : ℤ × ℤ → ℂ) :
    ∑ z : ZMod N × ZMod N, ‖embedTorusC N n f z‖ ^ 2 = ∑ w ∈ openBox (2 * n), ‖f w‖ ^ 2 := by
  let img := (openBox (2 * n)).image (toTorus N)
  have hZero : ∀ z : ZMod N × ZMod N, z ∉ img → embedTorusC N n f z = 0 := fun z hz => by
    unfold embedTorusC
    exact Finset.sum_eq_zero fun w hw => by
      have hNe : toTorus N w ≠ z := fun hEq => hz (Finset.mem_image.mpr ⟨w, hw, hEq⟩)
      simp [hNe]
  have hRes : ∑ z : ZMod N × ZMod N, ‖embedTorusC N n f z‖ ^ 2 = ∑ z ∈ img, ‖embedTorusC N n f z‖ ^ 2 := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by rw [hZero z hz]; simp
  rw [hRes, Finset.sum_image (fun u hu v hv hEq => toTorus_injOn_open2n hN (mem_openBox_iff.mp hu) (mem_openBox_iff.mp hv) hEq)]
  exact Finset.sum_congr rfl fun w hw => by rw [embedTorusC_toTorus hN f hw]

lemma sum_norm_embedTorusC {N n : ℕ} [NeZero N] (hN : 4 * n ≤ N) (f : ℤ × ℤ → ℂ) :
    ∑ z : ZMod N × ZMod N, ‖embedTorusC N n f z‖ = ∑ w ∈ openBox (2 * n), ‖f w‖ := by
  let img := (openBox (2 * n)).image (toTorus N)
  have hZero : ∀ z : ZMod N × ZMod N, z ∉ img → embedTorusC N n f z = 0 := fun z hz => by
    unfold embedTorusC
    exact Finset.sum_eq_zero fun w hw => by
      have hNe : toTorus N w ≠ z := fun hEq => hz (Finset.mem_image.mpr ⟨w, hw, hEq⟩)
      simp [hNe]
  have hRes : ∑ z : ZMod N × ZMod N, ‖embedTorusC N n f z‖ = ∑ z ∈ img, ‖embedTorusC N n f z‖ := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by rw [hZero z hz]; simp
  rw [hRes, Finset.sum_image (fun u hu v hv hEq => toTorus_injOn_open2n hN (mem_openBox_iff.mp hu) (mem_openBox_iff.mp hv) hEq)]
  exact Finset.sum_congr rfl fun w hw => by rw [embedTorusC_toTorus hN f hw]

lemma dft2D_embedTorusC_eq_openBox {N n : ℕ} [NeZero N] (hN : 4 * n ≤ N)
    (f : ℤ × ℤ → ℂ) (hf : ∀ w, ¬ (w.1.natAbs < n ∧ w.2.natAbs < n) → f w = 0)
    (ξ : ZMod N × ZMod N) :
    dft2D N (embedTorusC N n f) ξ =
      ∑ w ∈ openBox n, f w * chi2D N ξ (-(toTorus N w)) := by
  unfold dft2D
  let img := (openBox n).image (toTorus N)
  have hZero : ∀ z : ZMod N × ZMod N, z ∉ img → embedTorusC N n f z = 0 := fun z hz => by
    unfold embedTorusC
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs with hEq
    · apply hf; intro hB; exact hz (Finset.mem_image.mpr ⟨w, mem_openBox_iff.mpr hB, hEq⟩)
    · rfl
  have hRes : ∑ z : ZMod N × ZMod N, embedTorusC N n f z * chi2D N ξ (-z) =
      ∑ z ∈ img, embedTorusC N n f z * chi2D N ξ (-z) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by rw [hZero z hz, zero_mul]
  rw [hRes, Finset.sum_image (fun u hu v hv hEq =>
    toTorus_injOn_open2n hN
      ⟨by have := (mem_openBox_iff.mp hu).1; omega, by have := (mem_openBox_iff.mp hu).2; omega⟩
      ⟨by have := (mem_openBox_iff.mp hv).1; omega, by have := (mem_openBox_iff.mp hv).2; omega⟩ hEq)]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw2 : w ∈ openBox (2 * n) := by
    have := mem_openBox_iff.mp hw; exact mem_openBox_iff.mpr (by omega)
  rw [embedTorusC_toTorus hN f hw2]

/-- Complex integer box convolution on `openBox n`. -/
noncomputable def convZC (n : ℕ) (f g : ℤ × ℤ → ℂ) (w : ℤ × ℤ) : ℂ :=
  ∑ u ∈ openBox n, f u * g (w.1 - u.1, w.2 - u.2)

lemma conv2D_embedTorusC_eq {N n : ℕ} [NeZero N] (_hN : 4 * n ≤ N)
    (f g : ℤ × ℤ → ℂ)
    (hf : ∀ w, ¬ (w.1.natAbs < n ∧ w.2.natAbs < n) → f w = 0)
    (hg : ∀ w, ¬ (w.1.natAbs < n ∧ w.2.natAbs < n) → g w = 0)
    (z : ZMod N × ZMod N) :
    conv2D N (embedTorusC N n f) (embedTorusC N n g) z = embedTorusC N n (convZC n f g) z := by
  -- Use `dft2D` injectivity via `fourier_inversion_2D` or direct expansion:
  have hEmbOpen : ∀ (h : ℤ × ℤ → ℂ), (∀ w, ¬ (w.1.natAbs < n ∧ w.2.natAbs < n) → h w = 0) →
      ∀ x, embedTorusC N n h x = ∑ u ∈ openBox n, if toTorus N u = x then h u else 0 := fun h hh x => by
    unfold embedTorusC; symm
    refine Finset.sum_subset (fun u hu => by have := mem_openBox_iff.mp hu; exact mem_openBox_iff.mpr (by omega))
      fun u _ huNot => by rw [hh u (fun hb => huNot (mem_openBox_iff.mpr hb))]; simp
  unfold conv2D
  simp_rw [hEmbOpen f hf, hEmbOpen g hg]
  have hLHS :
      ∑ x : ZMod N × ZMod N,
        (∑ u ∈ openBox n, if toTorus N u = x then f u else 0) *
        (∑ v ∈ openBox n, if toTorus N v = z - x then g v else 0) =
      ∑ u ∈ openBox n, ∑ v ∈ openBox n,
        if toTorus N (u.1 + v.1, u.2 + v.2) = z then f u * g v else 0 := by
    have hExp : ∀ x : ZMod N × ZMod N,
        (∑ u ∈ openBox n, if toTorus N u = x then f u else 0) *
        (∑ v ∈ openBox n, if toTorus N v = z - x then g v else 0) =
        ∑ u ∈ openBox n, ∑ v ∈ openBox n,
          if toTorus N u = x ∧ toTorus N v = z - x then f u * g v else 0 := fun x => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp_all
    simp_rw [hExp]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single (toTorus N u)]
    · have hIff : (toTorus N u = toTorus N u ∧ toTorus N v = z - toTorus N u) ↔
          toTorus N (u.1 + v.1, u.2 + v.2) = z := by
        rw [toTorus_add, eq_sub_iff_add_eq, add_comm]; simp
      split_ifs <;> simp_all
    · intro x _ hxu; simp [Ne.symm hxu]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hLHS]; unfold embedTorusC convZC
  have hRHS :
      ∑ w ∈ openBox (2 * n), (if toTorus N w = z then ∑ u ∈ openBox n, f u * g (w.1 - u.1, w.2 - u.2) else 0) =
      ∑ u ∈ openBox n, ∑ w ∈ openBox (2 * n),
        if toTorus N w = z then f u * g (w.1 - u.1, w.2 - u.2) else 0 := by
    have hPush : ∀ w ∈ openBox (2 * n),
        (if toTorus N w = z then ∑ u ∈ openBox n, f u * g (w.1 - u.1, w.2 - u.2) else 0) =
        ∑ u ∈ openBox n, if toTorus N w = z then f u * g (w.1 - u.1, w.2 - u.2) else 0 := fun w _ => by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hPush, Finset.sum_comm]
  rw [hRHS]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huB := mem_openBox_iff.mp hu
  symm
  let img := (openBox n).image (fun v : ℤ × ℤ => (u.1 + v.1, u.2 + v.2))
  have hImgSub : img ⊆ openBox (2 * n) := fun w hw => by
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    have hvB := mem_openBox_iff.mp hv
    have h1 := Int.natAbs_add_le u.1 v.1; have h2 := Int.natAbs_add_le u.2 v.2
    exact mem_openBox_iff.mpr (by omega)
  have hRes :
      ∑ w ∈ openBox (2 * n), (if toTorus N w = z then f u * g (w.1 - u.1, w.2 - u.2) else 0) =
      ∑ w ∈ img, (if toTorus N w = z then f u * g (w.1 - u.1, w.2 - u.2) else 0) := by
    symm; refine Finset.sum_subset hImgSub fun w _ hwNot => ?_
    have hg0 : g (w.1 - u.1, w.2 - u.2) = 0 := hg _ fun hMem =>
      hwNot (Finset.mem_image.mpr ⟨(w.1 - u.1, w.2 - u.2), mem_openBox_iff.mpr hMem, by ext <;> ring⟩)
    simp [hg0]
  rw [hRes, Finset.sum_image (fun v₁ _ v₂ _ hEq => by
    have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq; exact Prod.ext (by linarith) (by linarith))]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hSub : ((u.1 + v.1) - u.1, (u.2 + v.2) - u.2) = v := by ext <;> ring
  rw [hSub]

/-- Collinearity predicate on `𝕋_N²` lifted from `openBox n` (`N ≥ 4n`). -/
def torusCol (N n : ℕ) (u v : ZMod N × ZMod N) : Prop :=
  ∃ u' ∈ openBox n, ∃ v' ∈ openBox n, toTorus N u' = u ∧ toTorus N v' = v ∧ det2 u' v' = 0

lemma torusCol_toTorus_iff {N n : ℕ} (hN : 4 * n ≤ N) {u v : ℤ × ℤ}
    (hu : u ∈ openBox n) (hv : v ∈ openBox n) :
    torusCol N n (toTorus N u) (toTorus N v) ↔ det2 u v = 0 := by
  constructor
  · rintro ⟨u', hu', v', hv', hEu, hEv, hDet⟩
    have hU := toTorus_injOn_open2n hN
      ⟨by have := (mem_openBox_iff.mp hu').1; omega, by have := (mem_openBox_iff.mp hu').2; omega⟩
      ⟨by have := (mem_openBox_iff.mp hu).1; omega, by have := (mem_openBox_iff.mp hu).2; omega⟩ hEu
    have hV := toTorus_injOn_open2n hN
      ⟨by have := (mem_openBox_iff.mp hv').1; omega, by have := (mem_openBox_iff.mp hv').2; omega⟩
      ⟨by have := (mem_openBox_iff.mp hv).1; omega, by have := (mem_openBox_iff.mp hv).2; omega⟩ hEv
    rwa [← hU, ← hV]
  · intro hDet; exact ⟨u, hu, v, hv, rfl, rfl, hDet⟩

/-- Physical-space shifted non-collinear 2-step block kernel on `ℤ × ℤ`. -/
noncomputable def block2ModZ (N n : ℕ) (f g : ℤ × ℤ → ℂ) (R S : ZMod N × ZMod N) (w : ℤ × ℤ) : ℂ :=
  ∑ u ∈ openBox n,
    if det2 u (w.1 - u.1, w.2 - u.2) ≠ 0 then
      (f u * chi2D N R (toTorus N u)) *
      (g (w.1 - u.1, w.2 - u.2) * chi2D N S (toTorus N (w.1 - u.1, w.2 - u.2)))
    else 0

/-- Physical-space shifted collinear 2-step block kernel on `ℤ × ℤ`. -/
noncomputable def block2ColModZ (N n : ℕ) (f g : ℤ × ℤ → ℂ) (R S : ZMod N × ZMod N) (w : ℤ × ℤ) : ℂ :=
  ∑ u ∈ openBox n,
    if det2 u (w.1 - u.1, w.2 - u.2) = 0 then
      (f u * chi2D N R (toTorus N u)) *
      (g (w.1 - u.1, w.2 - u.2) * chi2D N S (toTorus N (w.1 - u.1, w.2 - u.2)))
    else 0

lemma modConvPred2D_embedTorusC_eq {N n : ℕ} [NeZero N] (_hN : 4 * n ≤ N)
    (P : (ℤ × ℤ) → (ℤ × ℤ) → Prop) (PT : (ZMod N × ZMod N) → (ZMod N × ZMod N) → Prop)
    (hP : ∀ u ∈ openBox n, ∀ v ∈ openBox n, PT (toTorus N u) (toTorus N v) ↔ P u v)
    (f g : ℤ × ℤ → ℂ)
    (hf : ∀ w, ¬ (w.1.natAbs < n ∧ w.2.natAbs < n) → f w = 0)
    (hg : ∀ w, ¬ (w.1.natAbs < n ∧ w.2.natAbs < n) → g w = 0)
    (R S z : ZMod N × ZMod N) :
    modConvPred2D N PT (embedTorusC N n f) (embedTorusC N n g) R S z =
      embedTorusC N n (fun w =>
        ∑ u ∈ openBox n,
          if P u (w.1 - u.1, w.2 - u.2) then
            (f u * chi2D N R (toTorus N u)) *
            (g (w.1 - u.1, w.2 - u.2) * chi2D N S (toTorus N (w.1 - u.1, w.2 - u.2)))
          else 0) z := by
  have hEmbOpen : ∀ (h : ℤ × ℤ → ℂ), (∀ w, ¬ (w.1.natAbs < n ∧ w.2.natAbs < n) → h w = 0) →
      ∀ x, embedTorusC N n h x = ∑ u ∈ openBox n, if toTorus N u = x then h u else 0 := fun h hh x => by
    unfold embedTorusC; symm
    refine Finset.sum_subset (fun u hu => by have := mem_openBox_iff.mp hu; exact mem_openBox_iff.mpr (by omega))
      fun u _ huNot => by rw [hh u (fun hb => huNot (mem_openBox_iff.mpr hb))]; simp
  unfold modConvPred2D
  have hLHS :
      ∑ x : ZMod N × ZMod N,
        (if PT x (z - x) then (embedTorusC N n f x * chi2D N R x) * (embedTorusC N n g (z - x) * chi2D N S (z - x)) else 0) =
      ∑ u ∈ openBox n, ∑ v ∈ openBox n,
        if toTorus N (u.1 + v.1, u.2 + v.2) = z ∧ P u v then
          (f u * chi2D N R (toTorus N u)) * (g v * chi2D N S (toTorus N v))
        else 0 := by
    have hExp : ∀ x : ZMod N × ZMod N,
        (if PT x (z - x) then (embedTorusC N n f x * chi2D N R x) * (embedTorusC N n g (z - x) * chi2D N S (z - x)) else 0) =
        ∑ u ∈ openBox n, ∑ v ∈ openBox n,
          if toTorus N u = x ∧ toTorus N v = z - x ∧ PT x (z - x) then
            (f u * chi2D N R (toTorus N u)) * (g v * chi2D N S (toTorus N v))
          else 0 := fun x => by
      rw [hEmbOpen f hf x, hEmbOpen g hg (z - x)]
      by_cases hPT : PT x (z - x)
      · simp only [hPT, and_true, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h1 : toTorus N u = x <;> by_cases h2 : toTorus N v = z - x <;> simp_all
      · simp [hPT]
    simp_rw [hExp]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.sum_eq_single (toTorus N u)]
    · have hIff : (toTorus N u = toTorus N u ∧ toTorus N v = z - toTorus N u ∧ PT (toTorus N u) (z - toTorus N u)) ↔
          (toTorus N (u.1 + v.1, u.2 + v.2) = z ∧ P u v) := by
        constructor
        · rintro ⟨_, h2, hPT⟩
          have hAdd : toTorus N (u.1 + v.1, u.2 + v.2) = z := by
            rw [toTorus_add, h2, add_sub_cancel]
          rw [← h2] at hPT
          exact ⟨hAdd, (hP u hu v hv).mp hPT⟩
        · rintro ⟨hAdd, hPuv⟩
          have h2 : toTorus N v = z - toTorus N u := by
            rw [← hAdd, toTorus_add, add_sub_cancel_left]
          refine ⟨rfl, h2, ?_⟩
          rw [← h2]; exact (hP u hu v hv).mpr hPuv
      by_cases hc : toTorus N (u.1 + v.1, u.2 + v.2) = z ∧ P u v
      · simp [hIff.mpr hc, hc]
      · have hc' : ¬ (toTorus N u = toTorus N u ∧ toTorus N v = z - toTorus N u ∧ PT (toTorus N u) (z - toTorus N u)) :=
          mt hIff.mp hc
        simp only [hc, ↓reduceIte]
        split_ifs with h1
        · exact absurd ⟨rfl, h1.2⟩ hc'
        · rfl
    · intro x _ hxu; simp [Ne.symm hxu]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hLHS]; unfold embedTorusC
  have hPush : ∀ w ∈ openBox (2 * n),
      (if toTorus N w = z then
        ∑ u ∈ openBox n, if P u (w.1 - u.1, w.2 - u.2) then
          (f u * chi2D N R (toTorus N u)) * (g (w.1 - u.1, w.2 - u.2) * chi2D N S (toTorus N (w.1 - u.1, w.2 - u.2))) else 0
       else 0) =
      ∑ u ∈ openBox n, if toTorus N w = z ∧ P u (w.1 - u.1, w.2 - u.2) then
        (f u * chi2D N R (toTorus N u)) * (g (w.1 - u.1, w.2 - u.2) * chi2D N S (toTorus N (w.1 - u.1, w.2 - u.2))) else 0 :=
    fun w _ => by by_cases hz : toTorus N w = z <;> simp [hz]
  conv_rhs => rw [Finset.sum_congr rfl hPush, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huB := mem_openBox_iff.mp hu
  symm
  let img := (openBox n).image (fun v : ℤ × ℤ => (u.1 + v.1, u.2 + v.2))
  have hImgSub : img ⊆ openBox (2 * n) := fun w hw => by
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    have hvB := mem_openBox_iff.mp hv
    have h1 := Int.natAbs_add_le u.1 v.1; have h2 := Int.natAbs_add_le u.2 v.2
    exact mem_openBox_iff.mpr (by omega)
  have hRes :
      ∑ w ∈ openBox (2 * n), (if toTorus N w = z ∧ P u (w.1 - u.1, w.2 - u.2) then
        (f u * chi2D N R (toTorus N u)) * (g (w.1 - u.1, w.2 - u.2) * chi2D N S (toTorus N (w.1 - u.1, w.2 - u.2))) else 0) =
      ∑ w ∈ img, (if toTorus N w = z ∧ P u (w.1 - u.1, w.2 - u.2) then
        (f u * chi2D N R (toTorus N u)) * (g (w.1 - u.1, w.2 - u.2) * chi2D N S (toTorus N (w.1 - u.1, w.2 - u.2))) else 0) := by
    symm; refine Finset.sum_subset hImgSub fun w _ hwNot => ?_
    have hg0 : g (w.1 - u.1, w.2 - u.2) = 0 := hg _ fun hMem =>
      hwNot (Finset.mem_image.mpr ⟨(w.1 - u.1, w.2 - u.2), mem_openBox_iff.mpr hMem, by ext <;> ring⟩)
    simp [hg0]
  rw [hRes, Finset.sum_image (fun v₁ _ v₂ _ hEq => by
    have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq; exact Prod.ext (by linarith) (by linarith))]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hSub : ((u.1 + v.1) - u.1, (u.2 + v.2) - u.2) = v := by ext <;> ring
  rw [hSub]

/-- **Exact Mixed-Frequency Modulated 2-Step Block DFT (`dft2D_block2Mod_exact`)**:
    Instantiates `PathArithSmooth.dft2D_mixed_shift_block_exact` for ANY ray-constant modulated
    kernels `K0Mod n E_lo φ₁` and `K0Mod n E_lo φ₂` with arbitrary shifts `(R, S)`. -/
theorem dft2D_block2Mod_exact {N n : ℕ} [NeZero N] (hN : 4 * n ≤ N)
    (E_lo E_max : ℝ) (φ₁ φ₂ : ℤ × ℤ → ℂ) (R S ξ : ZMod N × ZMod N) :
    dft2D N (embedTorusC N n (block2ModZ N n (K0Mod n E_lo φ₁) (K0Mod n E_lo φ₂) R S)) ξ =
      dft2D N (embedTorusC N n (block2ModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R S)) ξ +
      dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₁)) (ξ - R) *
        dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ₂)) (ξ - S) +
      dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ₁)) (ξ - R) *
        dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₂)) (ξ - S) +
      dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ₁)) (ξ - R) *
        dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ₂)) (ξ - S) -
      dft2D N (embedTorusC N n (block2ColModZ N n (K_gtMod n E_lo E_max φ₁) (K_gtMod n E_lo E_max φ₂) R S)) ξ := by
  have hCross1 : ∀ u v, torusCol N n u v →
      embedTorusC N n (K_leMod n E_lo E_max φ₁) u * embedTorusC N n (K_gtMod n E_lo E_max φ₂) v = 0 := by
    rintro u v ⟨u', hu', v', hv', rfl, rfl, hDet⟩
    have hu2 : u' ∈ openBox (2 * n) := by have := mem_openBox_iff.mp hu'; exact mem_openBox_iff.mpr (by omega)
    have hv2 : v' ∈ openBox (2 * n) := by have := mem_openBox_iff.mp hv'; exact mem_openBox_iff.mpr (by omega)
    rw [embedTorusC_toTorus hN _ hu2, embedTorusC_toTorus hN _ hv2]
    unfold K_leMod K_gtMod K_le K_gt K0
    split_ifs with h1 h2 h3 h4
    · have hSame := parallel_same_rInfPrim h2.2.1 h4.2.1 hDet
      rw [hSame] at h1; linarith
    all_goals simp
  have hCross2 : ∀ u v, torusCol N n u v →
      embedTorusC N n (K_gtMod n E_lo E_max φ₁) u * embedTorusC N n (K_leMod n E_lo E_max φ₂) v = 0 := by
    rintro u v ⟨u', hu', v', hv', rfl, rfl, hDet⟩
    have hu2 : u' ∈ openBox (2 * n) := by have := mem_openBox_iff.mp hu'; exact mem_openBox_iff.mpr (by omega)
    have hv2 : v' ∈ openBox (2 * n) := by have := mem_openBox_iff.mp hv'; exact mem_openBox_iff.mpr (by omega)
    rw [embedTorusC_toTorus hN _ hu2, embedTorusC_toTorus hN _ hv2]
    unfold K_leMod K_gtMod K_le K_gt K0
    split_ifs with h1 h2 h3 h4
    · have hSame := parallel_same_rInfPrim h2.2.1 h4.2.1 hDet
      rw [hSame] at h1; linarith
    all_goals simp
  have hMix := (dft2D_mixed_shift_block_exact (torusCol N n)
    (embedTorusC N n (K_leMod n E_lo E_max φ₁)) (embedTorusC N n (K_gtMod n E_lo E_max φ₁))
    (embedTorusC N n (K_leMod n E_lo E_max φ₂)) (embedTorusC N n (K_gtMod n E_lo E_max φ₂))
    R S ξ hCross1 hCross2).2
  have hSum1 : (fun u => embedTorusC N n (K_leMod n E_lo E_max φ₁) u + embedTorusC N n (K_gtMod n E_lo E_max φ₁) u) =
      embedTorusC N n (K0Mod n E_lo φ₁) :=
    funext fun u => by rw [← embedTorusC_add]; congr 1; exact funext fun w => (K0Mod_eq_add n E_lo E_max φ₁ w).symm
  have hSum2 : (fun v => embedTorusC N n (K_leMod n E_lo E_max φ₂) v + embedTorusC N n (K_gtMod n E_lo E_max φ₂) v) =
      embedTorusC N n (K0Mod n E_lo φ₂) :=
    funext fun v => by rw [← embedTorusC_add]; congr 1; exact funext fun w => (K0Mod_eq_add n E_lo E_max φ₂ w).symm
  rw [hSum1, hSum2] at hMix
  have hB0 : modConvPred2D N (fun u v => ¬ torusCol N n u v)
        (embedTorusC N n (K0Mod n E_lo φ₁)) (embedTorusC N n (K0Mod n E_lo φ₂)) R S =
      embedTorusC N n (block2ModZ N n (K0Mod n E_lo φ₁) (K0Mod n E_lo φ₂) R S) :=
    funext fun z => by
      rw [modConvPred2D_embedTorusC_eq hN (fun u v => det2 u v ≠ 0) (fun u v => ¬ torusCol N n u v)
        (fun u hu v hv => not_congr (torusCol_toTorus_iff hN hu hv)) (K0Mod n E_lo φ₁) (K0Mod n E_lo φ₂)
        (fun _ h => K0Mod_eq_zero_of_not_box h) (fun _ h => K0Mod_eq_zero_of_not_box h) R S z]
      congr 1; funext w; unfold block2ModZ; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> rfl
  have hBle : modConvPred2D N (fun u v => ¬ torusCol N n u v)
        (embedTorusC N n (K_leMod n E_lo E_max φ₁)) (embedTorusC N n (K_leMod n E_lo E_max φ₂)) R S =
      embedTorusC N n (block2ModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R S) :=
    funext fun z => by
      rw [modConvPred2D_embedTorusC_eq hN (fun u v => det2 u v ≠ 0) (fun u v => ¬ torusCol N n u v)
        (fun u hu v hv => not_congr (torusCol_toTorus_iff hN hu hv)) (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂)
        (fun _ h => K_leMod_eq_zero_of_not_box h) (fun _ h => K_leMod_eq_zero_of_not_box h) R S z]
      congr 1; funext w; unfold block2ModZ; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> rfl
  have hBgtCol : modConvPred2D N (torusCol N n)
        (embedTorusC N n (K_gtMod n E_lo E_max φ₁)) (embedTorusC N n (K_gtMod n E_lo E_max φ₂)) R S =
      embedTorusC N n (block2ColModZ N n (K_gtMod n E_lo E_max φ₁) (K_gtMod n E_lo E_max φ₂) R S) :=
    funext fun z => by
      rw [modConvPred2D_embedTorusC_eq hN (fun u v => det2 u v = 0) (torusCol N n)
        (fun u hu v hv => torusCol_toTorus_iff hN hu hv) (K_gtMod n E_lo E_max φ₁) (K_gtMod n E_lo E_max φ₂)
        (fun _ h => K_gtMod_eq_zero_of_not_box h) (fun _ h => K_gtMod_eq_zero_of_not_box h) R S z]
      congr 1; funext w; unfold block2ColModZ; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> rfl
  rwa [hB0, hBle, hBgtCol] at hMix

/-- Also record the exact `B_le = K_{1,≤} * K_{2,≤} - B_{≤,∥}` Fourier identity (used in Estimate (e) minor arcs!). -/
theorem dft2D_block2LeMod_exact {N n : ℕ} [NeZero N] (hN : 4 * n ≤ N)
    (E_lo E_max : ℝ) (φ₁ φ₂ : ℤ × ℤ → ℂ) (R S ξ : ZMod N × ZMod N) :
    dft2D N (embedTorusC N n (block2ModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R S)) ξ =
      dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₁)) (ξ - R) *
        dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₂)) (ξ - S) -
      dft2D N (embedTorusC N n (block2ColModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R S)) ξ := by
  have hId := (dft2D_mixed_shift_block_exact (torusCol N n)
    (embedTorusC N n (K_leMod n E_lo E_max φ₁)) (fun _ => 0)
    (embedTorusC N n (K_leMod n E_lo E_max φ₂)) (fun _ => 0)
    R S ξ (fun _ _ _ => mul_zero _) (fun _ _ _ => zero_mul _)).1
  simp only [add_zero] at hId
  have hBle : modConvPred2D N (fun u v => ¬ torusCol N n u v)
        (embedTorusC N n (K_leMod n E_lo E_max φ₁)) (embedTorusC N n (K_leMod n E_lo E_max φ₂)) R S =
      embedTorusC N n (block2ModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R S) :=
    funext fun z => by
      rw [modConvPred2D_embedTorusC_eq hN (fun u v => det2 u v ≠ 0) (fun u v => ¬ torusCol N n u v)
        (fun u hu v hv => not_congr (torusCol_toTorus_iff hN hu hv)) (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂)
        (fun _ h => K_leMod_eq_zero_of_not_box h) (fun _ h => K_leMod_eq_zero_of_not_box h) R S z]
      congr 1; funext w; unfold block2ModZ; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> rfl
  have hCol : modConvPred2D N (torusCol N n)
        (embedTorusC N n (K_leMod n E_lo E_max φ₁)) (embedTorusC N n (K_leMod n E_lo E_max φ₂)) R S =
      embedTorusC N n (block2ColModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R S) :=
    funext fun z => by
      rw [modConvPred2D_embedTorusC_eq hN (fun u v => det2 u v = 0) (torusCol N n)
        (fun u hu v hv => torusCol_toTorus_iff hN hu hv) (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂)
        (fun _ h => K_leMod_eq_zero_of_not_box h) (fun _ h => K_leMod_eq_zero_of_not_box h) R S z]
      congr 1; funext w; unfold block2ColModZ; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> rfl
  rwa [hBle, hCol] at hId

/-! #### Estimate (a): Sharp Modulated `L^∞` Bounds -/

lemma harmonic_shell_sum_le {r_min r_max : ℕ} (hMin : 1 ≤ r_min) (hLe : r_min ≤ r_max) :
    ∑ r ∈ Finset.Icc r_min r_max, (1 : ℝ) / (r : ℝ) ≤
      1 / (r_min : ℝ) + Real.log ((r_max : ℝ) / (r_min : ℝ)) := by
  have hSplit : Finset.Icc r_min r_max = insert r_min (Finset.Icc (r_min + 1) r_max) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hSplit, Finset.sum_insert (by simp)]
  have hStep : ∀ m : ℕ, 1 ≤ m →
      (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := fun m hm => by
    have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm1Pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.log_div hm1Pos.ne' hmPos.ne']
    have h1 : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hm1Pos.ne']; ring
    have hLeE : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) := by
      linarith [Real.add_one_le_exp (-((1 : ℝ) / ((m + 1 : ℕ) : ℝ)))]
    have hInv : Real.exp ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
      rw [Real.exp_neg] at hLeE
      have h1' := inv_anti₀ (div_pos hmPos hm1Pos) hLeE
      rwa [inv_inv, inv_div] at h1'
    have hLog := Real.log_le_log (Real.exp_pos _) hInv
    rwa [Real.log_exp] at hLog
  have hTele : ∀ k : ℕ, ∑ r ∈ Finset.Icc (r_min + 1) (r_min + k), (1 : ℝ) / (r : ℝ) ≤
      Real.log (((r_min + k : ℕ) : ℝ)) - Real.log (r_min : ℝ) := by
    intro k; induction k with
    | zero => simp
    | succ d ih =>
      have hIns : Finset.Icc (r_min + 1) (r_min + (d + 1)) =
          insert (r_min + d + 1) (Finset.Icc (r_min + 1) (r_min + d)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIns, Finset.sum_insert (by simp)]
      have hS := hStep (r_min + d) (by omega)
      have hEq : r_min + (d + 1) = r_min + d + 1 := by omega
      rw [hEq]; linarith
  have hRmax : r_max = r_min + (r_max - r_min) := by omega
  have hTail : ∑ r ∈ Finset.Icc (r_min + 1) r_max, (1 : ℝ) / (r : ℝ) ≤
      Real.log ((r_max : ℝ) / (r_min : ℝ)) := by
    rw [Real.log_div (Nat.cast_pos.mpr (by omega)).ne' (Nat.cast_pos.mpr hMin).ne']
    conv_lhs => rw [hRmax]
    simpa only [← hRmax] using hTele (r_max - r_min)
  linarith

lemma rInfVec_primVec_bounds_of_openBox {n : ℕ} {u : ℤ × ℤ} (hu : u ∈ openBox n) (huNe : u ≠ (0, 0)) :
    1 ≤ rInfVec (primVec u) ∧ rInfVec (primVec u) ≤ n := by
  have hB := mem_openBox_iff.mp hu
  have hPrim := isPrimitiveVec_primVec huNe
  have hg : 1 ≤ gcdVec u := gcdVec_pos_of_ne_zero huNe
  have h1 : 1 ≤ rInfVec (primVec u) := by
    unfold IsPrimitiveVec at hPrim; unfold rInfVec; by_contra h0
    have ha : (primVec u).1.natAbs = 0 := by omega
    have hb : (primVec u).2.natAbs = 0 := by omega
    rw [ha, hb] at hPrim; simp at hPrim
  have hEq := mul_primVec_eq u
  have hx : u.1.natAbs = gcdVec u * (primVec u).1.natAbs := by
    have := congrArg (fun p : ℤ × ℤ => p.1.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
  have hy : u.2.natAbs = gcdVec u * (primVec u).2.natAbs := by
    have := congrArg (fun p : ℤ × ℤ => p.2.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
  have hInf : gcdVec u * rInfVec (primVec u) = rInfVec u := by
    unfold rInfVec; rw [hx, hy, Nat.mul_max_mul_left]
  have hInfLt : rInfVec u < n := by unfold rInfVec; omega
  have hLe : rInfVec (primVec u) ≤ gcdVec u * rInfVec (primVec u) := Nat.le_mul_of_pos_left _ hg
  exact ⟨h1, by omega⟩

/-- **Estimate (a1)**: `‖K̂_0^φ(ξ)‖ ≤ 12 n² (1 + ln n)` (and identical bound for `K̂_≤^φ`). -/
theorem dft2D_K0Mod_Linfty_le {N n : ℕ} [NeZero N] (hn : 1 ≤ n) (hN : 4 * n ≤ N)
    (E_lo : ℝ) {φ : ℤ × ℤ → ℂ} (hφ : ∀ e, ‖φ e‖ ≤ 1) (ξ : ZMod N × ZMod N) :
    ‖dft2D N (embedTorusC N n (K0Mod n E_lo φ)) ξ‖ ≤ 12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) := by
  calc ‖dft2D N (embedTorusC N n (K0Mod n E_lo φ)) ξ‖
      ≤ ∑ z : ZMod N × ZMod N, ‖embedTorusC N n (K0Mod n E_lo φ) z‖ := dft2D_Linfty_le_L1 _ _
    _ = ∑ w ∈ openBox (2 * n), ‖K0Mod n E_lo φ w‖ := sum_norm_embedTorusC hN _
    _ ≤ ∑ w ∈ openBox (2 * n), K0 n E_lo w := Finset.sum_le_sum fun w _ => norm_K0Mod_le hφ w
    _ = ∑ w ∈ (openBox n).filter (fun u => 1 ≤ rInfVec (primVec u) ∧ rInfVec (primVec u) ≤ n), K0 n E_lo w := by
        symm; refine Finset.sum_subset (fun u hu => by
          have := mem_openBox_iff.mp (Finset.mem_filter.mp hu).1; exact mem_openBox_iff.mpr (by omega)) fun w _ hwNot => ?_
        by_cases hB : w.1.natAbs < n ∧ w.2.natAbs < n
        · by_cases h0 : w = (0, 0)
          · subst h0; unfold K0; simp
          · exact absurd (Finset.mem_filter.mpr ⟨mem_openBox_iff.mpr hB, rInfVec_primVec_bounds_of_openBox (mem_openBox_iff.mpr hB) h0⟩) hwNot
        · exact K0_eq_zero_of_not_box hB
    _ ≤ 12 * (n : ℝ) ^ 2 * ∑ r ∈ Finset.Icc 1 n, (1 : ℝ) / (r : ℝ) := L1_K_shell_le n 1 n le_rfl E_lo
    _ ≤ 12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left (harmonic_sum_le hn) (by positivity)

theorem dft2D_K_leMod_Linfty_le {N n : ℕ} [NeZero N] (hn : 1 ≤ n) (hN : 4 * n ≤ N)
    (E_lo E_max : ℝ) {φ : ℤ × ℤ → ℂ} (hφ : ∀ e, ‖φ e‖ ≤ 1) (ξ : ZMod N × ZMod N) :
    ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) ξ‖ ≤ 12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) := by
  calc ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) ξ‖
      ≤ ∑ z : ZMod N × ZMod N, ‖embedTorusC N n (K_leMod n E_lo E_max φ) z‖ := dft2D_Linfty_le_L1 _ _
    _ = ∑ w ∈ openBox (2 * n), ‖K_leMod n E_lo E_max φ w‖ := sum_norm_embedTorusC hN _
    _ ≤ ∑ w ∈ openBox (2 * n), K0 n E_lo w := Finset.sum_le_sum fun w _ =>
        le_trans (norm_K_leMod_le hφ w) (by unfold K_le; split_ifs; exact le_rfl; exact K0_nonneg _ _ _)
    _ ≤ 12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) := by
        have hEq : ∑ w ∈ openBox (2 * n), K0 n E_lo w =
            ∑ w ∈ (openBox n).filter (fun u => 1 ≤ rInfVec (primVec u) ∧ rInfVec (primVec u) ≤ n), K0 n E_lo w := by
          symm; refine Finset.sum_subset (fun u hu => by
            have := mem_openBox_iff.mp (Finset.mem_filter.mp hu).1; exact mem_openBox_iff.mpr (by omega)) fun w _ hwNot => ?_
          by_cases hB : w.1.natAbs < n ∧ w.2.natAbs < n
          · by_cases h0 : w = (0, 0)
            · subst h0; unfold K0; simp
            · exact absurd (Finset.mem_filter.mpr ⟨mem_openBox_iff.mpr hB, rInfVec_primVec_bounds_of_openBox (mem_openBox_iff.mpr hB) h0⟩) hwNot
          · exact K0_eq_zero_of_not_box hB
        rw [hEq]
        exact le_trans (L1_K_shell_le n 1 n le_rfl E_lo) (mul_le_mul_of_nonneg_left (harmonic_sum_le hn) (by positivity))

/-- **Estimate (a2)**: Sharp steep `L^∞` bound `‖K̂_>^φ(ξ)‖ ≤ 12 n² (1 / E_max + ln(n / E_max))`
    for ALL `1 ≤ E_max ≤ n`! -/
theorem dft2D_K_gtMod_Linfty_le {N n : ℕ} [NeZero N] (hN : 4 * n ≤ N)
    {E_lo E_max : ℝ} (hE1 : 1 ≤ E_max) (hEn : E_max ≤ (n : ℝ))
    {φ : ℤ × ℤ → ℂ} (hφ : ∀ e, ‖φ e‖ ≤ 1) (ξ : ZMod N × ZMod N) :
    ‖dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ)) ξ‖ ≤
      12 * (n : ℝ) ^ 2 * (1 / E_max + Real.log ((n : ℝ) / E_max)) := by
  set r_min : ℕ := Nat.floor E_max + 1
  have hrMin1 : 1 ≤ r_min := by omega
  have hrMinGt : E_max < (r_min : ℝ) := by dsimp [r_min]; push_cast; exact Nat.lt_floor_add_one E_max
  have hEPos : 0 < E_max := by linarith
  by_cases hrLeN : r_min ≤ n
  · calc ‖dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ)) ξ‖
        ≤ ∑ z : ZMod N × ZMod N, ‖embedTorusC N n (K_gtMod n E_lo E_max φ) z‖ := dft2D_Linfty_le_L1 _ _
      _ = ∑ w ∈ openBox (2 * n), ‖K_gtMod n E_lo E_max φ w‖ := sum_norm_embedTorusC hN _
      _ ≤ ∑ w ∈ openBox (2 * n), K_gt n E_lo E_max w := Finset.sum_le_sum fun w _ => norm_K_gtMod_le hφ w
      _ ≤ ∑ w ∈ (openBox n).filter (fun u => r_min ≤ rInfVec (primVec u) ∧ rInfVec (primVec u) ≤ n), K0 n E_lo w := by
          have hSub : ∑ w ∈ openBox (2 * n), K_gt n E_lo E_max w =
              ∑ w ∈ (openBox n).filter (fun u => r_min ≤ rInfVec (primVec u) ∧ rInfVec (primVec u) ≤ n), K_gt n E_lo E_max w := by
            symm; refine Finset.sum_subset (fun u hu => by
              have := mem_openBox_iff.mp (Finset.mem_filter.mp hu).1; exact mem_openBox_iff.mpr (by omega)) fun w _ hwNot => ?_
            unfold K_gt; split_ifs with hGt
            · by_cases hB : w.1.natAbs < n ∧ w.2.natAbs < n
              · by_cases h0 : w = (0, 0)
                · subst h0; unfold K0; simp
                · have hR := rInfVec_primVec_bounds_of_openBox (mem_openBox_iff.mpr hB) h0
                  have hGeMin : r_min ≤ rInfVec (primVec w) := by
                    have hFl : Nat.floor E_max < rInfVec (primVec w) := (Nat.floor_lt hEPos.le).mpr hGt
                    omega
                  exact absurd (Finset.mem_filter.mpr ⟨mem_openBox_iff.mpr hB, hGeMin, hR.2⟩) hwNot
              · exact K0_eq_zero_of_not_box hB
            · rfl
          rw [hSub]; exact Finset.sum_le_sum fun w _ => by unfold K_gt; split_ifs; exact le_rfl; exact K0_nonneg _ _ _
      _ ≤ 12 * (n : ℝ) ^ 2 * ∑ r ∈ Finset.Icc r_min n, (1 : ℝ) / (r : ℝ) := L1_K_shell_le n r_min n hrMin1 E_lo
      _ ≤ 12 * (n : ℝ) ^ 2 * (1 / (r_min : ℝ) + Real.log ((n : ℝ) / (r_min : ℝ))) :=
          mul_le_mul_of_nonneg_left (harmonic_shell_sum_le hrMin1 hrLeN) (by positivity)
      _ ≤ 12 * (n : ℝ) ^ 2 * (1 / E_max + Real.log ((n : ℝ) / E_max)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact one_div_le_one_div_of_le hEPos hrMinGt.le
          · exact Real.log_le_log (div_pos (by linarith) (by positivity))
              (div_le_div_of_nonneg_left (by positivity) hEPos hrMinGt.le)
  · -- When `n < r_min`, `K_gt ≡ 0` identically on `openBox n`!
    have hZero : ∀ w ∈ openBox (2 * n), K_gtMod n E_lo E_max φ w = 0 := fun w _ => by
      unfold K_gtMod K_gt; split_ifs with hGt
      · by_cases hB : w.1.natAbs < n ∧ w.2.natAbs < n
        · by_cases h0 : w = (0, 0)
          · subst h0; unfold K0; simp
          · have hR := (rInfVec_primVec_bounds_of_openBox (mem_openBox_iff.mpr hB) h0).2
            have hFl : Nat.floor E_max < rInfVec (primVec w) := (Nat.floor_lt hEPos.le).mpr hGt
            omega
        · rw [K0_eq_zero_of_not_box hB]; simp
      · simp
    have hDft0 : dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ)) ξ = 0 := by
      have hEmb0 : embedTorusC N n (K_gtMod n E_lo E_max φ) = fun _ => 0 := funext fun z => by
        unfold embedTorusC; exact Finset.sum_eq_zero fun w hw => by rw [hZero w hw]; simp
      rw [hEmb0]; unfold dft2D; simp
    rw [hDft0, norm_zero]
    have hLog0 : 0 ≤ Real.log ((n : ℝ) / E_max) := Real.log_nonneg ((one_le_div hEPos).mpr hEn)
    positivity

/-! #### Estimate (b): Modulated Non-Collinear `L²` Parseval & Collinear `L^∞` Bounds -/

/-- **Estimate (b1)**: Modulated non-collinear `L²` Parseval bound `O(n^{6 + o(1)})`! -/
theorem L2_block2LeMod_parseval {N n K : ℕ} [NeZero N] (hn : 1 ≤ n)
    (hN : 4 * n ≤ N) (hK : 2 * (4 * n) ≤ 2 ^ K) (E_lo E_max : ℝ)
    {φ₁ φ₂ : ℤ × ℤ → ℂ} (hφ₁ : ∀ e, ‖φ₁ e‖ ≤ 1) (hφ₂ : ∀ e, ‖φ₂ e‖ ≤ 1)
    (R S : ZMod N × ZMod N) :
    ((1 : ℝ) / ((N : ℝ) ^ 2)) *
      ∑ ξ : ZMod N × ZMod N,
        ‖dft2D N (embedTorusC N n (block2ModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R S)) ξ‖ ^ 2 ≤
      (16 * (n : ℝ) ^ 2) * (250 * (n : ℝ) ^ 2 * (K : ℝ) ^ 2 * (tauMax (4 * (4 * n) ^ 2) : ℝ)) ^ 2 := by
  rw [parseval_2D, sum_normSq_embedTorusC hN]
  have hPt : ∀ w ∈ openBox (2 * n),
      ‖block2ModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R S w‖ ^ 2 ≤
        (convNoncolZ n (K_le n E_lo E_max) (K_le n E_lo E_max) w) ^ 2 := fun w _ => by
    have hNorm : ‖block2ModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R S w‖ ≤
        convNoncolZ n (K_le n E_lo E_max) (K_le n E_lo E_max) w := by
      unfold block2ModZ convNoncolZ
      calc ‖∑ u ∈ openBox n, _‖
          ≤ ∑ u ∈ openBox n, ‖if det2 u (w.1 - u.1, w.2 - u.2) ≠ 0 then
              (K_leMod n E_lo E_max φ₁ u * chi2D N R (toTorus N u)) *
              (K_leMod n E_lo E_max φ₂ (w.1 - u.1, w.2 - u.2) * chi2D N S (toTorus N (w.1 - u.1, w.2 - u.2))) else 0‖ :=
            norm_sum_le _ _
        _ ≤ ∑ u ∈ openBox n, if det2 u (w.1 - u.1, w.2 - u.2) ≠ 0 then
              K_le n E_lo E_max u * K_le n E_lo E_max (w.1 - u.1, w.2 - u.2) else 0 := by
            refine Finset.sum_le_sum fun u _ => ?_
            split_ifs
            · rw [norm_mul, norm_mul, norm_mul, norm_chi2D, norm_chi2D, mul_one, mul_one]
              exact mul_le_mul (norm_K_leMod_le hφ₁ u) (norm_K_leMod_le hφ₂ _) (norm_nonneg _) (K_le_nonneg _ _ _ _)
            · simp
        _ ≤ ∑ u ∈ intBox n, if det2 u (w.1 - u.1, w.2 - u.2) ≠ 0 then
              K_le n E_lo E_max u * K_le n E_lo E_max (w.1 - u.1, w.2 - u.2) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => by
              split_ifs; exact mul_nonneg (K_le_nonneg _ _ _ _) (K_le_nonneg _ _ _ _); exact le_rfl
    exact pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  calc ∑ w ∈ openBox (2 * n), ‖block2ModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R S w‖ ^ 2
      ≤ ∑ w ∈ openBox (2 * n), (convNoncolZ n (K_le n E_lo E_max) (K_le n E_lo E_max) w) ^ 2 := Finset.sum_le_sum hPt
    _ = ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N,
          ‖dft2D N (embedTorus N n (convNoncolZ n (K_le n E_lo E_max) (K_le n E_lo E_max))) ξ‖ ^ 2 := by
        rw [parseval_2D, sum_normSq_embedTorus hN]
    _ ≤ _ := L2_K2_le_noncol_parseval hn hN hK E_lo E_max

/-- **Estimate (b2)**: Modulated collinear `L^∞` bound `‖B̂_{>,∥}(ξ)‖ ≤ 48 n⁴ / E_max²`! -/
theorem Linfty_block2GtColMod_le {N n : ℕ} [NeZero N] (hn : 1 ≤ n) (hN : 4 * n ≤ N)
    {E_lo E_max : ℝ} (hE1 : 1 ≤ E_max)
    {φ₁ φ₂ : ℤ × ℤ → ℂ} (hφ₁ : ∀ e, ‖φ₁ e‖ ≤ 1) (hφ₂ : ∀ e, ‖φ₂ e‖ ≤ 1)
    (R S ξ : ZMod N × ZMod N) :
    ‖dft2D N (embedTorusC N n (block2ColModZ N n (K_gtMod n E_lo E_max φ₁) (K_gtMod n E_lo E_max φ₂) R S)) ξ‖ ≤
      48 * (n : ℝ) ^ 4 / E_max ^ 2 := by
  have hGtLe : ∀ u, K_gt n E_lo E_max u ≤ K0 n E_max u := fun u => by
    unfold K_gt K0; split_ifs with h1 h2 h3
    · exact le_rfl
    · exact absurd ⟨h1, h2.2⟩ h3
    · positivity
    · exact le_rfl
    · positivity
    · exact le_rfl
  calc ‖dft2D N (embedTorusC N n (block2ColModZ N n (K_gtMod n E_lo E_max φ₁) (K_gtMod n E_lo E_max φ₂) R S)) ξ‖
      ≤ ∑ z : ZMod N × ZMod N, ‖embedTorusC N n (block2ColModZ N n (K_gtMod n E_lo E_max φ₁) (K_gtMod n E_lo E_max φ₂) R S) z‖ :=
        dft2D_Linfty_le_L1 _ _
    _ = ∑ w ∈ openBox (2 * n), ‖block2ColModZ N n (K_gtMod n E_lo E_max φ₁) (K_gtMod n E_lo E_max φ₂) R S w‖ :=
        sum_norm_embedTorusC hN _
    _ ≤ ∑ w ∈ openBox (2 * n), convColZ n (K0 n E_max) (K0 n E_max) w := by
        refine Finset.sum_le_sum fun w _ => ?_
        unfold block2ColModZ convColZ
        calc ‖∑ u ∈ openBox n, _‖
            ≤ ∑ u ∈ openBox n, ‖if det2 u (w.1 - u.1, w.2 - u.2) = 0 then
                (K_gtMod n E_lo E_max φ₁ u * chi2D N R (toTorus N u)) *
                (K_gtMod n E_lo E_max φ₂ (w.1 - u.1, w.2 - u.2) * chi2D N S (toTorus N (w.1 - u.1, w.2 - u.2))) else 0‖ :=
              norm_sum_le _ _
          _ ≤ ∑ u ∈ openBox n, if det2 u (w.1 - u.1, w.2 - u.2) = 0 then
                K0 n E_max u * K0 n E_max (w.1 - u.1, w.2 - u.2) else 0 := by
              refine Finset.sum_le_sum fun u _ => ?_
              split_ifs
              · rw [norm_mul, norm_mul, norm_mul, norm_chi2D, norm_chi2D, mul_one, mul_one]
                exact mul_le_mul (le_trans (norm_K_gtMod_le hφ₁ u) (hGtLe u))
                  (le_trans (norm_K_gtMod_le hφ₂ _) (hGtLe _)) (norm_nonneg _) (K0_nonneg _ _ _)
              · simp
          _ ≤ ∑ u ∈ intBox n, if det2 u (w.1 - u.1, w.2 - u.2) = 0 then
                K0 n E_max u * K0 n E_max (w.1 - u.1, w.2 - u.2) else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => by
                split_ifs; exact mul_nonneg (K0_nonneg _ _ _) (K0_nonneg _ _ _); exact le_rfl
    _ ≤ 48 * (n : ℝ) ^ 4 / E_max ^ 2 := L1_K2_col_bound n hn hE1

/-- Same collinear `L^∞` bound for `B_{≤,∥}` using `E_lo ≥ 1`: `‖B̂_{≤,∥}(ξ)‖ ≤ 48 n⁴ / E_lo²`! -/
theorem Linfty_block2LeColMod_le {N n : ℕ} [NeZero N] (hn : 1 ≤ n) (hN : 4 * n ≤ N)
    {E_lo E_max : ℝ} (hE1 : 1 ≤ E_lo)
    {φ₁ φ₂ : ℤ × ℤ → ℂ} (hφ₁ : ∀ e, ‖φ₁ e‖ ≤ 1) (hφ₂ : ∀ e, ‖φ₂ e‖ ≤ 1)
    (R S ξ : ZMod N × ZMod N) :
    ‖dft2D N (embedTorusC N n (block2ColModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R S)) ξ‖ ≤
      48 * (n : ℝ) ^ 4 / E_lo ^ 2 := by
  have hLe0 : ∀ u, K_le n E_lo E_max u ≤ K0 n E_lo u := fun u => by
    unfold K_le; split_ifs; exact le_rfl; exact K0_nonneg _ _ _
  calc ‖dft2D N (embedTorusC N n (block2ColModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R S)) ξ‖
      ≤ ∑ z : ZMod N × ZMod N, ‖embedTorusC N n (block2ColModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R S) z‖ :=
        dft2D_Linfty_le_L1 _ _
    _ = ∑ w ∈ openBox (2 * n), ‖block2ColModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R S w‖ :=
        sum_norm_embedTorusC hN _
    _ ≤ ∑ w ∈ openBox (2 * n), convColZ n (K0 n E_lo) (K0 n E_lo) w := by
        refine Finset.sum_le_sum fun w _ => ?_
        unfold block2ColModZ convColZ
        calc ‖∑ u ∈ openBox n, _‖
            ≤ ∑ u ∈ openBox n, ‖if det2 u (w.1 - u.1, w.2 - u.2) = 0 then
                (K_leMod n E_lo E_max φ₁ u * chi2D N R (toTorus N u)) *
                (K_leMod n E_lo E_max φ₂ (w.1 - u.1, w.2 - u.2) * chi2D N S (toTorus N (w.1 - u.1, w.2 - u.2))) else 0‖ :=
              norm_sum_le _ _
          _ ≤ ∑ u ∈ openBox n, if det2 u (w.1 - u.1, w.2 - u.2) = 0 then
                K0 n E_lo u * K0 n E_lo (w.1 - u.1, w.2 - u.2) else 0 := by
              refine Finset.sum_le_sum fun u _ => ?_
              split_ifs
              · rw [norm_mul, norm_mul, norm_mul, norm_chi2D, norm_chi2D, mul_one, mul_one]
                exact mul_le_mul (le_trans (norm_K_leMod_le hφ₁ u) (hLe0 u))
                  (le_trans (norm_K_leMod_le hφ₂ _) (hLe0 _)) (norm_nonneg _) (K0_nonneg _ _ _)
              · simp
          _ ≤ ∑ u ∈ intBox n, if det2 u (w.1 - u.1, w.2 - u.2) = 0 then
                K0 n E_lo u * K0 n E_lo (w.1 - u.1, w.2 - u.2) else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => by
                split_ifs; exact mul_nonneg (K0_nonneg _ _ _) (K0_nonneg _ _ _); exact le_rfl
    _ ≤ 48 * (n : ℝ) ^ 4 / E_lo ^ 2 := L1_K2_col_bound n hn hE1

/-- `L^∞` bound for `B_leMod`: `‖B̂_≤(ξ)‖ ≤ (12 n² (1 + ln n))² + 48 n⁴ / E_lo²` (or direct `L¹ ≤ (12 n² (1 + ln n))²`). -/
theorem Linfty_block2LeMod_le {N n : ℕ} [NeZero N] (hn : 1 ≤ n) (hN : 4 * n ≤ N)
    {E_lo E_max : ℝ} (hE1 : 1 ≤ E_lo)
    {φ₁ φ₂ : ℤ × ℤ → ℂ} (hφ₁ : ∀ e, ‖φ₁ e‖ ≤ 1) (hφ₂ : ∀ e, ‖φ₂ e‖ ≤ 1)
    (R S ξ : ZMod N × ZMod N) :
    ‖dft2D N (embedTorusC N n (block2ModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R S)) ξ‖ ≤
      (12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 2 + 48 * (n : ℝ) ^ 4 / E_lo ^ 2 := by
  rw [dft2D_block2LeMod_exact hN E_lo E_max φ₁ φ₂ R S ξ]
  have h1 := dft2D_K_leMod_Linfty_le hn hN E_lo E_max hφ₁ (ξ - R)
  have h2 := dft2D_K_leMod_Linfty_le hn hN E_lo E_max hφ₂ (ξ - S)
  have h3 := Linfty_block2LeColMod_le (E_max := E_max) hn hN hE1 hφ₁ hφ₂ R S ξ
  have hMul : ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₁)) (ξ - R) *
      dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₂)) (ξ - S)‖ ≤
      (12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 2 := by
    rw [norm_mul, sq]
    exact mul_le_mul h1 h2 (norm_nonneg _) (by have := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ)); positivity)
  linarith [norm_sub_le
    (dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₁)) (ξ - R) *
      dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₂)) (ξ - S))
    (dft2D N (embedTorusC N n (block2ColModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R S)) ξ)]

/-! #### Estimate (c): Exact Steep `L⁴` Parseval Bound (`∑ τ(d)² / d² ≤ 16`) -/

lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  induction N with
  | zero => simp
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; norm_num
    · have hIns : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      -- Stronger inductive invariant: `∑_{k=1}^m 1/k² ≤ 2 - 1/m` for `m ≥ 1`!
      have hStrong : ∀ M : ℕ, 1 ≤ M → ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (M : ℝ) := by
        intro M; induction M with
        | zero => intro h; omega
        | succ d ihd =>
          intro _
          by_cases hd0 : d = 0
          · subst hd0; norm_num
          · have hd1 : 1 ≤ d := by omega
            have hI : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp)]
            have hStep : (1 : ℝ) / (((d + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ) := by
              have hdP : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
              have hd1P : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
              rw [div_sub_div _ _ hdP.ne' hd1P.ne', div_le_div_iff₀ (sq_pos_of_pos hd1P) (mul_pos hdP hd1P)]
              push_cast; nlinarith
            linarith [ihd hd1]
      have hM := hStrong (m + 1) (by omega)
      have hP : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      linarith

/-- Elementary `L²` divisor sum bound: `∑_{g=1}^N τ(g)² / g² ≤ 16` (ZERO prime factorization!). -/
theorem sum_tau_sq_div_sq_le_16 (N : ℕ) :
    ∑ g ∈ Finset.Icc 1 N, ((g.divisors.card : ℝ) ^ 2) / ((g : ℝ) ^ 2) ≤ 16 := by
  have hStep1 : ∑ g ∈ Finset.Icc 1 N, ((g.divisors.card : ℝ) ^ 2) / ((g : ℝ) ^ 2) =
      ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
        ∑ g ∈ Finset.Icc 1 N, if p.1 ∣ g ∧ p.2 ∣ g then (1 : ℝ) / ((g : ℝ) ^ 2) else 0 := by
    have hPerG : ∀ g ∈ Finset.Icc 1 N,
        ((g.divisors.card : ℝ) ^ 2) / ((g : ℝ) ^ 2) =
        ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, if p.1 ∣ g ∧ p.2 ∣ g then (1 : ℝ) / ((g : ℝ) ^ 2) else 0 := by
      intro g hg
      rcases Finset.mem_Icc.mp hg with ⟨hg1, hgN⟩
      have hSub : g.divisors ×ˢ g.divisors ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
        intro p hp; rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h1,
          le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors h1)) hgN⟩,
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h2,
          le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors h2)) hgN⟩⟩
      have hFilt : (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 ∣ g ∧ p.2 ∣ g) = g.divisors ×ˢ g.divisors := by
        ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, by omega⟩, ⟨h2, by omega⟩⟩
        · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
          have hp1 := Nat.pos_of_dvd_of_pos h1 (by omega)
          have hp2 := Nat.pos_of_dvd_of_pos h2 (by omega)
          exact ⟨⟨⟨hp1, le_trans (Nat.le_of_dvd (by omega) h1) hgN⟩, ⟨hp2, le_trans (Nat.le_of_dvd (by omega) h2) hgN⟩⟩, h1, h2⟩
      rw [← Finset.sum_filter, hFilt, Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]; ring
    rw [Finset.sum_congr rfl hPerG, Finset.sum_comm]
  rw [hStep1]
  have hPerP : ∀ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      (∑ g ∈ Finset.Icc 1 N, if p.1 ∣ g ∧ p.2 ∣ g then (1 : ℝ) / ((g : ℝ) ^ 2) else 0) ≤
        2 / ((Nat.lcm p.1 p.2 : ℝ) ^ 2) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have ha1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hp1).1
    have hb1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hp2).1
    set L := Nat.lcm p.1 p.2
    have hLPos : 0 < L := Nat.lcm_pos ha1 hb1
    rw [← Finset.sum_filter]
    set S := (Finset.Icc 1 N).filter (fun g => p.1 ∣ g ∧ p.2 ∣ g)
    have hInj : Set.InjOn (fun g => g / L) S := fun g₁ hg₁ g₂ hg₂ hEq => by
      dsimp only at hEq
      have h1 : L ∣ g₁ := Nat.lcm_dvd (Finset.mem_filter.mp hg₁).2.1 (Finset.mem_filter.mp hg₁).2.2
      have h2 : L ∣ g₂ := Nat.lcm_dvd (Finset.mem_filter.mp hg₂).2.1 (Finset.mem_filter.mp hg₂).2.2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hEq]
    have hSub : S.image (fun g => g / L) ⊆ Finset.Icc 1 N := fun m hm => by
      rcases Finset.mem_image.mp hm with ⟨g, hg, rfl⟩
      have hgB := Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1
      have hDvd : L ∣ g := Nat.lcm_dvd (Finset.mem_filter.mp hg).2.1 (Finset.mem_filter.mp hg).2.2
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hDvd) hLPos, le_trans (Nat.div_le_self g L) hgB.2⟩
    have hEqS : ∑ g ∈ S, (1 : ℝ) / ((g : ℝ) ^ 2) =
        (1 / ((L : ℝ) ^ 2)) * ∑ g ∈ S, (1 : ℝ) / (((g / L : ℕ) : ℝ) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g hg => ?_
      have hDvd : L ∣ g := Nat.lcm_dvd (Finset.mem_filter.mp hg).2.1 (Finset.mem_filter.mp hg).2.2
      have hMul : (g : ℝ) = (L : ℝ) * ((g / L : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hDvd).symm
      rw [hMul]; ring
    rw [hEqS, ← Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / ((m : ℝ) ^ 2)) (fun x hx y hy h => hInj hx hy h)]
    calc (1 / ((L : ℝ) ^ 2)) * ∑ m ∈ S.image (fun g => g / L), (1 : ℝ) / ((m : ℝ) ^ 2)
        ≤ (1 / ((L : ℝ) ^ 2)) * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / ((m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)) (by positivity)
      _ ≤ (1 / ((L : ℝ) ^ 2)) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two N) (by positivity)
      _ = 2 / ((L : ℝ) ^ 2) := by ring
  -- Bound `∑_{a, b ∈ Icc 1 N} 1 / lcm(a, b)² ≤ (∑_{d=1}^N 1/d²)³ ≤ 8` via `(a, b) ↦ (gcd a b, a / gcd a b, b / gcd a b)`:
  let φ : ℕ × ℕ → (ℕ × ℕ) × ℕ := fun p => ((Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2), p.2 / Nat.gcd p.1 p.2)
  have hInjφ : ∀ p₁ ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, ∀ p₂ ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, φ p₁ = φ p₂ → p₁ = p₂ :=
    fun p₁ _ p₂ _ hEq => by
      have hg : Nat.gcd p₁.1 p₁.2 = Nat.gcd p₂.1 p₂.2 := congrArg (fun x => x.1.1) hEq
      have hu : p₁.1 / Nat.gcd p₁.1 p₁.2 = p₂.1 / Nat.gcd p₂.1 p₂.2 := congrArg (fun x => x.1.2) hEq
      have hv : p₁.2 / Nat.gcd p₁.1 p₁.2 = p₂.2 / Nat.gcd p₂.1 p₂.2 := congrArg Prod.snd hEq
      ext
      · rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2), ← Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2), hu, hg]
      · rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2), ← Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2), hv, hg]
  have hSubφ : (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).image φ ⊆ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ Finset.Icc 1 N := by
    intro t ht; rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_Icc.mp hp1 with ⟨ha1, haN⟩; rcases Finset.mem_Icc.mp hp2 with ⟨hb1, hbN⟩
    have hgPos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 ha1
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hgPos, le_trans (Nat.gcd_le_left p.2 ha1) haN⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.gcd_le_left p.2 ha1) hgPos, le_trans (Nat.div_le_self _ _) haN⟩⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.gcd_le_right p.1 hb1) hgPos, le_trans (Nat.div_le_self _ _) hbN⟩⟩
  have hLcmEq : ∀ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℝ) ^ 2) =
        (1 / ((φ p).1.1 : ℝ) ^ 2) * (1 / ((φ p).1.2 : ℝ) ^ 2) * (1 / ((φ p).2 : ℝ) ^ 2) := by
    intro p hp
    have hgPos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
    have hMul : Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 = p.1 * p.2 := Nat.gcd_mul_lcm p.1 p.2
    have hLcmNat : Nat.lcm p.1 p.2 = Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2) := by
      apply Nat.eq_of_mul_eq_mul_left hgPos
      calc Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 = p.1 * p.2 := hMul
        _ = (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2)) * (Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2)) := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2), Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)]
        _ = Nat.gcd p.1 p.2 * (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2)) := by ring
    have hCast : (Nat.lcm p.1 p.2 : ℝ) = ((φ p).1.1 : ℝ) * ((φ p).1.2 : ℝ) * ((φ p).2 : ℝ) := by
      dsimp only [φ]; exact_mod_cast hLcmNat
    rw [hCast]; ring
  have hLcmSum : ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℝ) ^ 2) ≤ 8 := by
    rw [Finset.sum_congr rfl hLcmEq,
        ← Finset.sum_image (f := fun t : (ℕ × ℕ) × ℕ => (1 / (t.1.1 : ℝ) ^ 2) * (1 / (t.1.2 : ℝ) ^ 2) * (1 / (t.2 : ℝ) ^ 2))
          (fun x hx y hy h => hInjφ x hx y hy h)]
    calc _ ≤ ∑ t ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ Finset.Icc 1 N,
              (1 / (t.1.1 : ℝ) ^ 2) * (1 / (t.1.2 : ℝ) ^ 2) * (1 / (t.2 : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hSubφ (fun _ _ _ => by positivity)
      _ = (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) ^ 2)) *
          (∑ u ∈ Finset.Icc 1 N, (1 : ℝ) / ((u : ℝ) ^ 2)) *
          (∑ v ∈ Finset.Icc 1 N, (1 : ℝ) / ((v : ℝ) ^ 2)) := by
            rw [Finset.sum_product, Finset.sum_product]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            congr 1; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ 2 * 2 * 2 := by
            have h2 := sum_inv_sq_le_two N
            have h0 : 0 ≤ ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) ^ 2) := Finset.sum_nonneg fun _ _ => by positivity
            nlinarith
      _ = 8 := by norm_num
  calc _ ≤ ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, 2 / ((Nat.lcm p.1 p.2 : ℝ) ^ 2) := Finset.sum_le_sum hPerP
    _ = 2 * ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℝ) ^ 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 2 * 8 := by linarith
    _ = 16 := by norm_num

lemma one_add_log_le_five_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ 5 * x ^ ((1 : ℝ) / 4) := by
  have hxPos : 0 < x := by linarith
  have hQuarterPos : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hxPos _
  have hGe1 : 1 ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow hx (by norm_num)
  have hLogQ : Real.log (x ^ ((1 : ℝ) / 4)) = ((1 : ℝ) / 4) * Real.log x := Real.log_rpow hxPos _
  have hLe : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) - 1 := Real.log_le_sub_one_of_pos hQuarterPos
  linarith

lemma card_congr_openBox_1d_le {R a : ℕ} (ha : 1 ≤ a) (haLe : a ≤ R)
    (S : Finset ℤ) (hSub : ∀ x ∈ S, x.natAbs < 2 * R)
    (hCong : ∀ x ∈ S, ∀ y ∈ S, (a : ℤ) ∣ y - x) :
    (S.card : ℝ) ≤ 5 * (R : ℝ) / (a : ℝ) := by
  by_cases hNE : S.Nonempty
  · have hSp := card_sub_one_mul_le_span_of_congr hNE a hCong
    have hMx : (S.max' hNE).natAbs < 2 * R := hSub _ (Finset.max'_mem S hNE)
    have hMn : (S.min' hNE).natAbs < 2 * R := hSub _ (Finset.min'_mem S hNE)
    have hDiff : S.max' hNE - S.min' hNE ≤ 4 * (R : ℤ) := by omega
    have hCard1 : 1 ≤ S.card := Finset.card_pos.mpr hNE
    have hNat : (S.card - 1) * a ≤ 4 * R := by omega
    have hMul : S.card * a ≤ 5 * R := by
      have : (S.card - 1) * a + a = S.card * a := by
        calc (S.card - 1) * a + a = (S.card - 1 + 1) * a := by ring
          _ = S.card * a := by rw [Nat.sub_add_cancel hCard1]
      omega
    have haPos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    rw [le_div_iff₀ haPos]
    exact_mod_cast hMul
  · rw [Finset.not_nonempty_iff_eq_empty.mp hNE, Finset.card_empty, Nat.cast_zero]; positivity

lemma card_dyadic_interval_le {L U : ℝ} (hL : 0 < L) (hU : L ≤ U)
    (S : Finset ℕ) (hS : ∀ j ∈ S, L ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < U) :
    (S.card : ℝ) ≤ 1 + 2 * Real.log (U / L) := by
  by_cases hNE : S.Nonempty
  · set j_min := S.min' hNE
    set j_max := S.max' hNE
    have hSub : S ⊆ Finset.Icc j_min j_max := fun j hj =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
    have hMinLeMax : j_min ≤ j_max := Finset.min'_le S j_max (Finset.max'_mem S hNE)
    have hCard : S.card ≤ j_max - j_min + 1 := by
      have h1 := Finset.card_le_card hSub; rw [Nat.card_Icc] at h1; omega
    have hMinB := hS j_min (Finset.min'_mem S hNE)
    have hMaxB := hS j_max (Finset.max'_mem S hNE)
    have hRatio : (2 : ℝ) ^ (j_max - j_min) ≤ U / L := by
      rw [le_div_iff₀ hL]
      calc (2 : ℝ) ^ (j_max - j_min) * L ≤ (2 : ℝ) ^ (j_max - j_min) * (2 : ℝ) ^ j_min :=
            mul_le_mul_of_nonneg_left hMinB.1 (by positivity)
        _ = (2 : ℝ) ^ j_max := by rw [← pow_add, Nat.sub_add_cancel hMinLeMax]
        _ ≤ U := hMaxB.2.le
    have hLog := Real.log_le_log (by positivity) hRatio
    rw [Real.log_pow] at hLog
    have hLog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hE : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hInv : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [Real.exp_neg] at hE
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hE
        rw [inv_inv] at this; norm_num at this; exact this
      have hL2 := Real.log_le_log (Real.exp_pos _) hInv
      rwa [Real.log_exp] at hL2
    have hDiffLe : ((j_max - j_min : ℕ) : ℝ) ≤ 2 * Real.log (U / L) := by
      have := mul_le_mul_of_nonneg_left hLog2 (Nat.cast_nonneg (j_max - j_min))
      linarith
    have hCardR : (S.card : ℝ) ≤ ((j_max - j_min : ℕ) : ℝ) + 1 := by exact_mod_cast hCard
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hNE, Finset.card_empty, Nat.cast_zero]
    have hLog0 : 0 ≤ Real.log (U / L) := Real.log_nonneg ((one_le_div hL).mpr hU)
    linarith

lemma sum_pow_two_Iic_le (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ J := by
  induction J with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- Steep `w = (0, 0)` spike bound: `(K_> * K_>)(0) ≤ 24 n³ / E_max`. -/
theorem convZ_K_gt_zero_le (n : ℕ) {E_lo E_max : ℝ} (hE1 : 1 ≤ E_max) :
    convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) (0, 0) ≤ 24 * (n : ℝ) ^ 3 / E_max := by
  have hNegEq : ∀ u : ℤ × ℤ, K_gt n E_lo E_max (0 - u.1, 0 - u.2) = K_gt n E_lo E_max u := fun u => by
    have hR : rInfVec (primVec (0 - u.1, 0 - u.2)) = rInfVec (primVec u) := by
      by_cases hu0 : u = (0, 0)
      · subst hu0; simp
      · refine parallel_same_rInfPrim (fun h => hu0 ?_) hu0 (by unfold det2; ring)
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        dsimp only at h1 h2; ext <;> omega
    unfold K_gt K0; rw [hR]
    have hEq0 : ((-u.1, -u.2) ≠ (0, 0)) ↔ (u ≠ (0, 0)) := by
      constructor <;> intro h h0 <;> apply h <;>
        [exact Prod.ext (by have := congrArg Prod.fst h0; dsimp at this; omega) (by have := congrArg Prod.snd h0; dsimp at this; omega);
         exact Prod.ext (by have := congrArg Prod.fst h0; dsimp at this; omega) (by have := congrArg Prod.snd h0; dsimp at this; omega)]
    simp only [zero_sub, Int.natAbs_neg, hEq0]
  set r_min : ℕ := Nat.ceil E_max
  have hrMin1 : 1 ≤ r_min := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  set U := (openBox n).filter (fun u => u ≠ (0, 0) ∧ r_min ≤ rInfVec (primVec u) ∧ rInfVec (primVec u) ≤ n)
  have hSub : convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) (0, 0) =
      ∑ u ∈ U, (K_gt n E_lo E_max u) ^ 2 := by
    unfold convZ; simp_rw [hNegEq, ← sq]
    symm; refine Finset.sum_subset (fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1) fun u _ huNot => ?_
    unfold K_gt K0; split_ifs with h1 h2
    · exfalso
      have hB := mem_openBox_iff.mpr ⟨h2.2.2.1, h2.2.2.2⟩
      have hR := rInfVec_primVec_bounds_of_openBox hB h2.2.1
      have hGe : r_min ≤ rInfVec (primVec u) := Nat.ceil_le.mpr h1.le
      exact huNot (Finset.mem_filter.mpr ⟨hB, h2.2.1, hGe, hR.2⟩)
    · simp
    · simp
  rw [hSub]
  have hPart : U = (Finset.Icc r_min n).biUnion (fun r => U.filter fun u => rInfVec (primVec u) = r) := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · intro hu; have huF := Finset.mem_filter.mp hu; exact ⟨rInfVec (primVec u), ⟨huF.2.2.1, huF.2.2.2⟩, hu, rfl⟩
    · rintro ⟨_, _, hu, _⟩; exact hu
  have hDisj : (Finset.Icc r_min n : Set ℕ).PairwiseDisjoint (fun r => U.filter fun u => rInfVec (primVec u) = r) := by
    intro r₁ _ r₂ _ hne; show Disjoint _ _; rw [Finset.disjoint_left]
    intro u h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  conv_lhs => rw [hPart]
  rw [Finset.sum_biUnion hDisj]
  have hPerR : ∀ r ∈ Finset.Icc r_min n,
      ∑ u ∈ U.filter (fun u => rInfVec (primVec u) = r), (K_gt n E_lo E_max u) ^ 2 ≤
        12 * (n : ℝ) ^ 3 * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by
    intro r hr
    have hr1 : 1 ≤ r := le_trans hrMin1 (Finset.mem_Icc.mp hr).1
    have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    set Ur := U.filter (fun u => rInfVec (primVec u) = r)
    set Er := (intBox r).filter (fun e => rInfVec e = r)
    have hUrSub : Ur ⊆ Er.biUnion (fun e => (openBox n).filter fun u => u ≠ (0, 0) ∧ primVec u = e) := by
      intro u hu
      have huF := Finset.mem_filter.mp hu
      have huU := Finset.mem_filter.mp huF.1
      refine Finset.mem_biUnion.mpr ⟨primVec u, Finset.mem_filter.mpr ⟨?_, huF.2⟩, Finset.mem_filter.mpr ⟨huU.1, huU.2.1, rfl⟩⟩
      simp only [intBox, Finset.mem_product, Finset.mem_Icc]; unfold rInfVec at huF; omega
    have hCardUr : (Ur.card : ℝ) ≤ 12 * (n : ℝ) := by
      have hNat : Ur.card ≤ ∑ e ∈ Er, ((openBox n).filter fun u => u ≠ (0, 0) ∧ primVec u = e).card :=
        le_trans (Finset.card_le_card hUrSub) Finset.card_biUnion_le
      calc (Ur.card : ℝ)
          ≤ ∑ e ∈ Er, (((openBox n).filter fun u => u ≠ (0, 0) ∧ primVec u = e).card : ℝ) := by exact_mod_cast hNat
        _ ≤ ∑ _e ∈ Er, (n : ℝ) / (r : ℝ) := Finset.sum_le_sum fun e he => card_primVec_eq_openBox_le n r hr1 e (Finset.mem_filter.mp he).2
        _ = (Er.card : ℝ) * ((n : ℝ) / (r : ℝ)) := by simp
        _ ≤ (12 * (r : ℝ)) * ((n : ℝ) / (r : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast card_rInfVec_eq_le r hr1) (by positivity)
        _ = 12 * (n : ℝ) := by field_simp [hrPos.ne']
    have hEach : ∀ u ∈ Ur, (K_gt n E_lo E_max u) ^ 2 ≤ ((n : ℝ) / (r : ℝ)) ^ 2 := fun u hu => by
      have hrEq : rInfVec (primVec u) = r := (Finset.mem_filter.mp hu).2
      have hLe : K_gt n E_lo E_max u ≤ (n : ℝ) / (r : ℝ) := by
        unfold K_gt K0; split_ifs; rw [hrEq]; positivity; positivity
      exact pow_le_pow_left₀ (K_gt_nonneg _ _ _ _) hLe 2
    calc ∑ u ∈ Ur, (K_gt n E_lo E_max u) ^ 2
        ≤ ∑ _u ∈ Ur, ((n : ℝ) / (r : ℝ)) ^ 2 := Finset.sum_le_sum hEach
      _ = (Ur.card : ℝ) * ((n : ℝ) / (r : ℝ)) ^ 2 := by simp
      _ ≤ (12 * (n : ℝ)) * ((n : ℝ) / (r : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hCardUr (by positivity)
      _ = 12 * (n : ℝ) ^ 3 * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by ring
  -- Bound `∑_{r ∈ Icc r_min n} 1 / r² ≤ 2 / r_min` by telescoping `1/r² ≤ 1/(r-1) - 1/r`:
  have hTailSq : ∑ r ∈ Finset.Icc r_min n, (1 : ℝ) / ((r : ℝ) ^ 2) ≤ 2 / (r_min : ℝ) := by
    by_cases hRM : r_min ≤ n
    · have hSplit : Finset.Icc r_min n = insert r_min (Finset.Icc (r_min + 1) n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hSplit, Finset.sum_insert (by simp)]
      have hStep : ∀ r ∈ Finset.Icc (r_min + 1) n,
          (1 : ℝ) / ((r : ℝ) ^ 2) ≤ (1 : ℝ) / ((r - 1 : ℕ) : ℝ) - (1 : ℝ) / (r : ℝ) := fun r hr => by
        have hr2 : 2 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
        have hrPos : (0 : ℝ) < (r : ℝ) := by positivity
        have hCast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
        rw [hCast]; have hr1P : 0 < (r : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr2]
        rw [div_sub_div _ _ hr1P.ne' hrPos.ne', div_le_div_iff₀ (sq_pos_of_pos hrPos) (mul_pos hr1P hrPos)]; nlinarith
      have hTele : ∀ k : ℕ, ∑ r ∈ Finset.Icc (r_min + 1) (r_min + k),
          ((1 : ℝ) / ((r - 1 : ℕ) : ℝ) - (1 : ℝ) / (r : ℝ)) = 1 / (r_min : ℝ) - 1 / ((r_min + k : ℕ) : ℝ) := by
        intro k; induction k with
        | zero => simp
        | succ d ih =>
          have hIns : Finset.Icc (r_min + 1) (r_min + (d + 1)) =
              insert (r_min + d + 1) (Finset.Icc (r_min + 1) (r_min + d)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIns, Finset.sum_insert (by simp), ih]
          have h1 : r_min + d + 1 - 1 = r_min + d := by omega
          have h2 : r_min + (d + 1) = r_min + d + 1 := by omega
          rw [h1, h2]; ring
      have hT : ∑ r ∈ Finset.Icc (r_min + 1) n, (1 : ℝ) / ((r : ℝ) ^ 2) ≤ 1 / (r_min : ℝ) := by
        calc _ ≤ ∑ r ∈ Finset.Icc (r_min + 1) n, ((1 : ℝ) / ((r - 1 : ℕ) : ℝ) - (1 : ℝ) / (r : ℝ)) := Finset.sum_le_sum hStep
          _ = 1 / (r_min : ℝ) - 1 / (n : ℝ) := by
              have hnEq : n = r_min + (n - r_min) := by omega
              conv_lhs => rw [hnEq]; rw [hTele (n - r_min), ← hnEq]
          _ ≤ 1 / (r_min : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
      have h1 : (1 : ℝ) / ((r_min : ℝ) ^ 2) ≤ 1 / (r_min : ℝ) := by
        have hr1 : (1 : ℝ) ≤ (r_min : ℝ) := by exact_mod_cast hrMin1
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hrMin1) (by nlinarith)
      linarith [show (1 : ℝ) / (r_min : ℝ) + 1 / (r_min : ℝ) = 2 / (r_min : ℝ) by ring]
    · rw [Finset.Icc_eq_empty (by omega)]; simp; positivity
  calc _ ≤ ∑ r ∈ Finset.Icc r_min n, 12 * (n : ℝ) ^ 3 * ((1 : ℝ) / ((r : ℝ) ^ 2)) := Finset.sum_le_sum hPerR
    _ = 12 * (n : ℝ) ^ 3 * ∑ r ∈ Finset.Icc r_min n, (1 : ℝ) / ((r : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ 12 * (n : ℝ) ^ 3 * (2 / (r_min : ℝ)) := mul_le_mul_of_nonneg_left hTailSq (by positivity)
    _ ≤ 12 * (n : ℝ) ^ 3 * (2 / E_max) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by norm_num) (by linarith) (Nat.le_ceil E_max)) (by positivity)
    _ = 24 * (n : ℝ) ^ 3 / E_max := by ring

set_option maxHeartbeats 400000 in
/-- **Steep Pointwise Convolution Bound (`w ≠ 0`)**:
    When `1 ≤ E_max` and `2 * n ≤ E_max²`, for every `w ∈ openBox (2 * n) \ {(0, 0)}`,
    `(K_> * K_>)(w) ≤ 1200 * n² * (1 + ln(4 n / rInfVec w)) * τ(gcdVec w) * (1 + ln(n / E_max))²`! -/
theorem convZ_K_gt_ne_zero_le (n : ℕ) (hn : 1 ≤ n) {E_lo E_max : ℝ}
    (hE1 : 1 ≤ E_max) (hEn : E_max ≤ (n : ℝ)) (hE2 : 2 * (n : ℝ) ≤ E_max ^ 2)
    (w : ℤ × ℤ) (hw : w ∈ openBox (2 * n)) (hw0 : w ≠ (0, 0)) :
    convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) w ≤
      1200 * (n : ℝ) ^ 2 * (1 + Real.log (4 * (n : ℝ) / (rInfVec w : ℝ))) *
        ((gcdVec w).divisors.card : ℝ) * (1 + Real.log ((n : ℝ) / E_max)) ^ 2 := by
  have hEPos : 0 < E_max := by linarith
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrwPos : 0 < rInfVec w := by
    unfold rInfVec; by_contra h0; apply hw0
    have h1 : w.1.natAbs = 0 := by omega
    have h2 : w.2.natAbs = 0 := by omega
    exact Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2)
  have hrwLt : rInfVec w < 2 * n := by have := mem_openBox_iff.mp hw; unfold rInfVec; omega
  have hLogW0 : 0 ≤ Real.log (4 * (n : ℝ) / (rInfVec w : ℝ)) := by
    have hle : (rInfVec w : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hrwLt.le
    exact Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hrwPos)).mpr (by linarith))
  have hLogG0 : 0 ≤ Real.log ((n : ℝ) / E_max) := Real.log_nonneg ((one_le_div hEPos).mpr hEn)
  set G_max : ℕ := Nat.floor ((n : ℝ) / E_max)
  have hGmax1 : 1 ≤ G_max := (Nat.le_floor_iff (by positivity)).mpr (by rw [Nat.cast_one, one_le_div hEPos]; exact hEn)
  have hGmaxLe : (G_max : ℝ) ≤ (n : ℝ) / E_max := Nat.floor_le (by positivity)
  have h2GLeE : 2 * (G_max : ℝ) ≤ E_max := by
    have h1 : 2 * (G_max : ℝ) ≤ 2 * ((n : ℝ) / E_max) := by linarith
    have h2 : 2 * ((n : ℝ) / E_max) ≤ E_max := by rw [← mul_div_assoc, div_le_iff₀ hEPos]; linarith
    linarith
  set J_max : ℕ := Nat.log 2 n + 1
  -- Support `U` of nonzero terms `u ∈ openBox n` where `K_>(u) * K_>(w - u) > 0`:
  let isAct : ℤ × ℤ → Prop := fun u =>
    u ∈ openBox n ∧ (w.1 - u.1, w.2 - u.2) ∈ openBox n ∧
    u ≠ (0, 0) ∧ (w.1 - u.1, w.2 - u.2) ≠ (0, 0) ∧
    E_max < (rInfVec (primVec u) : ℝ) ∧ E_max < (rInfVec (primVec (w.1 - u.1, w.2 - u.2)) : ℝ)
  set U := (openBox n).filter isAct
  have hConvEq : convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) w =
      ∑ u ∈ U, K_gt n E_lo E_max u * K_gt n E_lo E_max (w.1 - u.1, w.2 - u.2) := by
    unfold convZ; symm
    refine Finset.sum_subset (fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1) fun u _ huNot => ?_
    by_cases h1 : K_gt n E_lo E_max u = 0
    · rw [h1, zero_mul]
    · by_cases h2 : K_gt n E_lo E_max (w.1 - u.1, w.2 - u.2) = 0
      · rw [h2, mul_zero]
      · exfalso
        have hc1 : E_max < (rInfVec (primVec u) : ℝ) ∧ u ≠ (0, 0) ∧ u.1.natAbs < n ∧ u.2.natAbs < n := by
          unfold K_gt K0 at h1; split_ifs at h1 with ha hb; exact ⟨ha, hb.2.1, hb.2.2.1, hb.2.2.2⟩; exact absurd rfl h1; exact absurd rfl h1
        have hc2 : E_max < (rInfVec (primVec (w.1 - u.1, w.2 - u.2)) : ℝ) ∧ (w.1 - u.1, w.2 - u.2) ≠ (0, 0) ∧
            (w.1 - u.1).natAbs < n ∧ (w.2 - u.2).natAbs < n := by
          unfold K_gt K0 at h2; split_ifs at h2 with ha hb; exact ⟨ha, hb.2.1, hb.2.2.1, hb.2.2.2⟩; exact absurd rfl h2; exact absurd rfl h2
        exact huNot (Finset.mem_filter.mpr ⟨mem_openBox_iff.mpr ⟨hc1.2.2.1, hc1.2.2.2⟩,
          mem_openBox_iff.mpr ⟨hc1.2.2.1, hc1.2.2.2⟩, mem_openBox_iff.mpr ⟨hc2.2.2.1, hc2.2.2.2⟩, hc1.2.1, hc2.2.1, hc1.1, hc2.1⟩)
  rw [hConvEq]
  -- Helper: every `u ∈ U` has `gcdVec u ∈ Icc 1 G_max`, `gcdVec (w - u) ∈ Icc 1 G_max`, and `gcd (g₁, g₂) ∣ gcdVec w`:
  have hGcdB : ∀ u ∈ U, 1 ≤ gcdVec u ∧ gcdVec u ≤ G_max ∧
      1 ≤ gcdVec (w.1 - u.1, w.2 - u.2) ∧ gcdVec (w.1 - u.1, w.2 - u.2) ≤ G_max ∧
      Nat.gcd (gcdVec u) (gcdVec (w.1 - u.1, w.2 - u.2)) ∣ gcdVec w := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨huB, hvB, huNe, hvNe, huE, hvE⟩
    have hMulInf : ∀ z : ℤ × ℤ, z ∈ openBox n → z ≠ (0, 0) → E_max < (rInfVec (primVec z) : ℝ) →
        1 ≤ gcdVec z ∧ gcdVec z ≤ G_max := fun z hzB hzNe hzE => by
      have hg1 : 1 ≤ gcdVec z := gcdVec_pos_of_ne_zero hzNe
      have hEq := mul_primVec_eq z
      have hx : z.1.natAbs = gcdVec z * (primVec z).1.natAbs := by
        have := congrArg (fun p : ℤ × ℤ => p.1.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
      have hy : z.2.natAbs = gcdVec z * (primVec z).2.natAbs := by
        have := congrArg (fun p : ℤ × ℤ => p.2.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
      have hInf : gcdVec z * rInfVec (primVec z) = rInfVec z := by unfold rInfVec; rw [hx, hy, Nat.mul_max_mul_left]
      have hLt : rInfVec z < n := by have := mem_openBox_iff.mp hzB; unfold rInfVec; omega
      have hReal : (gcdVec z : ℝ) * E_max < (n : ℝ) := by
        calc (gcdVec z : ℝ) * E_max < (gcdVec z : ℝ) * (rInfVec (primVec z) : ℝ) :=
              mul_lt_mul_of_pos_left hzE (Nat.cast_pos.mpr hg1)
          _ = (rInfVec z : ℝ) := by exact_mod_cast hInf
          _ < (n : ℝ) := by exact_mod_cast hLt
      exact ⟨hg1, (Nat.le_floor_iff (by positivity)).mpr ((le_div_iff₀ hEPos).mpr hReal.le)⟩
    have hb1 := hMulInf u huB huNe huE
    have hb2 := hMulInf (w.1 - u.1, w.2 - u.2) hvB hvNe hvE
    set d := Nat.gcd (gcdVec u) (gcdVec (w.1 - u.1, w.2 - u.2))
    have hd1 : (d : ℤ) ∣ w.1 := by
      have h1 : (d : ℤ) ∣ u.1 := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (gcdVec_dvd_fst u)
      have h2 : (d : ℤ) ∣ w.1 - u.1 := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) (gcdVec_dvd_fst (w.1 - u.1, w.2 - u.2))
      have hEq : w.1 = u.1 + (w.1 - u.1) := by ring
      rw [hEq]; exact dvd_add h1 h2
    have hd2 : (d : ℤ) ∣ w.2 := by
      have h1 : (d : ℤ) ∣ u.2 := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (gcdVec_dvd_snd u)
      have h2 : (d : ℤ) ∣ w.2 - u.2 := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) (gcdVec_dvd_snd (w.1 - u.1, w.2 - u.2))
      have hEq : w.2 = u.2 + (w.2 - u.2) := by ring
      rw [hEq]; exact dvd_add h1 h2
    exact ⟨hb1.1, hb1.2, hb2.1, hb2.2, Nat.dvd_gcd (Int.natCast_dvd.mp hd1) (Int.natCast_dvd.mp hd2)⟩
  -- Core asymmetric bound for ANY fixed `(g₁, g₂)` with `d = gcd(g₁, g₂) ∣ gcdVec w`, restricting to `a₁ * 2^{j₁} ≤ a₂ * 2^{j₂}`:
  let pairs := (Finset.Icc 1 G_max ×ˢ Finset.Icc 1 G_max).filter fun gp => Nat.gcd gp.1 gp.2 ∣ gcdVec w
  have hHalfPair : ∀ (w₀ : ℤ × ℤ), w₀ ∈ openBox (2 * n) → w₀ ≠ (0, 0) →
      ∀ (g₁ g₂ : ℕ), 1 ≤ g₁ → g₁ ≤ G_max → 1 ≤ g₂ → g₂ ≤ G_max → Nat.gcd g₁ g₂ ∣ gcdVec w₀ →
      let d := Nat.gcd g₁ g₂
      let a₁ := g₁ / d
      let a₂ := g₂ / d
      let Uhalf := (openBox n).filter fun u =>
        u ∈ openBox n ∧ (w₀.1 - u.1, w₀.2 - u.2) ∈ openBox n ∧
        u ≠ (0, 0) ∧ (w₀.1 - u.1, w₀.2 - u.2) ≠ (0, 0) ∧
        E_max < (rInfVec (primVec u) : ℝ) ∧ E_max < (rInfVec (primVec (w₀.1 - u.1, w₀.2 - u.2)) : ℝ) ∧
        gcdVec u = g₁ ∧ gcdVec (w₀.1 - u.1, w₀.2 - u.2) = g₂ ∧
        a₁ * 2 ^ (Nat.log 2 (rInfVec (primVec u))) ≤ a₂ * 2 ^ (Nat.log 2 (rInfVec (primVec (w₀.1 - u.1, w₀.2 - u.2))))
      ∑ u ∈ Uhalf, K_gt n E_lo E_max u * K_gt n E_lo E_max (w₀.1 - u.1, w₀.2 - u.2) ≤
        600 * (n : ℝ) ^ 2 * (1 + Real.log (4 * (n : ℝ) / (rInfVec w₀ : ℝ))) / ((a₁ : ℝ) * (a₂ : ℝ)) := by
    intro w₀ hw₀ hw₀0 g₁ g₂ hg1_1 hg1_G hg2_1 hg2_G hdW d a₁ a₂ Uhalf
    have hdPos : 0 < d := Nat.gcd_pos_of_pos_left g₂ hg1_1
    have ha1Pos : 1 ≤ a₁ := Nat.div_pos (Nat.gcd_le_left g₂ hg1_1) hdPos
    have ha2Pos : 1 ≤ a₂ := Nat.div_pos (Nat.gcd_le_right g₁ hg2_1) hdPos
    have hCop : Nat.Coprime a₁ a₂ := Nat.coprime_div_gcd_div_gcd hdPos
    have ha1Le : a₁ ≤ G_max := le_trans (Nat.div_le_self g₁ d) hg1_G
    have ha2Le : a₂ ≤ G_max := le_trans (Nat.div_le_self g₂ d) hg2_G
    have hdMul1 : d * a₁ = g₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left g₁ g₂)
    have hdMul2 : d * a₂ = g₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right g₁ g₂)
    set w' : ℤ × ℤ := (w₀.1 / (d : ℤ), w₀.2 / (d : ℤ))
    have hdw1 : (d : ℤ) * w'.1 = w₀.1 := Int.mul_ediv_cancel' (dvd_trans (Int.natCast_dvd_natCast.mpr hdW) (gcdVec_dvd_fst w₀))
    have hdw2 : (d : ℤ) * w'.2 = w₀.2 := Int.mul_ediv_cancel' (dvd_trans (Int.natCast_dvd_natCast.mpr hdW) (gcdVec_dvd_snd w₀))
    have hrw0Inf : d * rInfVec w' = rInfVec w₀ := by
      have h1 : w₀.1.natAbs = d * w'.1.natAbs := by
        have := congrArg Int.natAbs hdw1.symm; simpa [Int.natAbs_mul] using this
      have h2 : w₀.2.natAbs = d * w'.2.natAbs := by
        have := congrArg Int.natAbs hdw2.symm; simpa [Int.natAbs_mul] using this
      unfold rInfVec; rw [h1, h2, Nat.mul_max_mul_left]
    have hrw0Pos : 0 < rInfVec w₀ := by
      unfold rInfVec; by_contra h0; apply hw₀0
      have h1 : w₀.1.natAbs = 0 := by omega
      have h2 : w₀.2.natAbs = 0 := by omega
      exact Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2)
    have hrw'Pos : 0 < rInfVec w' := by
      by_contra h0; have hEq0 : rInfVec w' = 0 := by omega
      rw [hEq0, mul_zero] at hrw0Inf; omega
    -- Stratify `Uhalf` by `(j₂, j₁) ∈ Finset.range J_max ×ˢ Finset.range J_max`:
    let cell := fun j₂ j₁ : ℕ => Uhalf.filter fun u =>
      Nat.log 2 (rInfVec (primVec u)) = j₁ ∧ Nat.log 2 (rInfVec (primVec (w₀.1 - u.1, w₀.2 - u.2))) = j₂
    have hPart : Uhalf = (Finset.range J_max).biUnion fun j₂ => (Finset.range J_max).biUnion fun j₁ => cell j₂ j₁ := by
      ext u; simp only [cell, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hu
        have huF := (Finset.mem_filter.mp hu).2
        have hr1 := rInfVec_primVec_bounds_of_openBox huF.1 huF.2.2.1
        have hr2 := rInfVec_primVec_bounds_of_openBox huF.2.1 huF.2.2.2.1
        exact ⟨Nat.log 2 (rInfVec (primVec (w₀.1 - u.1, w₀.2 - u.2))),
          Nat.lt_succ_of_le (Nat.log_mono_right hr2.2),
          Nat.log 2 (rInfVec (primVec u)),
          Nat.lt_succ_of_le (Nat.log_mono_right hr1.2), hu, rfl, rfl⟩
      · rintro ⟨_, _, _, _, hu, _, _⟩; exact hu
    -- Per-cell bound: `∑ u ∈ cell j₂ j₁, ... ≤ 25 * n² * (2^{j₁} / (a₂² * 2^{j₂}))` whenever `cell j₂ j₁` is nonempty!
    have hPerCell : ∀ j₂ j₁ : ℕ, (cell j₂ j₁).Nonempty →
        (a₁ * 2 ^ j₁ ≤ a₂ * 2 ^ j₂ ∧ rInfVec w' < 4 * a₂ * 2 ^ j₂ ∧ g₂ * 2 ^ j₂ < n ∧
         (2 * rInfVec w' ≤ a₂ * 2 ^ j₂ → a₂ * 2 ^ j₂ < 4 * a₁ * 2 ^ j₁)) ∧
        ∑ u ∈ cell j₂ j₁, K_gt n E_lo E_max u * K_gt n E_lo E_max (w₀.1 - u.1, w₀.2 - u.2) ≤
          25 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ j₁ / (((a₂ : ℝ) ^ 2) * (2 : ℝ) ^ j₂)) := by
      intro j₂ j₁ hNE
      rcases hNE with ⟨u₀, hu₀⟩
      have hu0C := Finset.mem_filter.mp hu₀
      have hu0H := (Finset.mem_filter.mp hu0C.1).2
      set R₁ := 2 ^ j₁; set R₂ := 2 ^ j₂
      have hR1Pos : 1 ≤ R₁ := Nat.one_le_pow j₁ 2 (by norm_num)
      have hR2Pos : 1 ≤ R₂ := Nat.one_le_pow j₂ 2 (by norm_num)
      have hA12 : a₁ * R₁ ≤ a₂ * R₂ := by
        dsimp only [R₁, R₂]; rw [← hu0C.2.1, ← hu0C.2.2]; exact hu0H.2.2.2.2.2.2.2.2
      have hR1Bounds : R₁ ≤ rInfVec (primVec u₀) ∧ rInfVec (primVec u₀) < 2 * R₁ := by
        have hr1Pos : 0 < rInfVec (primVec u₀) := (rInfVec_primVec_bounds_of_openBox hu0H.1 hu0H.2.2.1).1
        dsimp only [R₁]; rw [← hu0C.2.1]
        exact ⟨Nat.pow_log_le_self 2 hr1Pos.ne', by simpa [pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _⟩
      have hR2Bounds : R₂ ≤ rInfVec (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)) ∧
          rInfVec (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)) < 2 * R₂ := by
        have hr2Pos : 0 < rInfVec (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)) := (rInfVec_primVec_bounds_of_openBox hu0H.2.1 hu0H.2.2.2.1).1
        dsimp only [R₂]; rw [← hu0C.2.2]
        exact ⟨Nat.pow_log_le_self 2 hr2Pos.ne', by simpa [pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _⟩
      have ha2LeR1 : a₂ ≤ R₁ := by
        have h2R1 : E_max < 2 * (R₁ : ℝ) := lt_of_lt_of_le hu0H.2.2.2.2.1 (by exact_mod_cast hR1Bounds.2.le)
        have hLe : (a₂ : ℝ) ≤ (R₁ : ℝ) := by
          have : (a₂ : ℝ) ≤ (G_max : ℝ) := by exact_mod_cast ha2Le
          linarith
        exact_mod_cast hLe
      -- Equation `a₁ * e₁ + a₂ * e₂ = w'` for every `u ∈ cell j₂ j₁`:
      have hEqW' : ∀ u ∈ cell j₂ j₁,
          (a₁ : ℤ) * (primVec u).1 + (a₂ : ℤ) * (primVec (w₀.1 - u.1, w₀.2 - u.2)).1 = w'.1 ∧
          (a₁ : ℤ) * (primVec u).2 + (a₂ : ℤ) * (primVec (w₀.1 - u.1, w₀.2 - u.2)).2 = w'.2 := by
        intro u hu
        have huH := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        have hU := mul_primVec_eq u; have hV := mul_primVec_eq (w₀.1 - u.1, w₀.2 - u.2)
        rw [huH.2.2.2.2.2.2.1] at hU; rw [huH.2.2.2.2.2.2.2.1] at hV
        have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hdPos.ne'
        have hg1Z : (d : ℤ) * (a₁ : ℤ) = (g₁ : ℤ) := by exact_mod_cast hdMul1
        have hg2Z : (d : ℤ) * (a₂ : ℤ) = (g₂ : ℤ) := by exact_mod_cast hdMul2
        have h1 : (d : ℤ) * ((a₁ : ℤ) * (primVec u).1 + (a₂ : ℤ) * (primVec (w₀.1 - u.1, w₀.2 - u.2)).1) = (d : ℤ) * w'.1 := by
          have hu1 := congrArg Prod.fst hU; have hv1 := congrArg Prod.fst hV; dsimp only at hu1 hv1
          calc (d : ℤ) * ((a₁ : ℤ) * (primVec u).1 + (a₂ : ℤ) * (primVec (w₀.1 - u.1, w₀.2 - u.2)).1)
              = ((d : ℤ) * (a₁ : ℤ)) * (primVec u).1 + ((d : ℤ) * (a₂ : ℤ)) * (primVec (w₀.1 - u.1, w₀.2 - u.2)).1 := by ring
            _ = (g₁ : ℤ) * (primVec u).1 + (g₂ : ℤ) * (primVec (w₀.1 - u.1, w₀.2 - u.2)).1 := by rw [hg1Z, hg2Z]
            _ = u.1 + (w₀.1 - u.1) := by rw [hu1, hv1]
            _ = w₀.1 := by ring
            _ = (d : ℤ) * w'.1 := hdw1.symm
        have h2 : (d : ℤ) * ((a₁ : ℤ) * (primVec u).2 + (a₂ : ℤ) * (primVec (w₀.1 - u.1, w₀.2 - u.2)).2) = (d : ℤ) * w'.2 := by
          have hu2 := congrArg Prod.snd hU; have hv2 := congrArg Prod.snd hV; dsimp only at hu2 hv2
          calc (d : ℤ) * ((a₁ : ℤ) * (primVec u).2 + (a₂ : ℤ) * (primVec (w₀.1 - u.1, w₀.2 - u.2)).2)
              = ((d : ℤ) * (a₁ : ℤ)) * (primVec u).2 + ((d : ℤ) * (a₂ : ℤ)) * (primVec (w₀.1 - u.1, w₀.2 - u.2)).2 := by ring
            _ = (g₁ : ℤ) * (primVec u).2 + (g₂ : ℤ) * (primVec (w₀.1 - u.1, w₀.2 - u.2)).2 := by rw [hg1Z, hg2Z]
            _ = u.2 + (w₀.2 - u.2) := by rw [hu2, hv2]
            _ = w₀.2 := by ring
            _ = (d : ℤ) * w'.2 := hdw2.symm
        exact ⟨mul_left_cancel₀ hdZ h1, mul_left_cancel₀ hdZ h2⟩
      have hW'Lt : rInfVec w' < 4 * a₂ * R₂ := by
        rcases hEqW' u₀ hu₀ with ⟨hx, hy⟩
        have h1 : w'.1.natAbs ≤ a₁ * (primVec u₀).1.natAbs + a₂ * (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)).1.natAbs := by
          rw [← hx]
          have hT := Int.natAbs_add_le ((a₁ : ℤ) * (primVec u₀).1) ((a₂ : ℤ) * (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)).1)
          simpa [Int.natAbs_mul] using hT
        have h2 : w'.2.natAbs ≤ a₁ * (primVec u₀).2.natAbs + a₂ * (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)).2.natAbs := by
          rw [← hy]
          have hT := Int.natAbs_add_le ((a₁ : ℤ) * (primVec u₀).2) ((a₂ : ℤ) * (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)).2)
          simpa [Int.natAbs_mul] using hT
        have hr1 := hR1Bounds.2; have hr2 := hR2Bounds.2; unfold rInfVec at hr1 hr2 ⊢
        have hm1 : a₁ * (primVec u₀).1.natAbs < a₁ * (2 * R₁) := Nat.mul_lt_mul_of_pos_left (by omega) ha1Pos
        have hm2 : a₂ * (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)).1.natAbs < a₂ * (2 * R₂) := Nat.mul_lt_mul_of_pos_left (by omega) ha2Pos
        have hm3 : a₁ * (primVec u₀).2.natAbs < a₁ * (2 * R₁) := Nat.mul_lt_mul_of_pos_left (by omega) ha1Pos
        have hm4 : a₂ * (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)).2.natAbs < a₂ * (2 * R₂) := Nat.mul_lt_mul_of_pos_left (by omega) ha2Pos
        have hS1 : a₁ * (2 * R₁) + a₂ * (2 * R₂) ≤ 4 * a₂ * R₂ := by
          have : a₁ * (2 * R₁) = 2 * (a₁ * R₁) := by ring
          have : a₂ * (2 * R₂) = 2 * (a₂ * R₂) := by ring
          have : 4 * a₂ * R₂ = 4 * (a₂ * R₂) := by ring
          omega
        have hw1 : w'.1.natAbs < 4 * a₂ * R₂ := by omega
        have hw2 : w'.2.natAbs < 4 * a₂ * R₂ := by omega
        exact max_lt hw1 hw2
      have hg2R2Lt : g₂ * R₂ < n := by
        have hV := mul_primVec_eq (w₀.1 - u₀.1, w₀.2 - u₀.2)
        rw [hu0H.2.2.2.2.2.2.2.1] at hV
        have hx : (w₀.1 - u₀.1).natAbs = g₂ * (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)).1.natAbs := by
          have := congrArg (fun p : ℤ × ℤ => p.1.natAbs) hV.symm; simpa [Int.natAbs_mul] using this
        have hy : (w₀.2 - u₀.2).natAbs = g₂ * (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)).2.natAbs := by
          have := congrArg (fun p : ℤ × ℤ => p.2.natAbs) hV.symm; simpa [Int.natAbs_mul] using this
        have hInf : g₂ * rInfVec (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)) = rInfVec (w₀.1 - u₀.1, w₀.2 - u₀.2) := by
          unfold rInfVec; rw [hx, hy, Nat.mul_max_mul_left]
        have hB := mem_openBox_iff.mp hu0H.2.1
        have hLt : rInfVec (w₀.1 - u₀.1, w₀.2 - u₀.2) < n := by unfold rInfVec; omega
        have hLe : g₂ * R₂ ≤ g₂ * rInfVec (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)) := Nat.mul_le_mul_left g₂ hR2Bounds.1
        omega
      have hLargeRange : 2 * rInfVec w' ≤ a₂ * R₂ → a₂ * R₂ < 4 * a₁ * R₁ := by
        intro hGe; rcases hEqW' u₀ hu₀ with ⟨hx, hy⟩
        have h1 : a₂ * (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)).1.natAbs ≤ w'.1.natAbs + a₁ * (primVec u₀).1.natAbs := by
          have hSub : (a₂ : ℤ) * (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)).1 = w'.1 + (-(a₁ : ℤ) * (primVec u₀).1) := by linarith
          have := congrArg Int.natAbs hSub
          have hT := Int.natAbs_add_le w'.1 (-(a₁ : ℤ) * (primVec u₀).1)
          simpa [Int.natAbs_mul] using le_trans (le_of_eq this) hT
        have h2 : a₂ * (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)).2.natAbs ≤ w'.2.natAbs + a₁ * (primVec u₀).2.natAbs := by
          have hSub : (a₂ : ℤ) * (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)).2 = w'.2 + (-(a₁ : ℤ) * (primVec u₀).2) := by linarith
          have := congrArg Int.natAbs hSub
          have hT := Int.natAbs_add_le w'.2 (-(a₁ : ℤ) * (primVec u₀).2)
          simpa [Int.natAbs_mul] using le_trans (le_of_eq this) hT
        have hr1 := hR1Bounds.2; have hr2 := hR2Bounds.1; unfold rInfVec at hr1 hr2 hGe
        have hm1 : a₁ * (primVec u₀).1.natAbs < a₁ * (2 * R₁) := Nat.mul_lt_mul_of_pos_left (by omega) ha1Pos
        have hm2 : a₁ * (primVec u₀).2.natAbs < a₁ * (2 * R₁) := Nat.mul_lt_mul_of_pos_left (by omega) ha1Pos
        have hMax : a₂ * R₂ ≤ max (a₂ * (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)).1.natAbs) (a₂ * (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)).2.natAbs) := by
          refine le_trans (Nat.mul_le_mul_left a₂ hr2) ?_
          rcases le_total (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)).1.natAbs (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)).2.natAbs with h | h
          · rw [max_eq_right h]; exact le_max_right _ _
          · rw [max_eq_left h]; exact le_max_left _ _
        rcases le_total (a₂ * (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)).1.natAbs) (a₂ * (primVec (w₀.1 - u₀.1, w₀.2 - u₀.2)).2.natAbs) with hle | hle
        · rw [max_eq_right hle] at hMax
          have hw2 : w'.2.natAbs ≤ max w'.1.natAbs w'.2.natAbs := le_max_right _ _
          have h2a : a₁ * (2 * R₁) = 2 * (a₁ * R₁) := by ring
          have h4a : 4 * a₁ * R₁ = 4 * (a₁ * R₁) := by ring
          omega
        · rw [max_eq_left hle] at hMax
          have hw1 : w'.1.natAbs ≤ max w'.1.natAbs w'.2.natAbs := le_max_left _ _
          have h2a : a₁ * (2 * R₁) = 2 * (a₁ * R₁) := by ring
          have h4a : 4 * a₁ * R₁ = 4 * (a₁ * R₁) := by ring
          omega
      refine ⟨⟨hA12, hW'Lt, hg2R2Lt, hLargeRange⟩, ?_⟩
      -- Count `cell j₂ j₁` via injection `u ↦ primVec u ∈ S₁ ×ˢ S₂` where `S₁, S₂` are congruent mod `a₂` inside `(-2 R₁, 2 R₁)`:
      set S₁ := (cell j₂ j₁).image (fun u => (primVec u).1)
      set S₂ := (cell j₂ j₁).image (fun u => (primVec u).2)
      have hCopZ : IsCoprime (a₂ : ℤ) (a₁ : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one]; simpa [Int.gcd] using hCop.symm
      have hCard1 : (S₁.card : ℝ) ≤ 5 * (R₁ : ℝ) / (a₂ : ℝ) :=
        card_congr_openBox_1d_le ha2Pos ha2LeR1 S₁
          (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
            have huC := Finset.mem_filter.mp hu
            have hLt : rInfVec (primVec u) < 2 * R₁ := by
              dsimp only [R₁]; rw [← huC.2.1]
              simpa [pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (rInfVec (primVec u))
            unfold rInfVec at hLt; omega)
          (fun x hx y hy => by
            rcases Finset.mem_image.mp hx with ⟨ux, hux, rfl⟩; rcases Finset.mem_image.mp hy with ⟨uy, huy, rfl⟩
            have hEqX := (hEqW' ux hux).1; have hEqY := (hEqW' uy huy).1
            have hDvd : (a₂ : ℤ) ∣ (a₁ : ℤ) * ((primVec uy).1 - (primVec ux).1) :=
              ⟨(primVec (w₀.1 - ux.1, w₀.2 - ux.2)).1 - (primVec (w₀.1 - uy.1, w₀.2 - uy.2)).1, by linarith⟩
            exact hCopZ.dvd_of_dvd_mul_left hDvd)
      have hCard2 : (S₂.card : ℝ) ≤ 5 * (R₁ : ℝ) / (a₂ : ℝ) :=
        card_congr_openBox_1d_le ha2Pos ha2LeR1 S₂
          (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
            have huC := Finset.mem_filter.mp hu
            have hLt : rInfVec (primVec u) < 2 * R₁ := by
              dsimp only [R₁]; rw [← huC.2.1]
              simpa [pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (rInfVec (primVec u))
            unfold rInfVec at hLt; omega)
          (fun x hx y hy => by
            rcases Finset.mem_image.mp hx with ⟨ux, hux, rfl⟩; rcases Finset.mem_image.mp hy with ⟨uy, huy, rfl⟩
            have hEqX := (hEqW' ux hux).2; have hEqY := (hEqW' uy huy).2
            have hDvd : (a₂ : ℤ) ∣ (a₁ : ℤ) * ((primVec uy).2 - (primVec ux).2) :=
              ⟨(primVec (w₀.1 - ux.1, w₀.2 - ux.2)).2 - (primVec (w₀.1 - uy.1, w₀.2 - uy.2)).2, by linarith⟩
            exact hCopZ.dvd_of_dvd_mul_left hDvd)
      have hInjCell : Set.InjOn primVec (cell j₂ j₁) := fun u₁ hu₁ u₂ hu₂ hEq => by
        have hg1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2.2.2.2.2.2.2.1
        have hg2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2.2.2.2.2.2.2.1
        rw [← mul_primVec_eq u₁, ← mul_primVec_eq u₂, hg1, hg2, hEq]
      have hCellCard : ((cell j₂ j₁).card : ℝ) ≤ 25 * ((R₁ : ℝ) ^ 2) / ((a₂ : ℝ) ^ 2) := by
        have hSub : (cell j₂ j₁).image primVec ⊆ S₁ ×ˢ S₂ := fun e he => by
          rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨u, hu, rfl⟩, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
        have hNat : (cell j₂ j₁).card ≤ S₁.card * S₂.card := by
          calc (cell j₂ j₁).card = ((cell j₂ j₁).image primVec).card := (Finset.card_image_of_injOn hInjCell).symm
            _ ≤ (S₁ ×ˢ S₂).card := Finset.card_le_card hSub
            _ = S₁.card * S₂.card := Finset.card_product S₁ S₂
        calc ((cell j₂ j₁).card : ℝ) ≤ (S₁.card : ℝ) * (S₂.card : ℝ) := by exact_mod_cast hNat
          _ ≤ (5 * (R₁ : ℝ) / (a₂ : ℝ)) * (5 * (R₁ : ℝ) / (a₂ : ℝ)) := mul_le_mul hCard1 hCard2 (Nat.cast_nonneg _) (by positivity)
          _ = 25 * ((R₁ : ℝ) ^ 2) / ((a₂ : ℝ) ^ 2) := by ring
      have hTerm : ∀ u ∈ cell j₂ j₁,
          K_gt n E_lo E_max u * K_gt n E_lo E_max (w₀.1 - u.1, w₀.2 - u.2) ≤
            (n : ℝ) ^ 2 / ((R₁ : ℝ) * (R₂ : ℝ)) := by
        intro u hu
        have huC := Finset.mem_filter.mp hu; have huH := (Finset.mem_filter.mp huC.1).2
        have hr1Ge : (R₁ : ℝ) ≤ (rInfVec (primVec u) : ℝ) := by
          have hr1Pos : 0 < rInfVec (primVec u) := (rInfVec_primVec_bounds_of_openBox huH.1 huH.2.2.1).1
          have hNat : R₁ ≤ rInfVec (primVec u) := by dsimp only [R₁]; rw [← huC.2.1]; exact Nat.pow_log_le_self 2 hr1Pos.ne'
          exact_mod_cast hNat
        have hr2Ge : (R₂ : ℝ) ≤ (rInfVec (primVec (w₀.1 - u.1, w₀.2 - u.2)) : ℝ) := by
          have hr2Pos : 0 < rInfVec (primVec (w₀.1 - u.1, w₀.2 - u.2)) := (rInfVec_primVec_bounds_of_openBox huH.2.1 huH.2.2.2.1).1
          have hNat : R₂ ≤ rInfVec (primVec (w₀.1 - u.1, w₀.2 - u.2)) := by
            dsimp only [R₂]; rw [← huC.2.2]; exact Nat.pow_log_le_self 2 hr2Pos.ne'
          exact_mod_cast hNat
        have hK1 : K_gt n E_lo E_max u ≤ (n : ℝ) / (R₁ : ℝ) := by
          unfold K_gt K0; split_ifs; exact div_le_div_of_nonneg_left hnPos.le (by positivity) hr1Ge; positivity; positivity
        have hK2 : K_gt n E_lo E_max (w₀.1 - u.1, w₀.2 - u.2) ≤ (n : ℝ) / (R₂ : ℝ) := by
          unfold K_gt K0; split_ifs; exact div_le_div_of_nonneg_left hnPos.le (by positivity) hr2Ge; positivity; positivity
        calc _ ≤ ((n : ℝ) / (R₁ : ℝ)) * ((n : ℝ) / (R₂ : ℝ)) := mul_le_mul hK1 hK2 (K_gt_nonneg _ _ _ _) (by positivity)
          _ = (n : ℝ) ^ 2 / ((R₁ : ℝ) * (R₂ : ℝ)) := by ring
      calc ∑ u ∈ cell j₂ j₁, K_gt n E_lo E_max u * K_gt n E_lo E_max (w₀.1 - u.1, w₀.2 - u.2)
          ≤ ((cell j₂ j₁).card : ℝ) * ((n : ℝ) ^ 2 / ((R₁ : ℝ) * (R₂ : ℝ))) := by
              refine le_trans (Finset.sum_le_sum hTerm) (by simp)
        _ ≤ (25 * ((R₁ : ℝ) ^ 2) / ((a₂ : ℝ) ^ 2)) * ((n : ℝ) ^ 2 / ((R₁ : ℝ) * (R₂ : ℝ))) :=
              mul_le_mul_of_nonneg_right hCellCard (by positivity)
        _ = 25 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ j₁ / (((a₂ : ℝ) ^ 2) * (2 : ℝ) ^ j₂)) := by
              dsimp only [R₁, R₂]; push_cast
              have hP1 : (2 : ℝ) ^ j₁ ≠ 0 := by positivity
              field_simp [hP1]
    -- Now sum over `j₂ ∈ range J_max` split into Range A (`a₂ * 2^{j₂} < 2 * rInfVec w'`) and Range B (`2 * rInfVec w' ≤ a₂ * 2^{j₂}`):
    have hSumBi : ∑ u ∈ Uhalf, K_gt n E_lo E_max u * K_gt n E_lo E_max (w₀.1 - u.1, w₀.2 - u.2) ≤
        ∑ j₂ ∈ Finset.range J_max, ∑ j₁ ∈ Finset.range J_max,
          ∑ u ∈ cell j₂ j₁, K_gt n E_lo E_max u * K_gt n E_lo E_max (w₀.1 - u.1, w₀.2 - u.2) := by
      conv_lhs => rw [hPart]
      refine le_trans (Geometry.sum_biUnion_le_sum _ _ _ fun _ => mul_nonneg (K_gt_nonneg _ _ _ _) (K_gt_nonneg _ _ _ _)) ?_
      exact Finset.sum_le_sum fun j₂ _ => Geometry.sum_biUnion_le_sum _ _ _ fun _ => mul_nonneg (K_gt_nonneg _ _ _ _) (K_gt_nonneg _ _ _ _)
    set SA := (Finset.range J_max).filter fun j₂ => rInfVec w' < 4 * a₂ * 2 ^ j₂ ∧ a₂ * 2 ^ j₂ < 2 * rInfVec w'
    set SB := (Finset.range J_max).filter fun j₂ => 2 * rInfVec w' ≤ a₂ * 2 ^ j₂ ∧ g₂ * 2 ^ j₂ < n
    have hOuterSub : ∀ j₂ ∈ Finset.range J_max,
        (∑ j₁ ∈ Finset.range J_max, ∑ u ∈ cell j₂ j₁, K_gt n E_lo E_max u * K_gt n E_lo E_max (w₀.1 - u.1, w₀.2 - u.2)) ≤
        (if j₂ ∈ SA then 50 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ)) else 0) +
        (if j₂ ∈ SB then 100 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ)) else 0) := by
      intro j₂ hj₂
      by_cases hAny : ∃ j₁ ∈ Finset.range J_max, (cell j₂ j₁).Nonempty
      · rcases hAny with ⟨j₁₀, _, hNE0⟩
        have hCond0 := (hPerCell j₂ j₁₀ hNE0).1
        by_cases hSmall : a₂ * 2 ^ j₂ < 2 * rInfVec w'
        · have hj2A : j₂ ∈ SA := Finset.mem_filter.mpr ⟨hj₂, hCond0.2.1, hSmall⟩
          simp only [hj2A, ↓reduceIte]
          have hGe0 : 0 ≤ if j₂ ∈ SB then 100 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ)) else 0 := by split_ifs <;> positivity
          suffices hA : (∑ j₁ ∈ Finset.range J_max, ∑ u ∈ cell j₂ j₁, K_gt n E_lo E_max u * K_gt n E_lo E_max (w₀.1 - u.1, w₀.2 - u.2)) ≤
              50 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ)) by linarith
          set S1 := (Finset.range J_max).filter fun j₁ => a₁ * 2 ^ j₁ ≤ a₂ * 2 ^ j₂
          have hS1NE : S1.Nonempty := ⟨j₁₀, Finset.mem_filter.mpr ⟨by
            have := Finset.mem_range.mp ‹j₁₀ ∈ Finset.range J_max›; exact Finset.mem_range.mpr this, hCond0.1⟩⟩
          set J1 := S1.max' hS1NE
          have hJ1Cond : a₁ * 2 ^ J1 ≤ a₂ * 2 ^ j₂ := (Finset.mem_filter.mp (Finset.max'_mem S1 hS1NE)).2
          calc _ ≤ ∑ j₁ ∈ S1, 25 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ j₁ / (((a₂ : ℝ) ^ 2) * (2 : ℝ) ^ j₂)) := by
                have hEq : ∑ j₁ ∈ Finset.range J_max, ∑ u ∈ cell j₂ j₁, K_gt n E_lo E_max u * K_gt n E_lo E_max (w₀.1 - u.1, w₀.2 - u.2) =
                    ∑ j₁ ∈ S1, ∑ u ∈ cell j₂ j₁, K_gt n E_lo E_max u * K_gt n E_lo E_max (w₀.1 - u.1, w₀.2 - u.2) := by
                  symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j₁ hj1 hj1Not => ?_
                  by_cases hNE : (cell j₂ j₁).Nonempty
                  · exact absurd (Finset.mem_filter.mpr ⟨hj1, (hPerCell j₂ j₁ hNE).1.1⟩) hj1Not
                  · rw [Finset.not_nonempty_iff_eq_empty.mp hNE, Finset.sum_empty]
                rw [hEq]; refine Finset.sum_le_sum fun j₁ _ => ?_
                by_cases hNE : (cell j₂ j₁).Nonempty
                · exact (hPerCell j₂ j₁ hNE).2
                · rw [Finset.not_nonempty_iff_eq_empty.mp hNE, Finset.sum_empty]; positivity
            _ = (25 * (n : ℝ) ^ 2 / (((a₂ : ℝ) ^ 2) * (2 : ℝ) ^ j₂)) * ∑ j₁ ∈ S1, (2 : ℝ) ^ j₁ := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₁ _ => by ring
            _ ≤ (25 * (n : ℝ) ^ 2 / (((a₂ : ℝ) ^ 2) * (2 : ℝ) ^ j₂)) * (2 * (2 : ℝ) ^ J1) := by
                refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg
                  (fun j₁ hj₁ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S1 j₁ hj₁))) (fun _ _ _ => by positivity))
                  (sum_pow_two_Iic_le J1)) (by positivity)
            _ ≤ 50 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ)) := by
                have hR : (a₁ : ℝ) * (2 : ℝ) ^ J1 ≤ (a₂ : ℝ) * (2 : ℝ) ^ j₂ := by exact_mod_cast hJ1Cond
                have hDiv : (2 : ℝ) ^ J1 / (2 : ℝ) ^ j₂ ≤ (a₂ : ℝ) / (a₁ : ℝ) := by
                  rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr ha1Pos)]; linarith
                have hEq1 : (25 * (n : ℝ) ^ 2 / (((a₂ : ℝ) ^ 2) * (2 : ℝ) ^ j₂)) * (2 * (2 : ℝ) ^ J1) =
                    (50 * (n : ℝ) ^ 2 / ((a₂ : ℝ) ^ 2)) * ((2 : ℝ) ^ J1 / (2 : ℝ) ^ j₂) := by ring
                rw [hEq1]
                calc _ ≤ (50 * (n : ℝ) ^ 2 / ((a₂ : ℝ) ^ 2)) * ((a₂ : ℝ) / (a₁ : ℝ)) := mul_le_mul_of_nonneg_left hDiv (by positivity)
                  _ = 50 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ)) := by field_simp [(Nat.cast_pos.mpr ha2Pos).ne', (Nat.cast_pos.mpr ha1Pos).ne']
        · have hj2B : j₂ ∈ SB := Finset.mem_filter.mpr ⟨hj₂, not_lt.mp hSmall, hCond0.2.2.1⟩
          simp only [hj2B, ↓reduceIte]
          have hGe0 : 0 ≤ if j₂ ∈ SA then 50 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ)) else 0 := by split_ifs <;> positivity
          suffices hB : (∑ j₁ ∈ Finset.range J_max, ∑ u ∈ cell j₂ j₁, K_gt n E_lo E_max u * K_gt n E_lo E_max (w₀.1 - u.1, w₀.2 - u.2)) ≤
              100 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ)) by linarith
          set S1 := (Finset.range J_max).filter fun j₁ => a₁ * 2 ^ j₁ ≤ a₂ * 2 ^ j₂ ∧ a₂ * 2 ^ j₂ < 4 * a₁ * 2 ^ j₁
          have hS1Card : (S1.card : ℝ) ≤ 4 := by
            by_cases hNE1 : S1.Nonempty
            · set m1 := S1.min' hNE1; set m2 := S1.max' hNE1
              have h1 := (Finset.mem_filter.mp (Finset.min'_mem S1 hNE1)).2
              have h2 := (Finset.mem_filter.mp (Finset.max'_mem S1 hNE1)).2
              have hM12 : m1 ≤ m2 := Finset.min'_le S1 m2 (Finset.max'_mem S1 hNE1)
              have hPow4 : 2 ^ (m2 - m1) < 4 := by
                have hA : a₁ * 2 ^ m2 ≤ a₂ * 2 ^ j₂ := h2.1
                have hB : a₂ * 2 ^ j₂ < 4 * a₁ * 2 ^ m1 := h1.2
                have hC : a₁ * (2 ^ (m2 - m1) * 2 ^ m1) < a₁ * (4 * 2 ^ m1) := by
                  rw [← pow_add, Nat.sub_add_cancel hM12]
                  have h4e : a₁ * (4 * 2 ^ m1) = 4 * a₁ * 2 ^ m1 := by ring
                  omega
                have hD := Nat.lt_of_mul_lt_mul_left hC
                exact Nat.lt_of_mul_lt_mul_right hD
              have hDiffLe1 : m2 - m1 ≤ 1 := by
                by_contra hGe2; push Not at hGe2
                have : 4 ≤ 2 ^ (m2 - m1) := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hGe2)
                omega
              have hNat : S1.card ≤ 2 := by
                have hSub : S1 ⊆ Finset.Icc m1 m2 := fun x hx => Finset.mem_Icc.mpr ⟨Finset.min'_le S1 x hx, Finset.le_max' S1 x hx⟩
                have := Finset.card_le_card hSub; rw [Nat.card_Icc] at this; omega
              exact_mod_cast (by omega : S1.card ≤ 4)
            · rw [Finset.not_nonempty_iff_eq_empty.mp hNE1, Finset.card_empty, Nat.cast_zero]; norm_num
          have hEq : ∑ j₁ ∈ Finset.range J_max, ∑ u ∈ cell j₂ j₁, K_gt n E_lo E_max u * K_gt n E_lo E_max (w₀.1 - u.1, w₀.2 - u.2) =
              ∑ j₁ ∈ S1, ∑ u ∈ cell j₂ j₁, K_gt n E_lo E_max u * K_gt n E_lo E_max (w₀.1 - u.1, w₀.2 - u.2) := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j₁ hj1 hj1Not => ?_
            by_cases hNE : (cell j₂ j₁).Nonempty
            · have hc := (hPerCell j₂ j₁ hNE).1
              exact absurd (Finset.mem_filter.mpr ⟨hj1, hc.1, hc.2.2.2 (not_lt.mp hSmall)⟩) hj1Not
            · rw [Finset.not_nonempty_iff_eq_empty.mp hNE, Finset.sum_empty]
          rw [hEq]
          calc _ ≤ ∑ _j₁ ∈ S1, 25 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ)) := by
                refine Finset.sum_le_sum fun j₁ hj₁ => ?_
                by_cases hNE : (cell j₂ j₁).Nonempty
                · have hR : (a₁ : ℝ) * (2 : ℝ) ^ j₁ ≤ (a₂ : ℝ) * (2 : ℝ) ^ j₂ := by exact_mod_cast (Finset.mem_filter.mp hj₁).2.1
                  have hDiv : (2 : ℝ) ^ j₁ / (((a₂ : ℝ) ^ 2) * (2 : ℝ) ^ j₂) ≤ 1 / ((a₁ : ℝ) * (a₂ : ℝ)) := by
                    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [show (0 : ℝ) < (a₂ : ℝ) by positivity]
                  exact le_trans (hPerCell j₂ j₁ hNE).2 (by
                    have := mul_le_mul_of_nonneg_left hDiv (show 0 ≤ 25 * (n : ℝ) ^ 2 by positivity); linarith [show 25 * (n : ℝ) ^ 2 * (1 / ((a₁ : ℝ) * (a₂ : ℝ))) = 25 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ)) by ring])
                · rw [Finset.not_nonempty_iff_eq_empty.mp hNE, Finset.sum_empty]; positivity
            _ = (S1.card : ℝ) * (25 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ))) := by simp
            _ ≤ 4 * (25 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ))) := mul_le_mul_of_nonneg_right hS1Card (by positivity)
            _ = 100 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ)) := by ring
      · push Not at hAny
        have hZero : (∑ j₁ ∈ Finset.range J_max, ∑ u ∈ cell j₂ j₁, K_gt n E_lo E_max u * K_gt n E_lo E_max (w₀.1 - u.1, w₀.2 - u.2)) = 0 :=
          Finset.sum_eq_zero fun j₁ hj₁ => by rw [hAny j₁ hj₁, Finset.sum_empty]
        rw [hZero]; refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity
    -- Bound `SA.card ≤ 3` (since `2^{j_max - j_min} < 8` ⇒ `j_max - j_min ≤ 2`) and `SB.card ≤ 1 + 2 * log(4 n / rInfVec w₀)`:
    have hCardSA : (SA.card : ℝ) ≤ 3 := by
      by_cases hNEA : SA.Nonempty
      · set m1 := SA.min' hNEA; set m2 := SA.max' hNEA
        have h1 := (Finset.mem_filter.mp (Finset.min'_mem SA hNEA)).2
        have h2 := (Finset.mem_filter.mp (Finset.max'_mem SA hNEA)).2
        have hM12 : m1 ≤ m2 := Finset.min'_le SA m2 (Finset.max'_mem SA hNEA)
        have hPow8 : 2 ^ (m2 - m1) < 8 := by
          have hC : a₂ * (2 ^ (m2 - m1) * 2 ^ m1) < a₂ * (8 * 2 ^ m1) := by
            rw [← pow_add, Nat.sub_add_cancel hM12]
            have h1' : rInfVec w' < 4 * a₂ * 2 ^ m1 := h1.1
            have h2' : a₂ * 2 ^ m2 < 2 * rInfVec w' := h2.2
            have hEqR : a₂ * (8 * 2 ^ m1) = 2 * (4 * a₂ * 2 ^ m1) := by ring
            omega
          exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_left hC)
        have hDiffLe2 : m2 - m1 ≤ 2 := by
          by_contra hGe3; push Not at hGe3
          have : 8 ≤ 2 ^ (m2 - m1) := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hGe3)
          omega
        have hNat : SA.card ≤ 3 := by
          have hSub : SA ⊆ Finset.Icc m1 m2 := fun x hx => Finset.mem_Icc.mpr ⟨Finset.min'_le SA x hx, Finset.le_max' SA x hx⟩
          have := Finset.card_le_card hSub; rw [Nat.card_Icc] at this; omega
        exact_mod_cast hNat
      · rw [Finset.not_nonempty_iff_eq_empty.mp hNEA, Finset.card_empty, Nat.cast_zero]; norm_num
    have hCardSB : (SB.card : ℝ) ≤ 1 + 2 * Real.log (4 * (n : ℝ) / (rInfVec w₀ : ℝ)) := by
      by_cases hNEB : SB.Nonempty
      · have hLtN : 2 * rInfVec w₀ < n := by
          rcases hNEB with ⟨j₀, hj₀⟩
          have hc := (Finset.mem_filter.mp hj₀).2
          have : d * (2 * rInfVec w') ≤ d * (a₂ * 2 ^ j₀) := Nat.mul_le_mul_left d hc.1
          have hEq1 : d * (2 * rInfVec w') = 2 * rInfVec w₀ := by rw [← hrw0Inf]; ring
          have hEq2 : d * (a₂ * 2 ^ j₀) = g₂ * 2 ^ j₀ := by rw [← mul_assoc, hdMul2]
          omega
        have hD := card_dyadic_interval_le (L := 2 * (rInfVec w₀ : ℝ) / (g₂ : ℝ)) (U := (n : ℝ) / (g₂ : ℝ))
          (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hLtN.le) (by positivity)) SB
          (fun j hj => by
            have hc := (Finset.mem_filter.mp hj).2
            have h1 : 2 * rInfVec w₀ ≤ g₂ * 2 ^ j := by
              have := Nat.mul_le_mul_left d hc.1
              have hEq1 : d * (2 * rInfVec w') = 2 * rInfVec w₀ := by rw [← hrw0Inf]; ring
              have hEq2 : d * (a₂ * 2 ^ j) = g₂ * 2 ^ j := by rw [← mul_assoc, hdMul2]
              omega
            have hg2PosR : (0 : ℝ) < (g₂ : ℝ) := Nat.cast_pos.mpr hg2_1
            constructor
            · rw [div_le_iff₀ hg2PosR]
              have h1R : 2 * (rInfVec w₀ : ℝ) ≤ (g₂ : ℝ) * (2 : ℝ) ^ j := by exact_mod_cast h1
              linarith
            · rw [lt_div_iff₀ hg2PosR]
              have h2R : (g₂ : ℝ) * (2 : ℝ) ^ j < (n : ℝ) := by exact_mod_cast hc.2
              linarith)
        have hRatioPos : 0 < ((n : ℝ) / (g₂ : ℝ)) / (2 * (rInfVec w₀ : ℝ) / (g₂ : ℝ)) := by
          have hg2PosR : (0 : ℝ) < (g₂ : ℝ) := Nat.cast_pos.mpr hg2_1
          have hr0PosR : (0 : ℝ) < (rInfVec w₀ : ℝ) := Nat.cast_pos.mpr hrw0Pos
          exact div_pos (div_pos hnPos hg2PosR) (div_pos (mul_pos two_pos hr0PosR) hg2PosR)
        have hRatioLe : ((n : ℝ) / (g₂ : ℝ)) / (2 * (rInfVec w₀ : ℝ) / (g₂ : ℝ)) ≤ 4 * (n : ℝ) / (rInfVec w₀ : ℝ) := by
          have hg2Ne : (g₂ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hg2_1).ne'
          rw [div_div_div_cancel_right₀ hg2Ne]
          have h1 : (n : ℝ) / (2 * (rInfVec w₀ : ℝ)) = (1 / 2) * ((n : ℝ) / (rInfVec w₀ : ℝ)) := by ring
          have h2 : 4 * (n : ℝ) / (rInfVec w₀ : ℝ) = 4 * ((n : ℝ) / (rInfVec w₀ : ℝ)) := by ring
          have hNN : 0 ≤ (n : ℝ) / (rInfVec w₀ : ℝ) := div_nonneg hnPos.le (Nat.cast_nonneg _)
          rw [h1, h2]; linarith
        have hLogLe := Real.log_le_log hRatioPos hRatioLe
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hNEB, Finset.card_empty, Nat.cast_zero]
        have hr0Lt : rInfVec w₀ < 2 * n := by have := mem_openBox_iff.mp hw₀; unfold rInfVec; omega
        have hr0Le : (rInfVec w₀ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hr0Lt.le
        have hLog0 : 0 ≤ Real.log (4 * (n : ℝ) / (rInfVec w₀ : ℝ)) :=
          Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hrw0Pos)).mpr (by linarith))
        linarith
    calc ∑ u ∈ Uhalf, K_gt n E_lo E_max u * K_gt n E_lo E_max (w₀.1 - u.1, w₀.2 - u.2)
        ≤ ∑ j₂ ∈ Finset.range J_max,
            ((if j₂ ∈ SA then 50 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ)) else 0) +
             (if j₂ ∈ SB then 100 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ)) else 0)) :=
          le_trans hSumBi (Finset.sum_le_sum hOuterSub)
      _ = (SA.card : ℝ) * (50 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ))) +
          (SB.card : ℝ) * (100 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
          have hFA : (Finset.range J_max).filter (fun j₂ => j₂ ∈ SA) = SA := by ext j; simp [SA]
          have hFB : (Finset.range J_max).filter (fun j₂ => j₂ ∈ SB) = SB := by ext j; simp [SB]
          rw [hFA, hFB, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ 3 * (50 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ))) +
          (1 + 2 * Real.log (4 * (n : ℝ) / (rInfVec w₀ : ℝ))) * (100 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_right hCardSA (by positivity)) (mul_le_mul_of_nonneg_right hCardSB (by positivity))
      _ ≤ 600 * (n : ℝ) ^ 2 * (1 + Real.log (4 * (n : ℝ) / (rInfVec w₀ : ℝ))) / ((a₁ : ℝ) * (a₂ : ℝ)) := by
          have hr0Lt : rInfVec w₀ < 2 * n := by have := mem_openBox_iff.mp hw₀; unfold rInfVec; omega
          have hr0Le : (rInfVec w₀ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hr0Lt.le
          have hLog0 : 0 ≤ Real.log (4 * (n : ℝ) / (rInfVec w₀ : ℝ)) :=
            Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hrw0Pos)).mpr (by linarith))
          have hDen0 : 0 ≤ (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ)) := by positivity
          have hEqL : 3 * (50 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ))) +
              (1 + 2 * Real.log (4 * (n : ℝ) / (rInfVec w₀ : ℝ))) * (100 * (n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ))) =
              (250 + 200 * Real.log (4 * (n : ℝ) / (rInfVec w₀ : ℝ))) * ((n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ))) := by ring
          have hEqR : 600 * (n : ℝ) ^ 2 * (1 + Real.log (4 * (n : ℝ) / (rInfVec w₀ : ℝ))) / ((a₁ : ℝ) * (a₂ : ℝ)) =
              (600 + 600 * Real.log (4 * (n : ℝ) / (rInfVec w₀ : ℝ))) * ((n : ℝ) ^ 2 / ((a₁ : ℝ) * (a₂ : ℝ))) := by ring
          rw [hEqL, hEqR]
          exact mul_le_mul_of_nonneg_right (by linarith) hDen0
  -- Combine both halves (`a₁ 2^{j₁} ≤ a₂ 2^{j₂}` and its swap `u ↔ w - u`) and sum over `(g₁, g₂) ∈ pairs`:
  have hSplitU : ∑ u ∈ U, K_gt n E_lo E_max u * K_gt n E_lo E_max (w.1 - u.1, w.2 - u.2) ≤
      2 * ∑ gp ∈ pairs,
        600 * (n : ℝ) ^ 2 * (1 + Real.log (4 * (n : ℝ) / (rInfVec w : ℝ))) /
          (((gp.1 / Nat.gcd gp.1 gp.2 : ℕ) : ℝ) * ((gp.2 / Nat.gcd gp.1 gp.2 : ℕ) : ℝ)) := by
    let condHalf : ℤ × ℤ → Prop := fun u =>
      let g₁ := gcdVec u; let g₂ := gcdVec (w.1 - u.1, w.2 - u.2); let d := Nat.gcd g₁ g₂
      (g₁ / d) * 2 ^ (Nat.log 2 (rInfVec (primVec u))) ≤ (g₂ / d) * 2 ^ (Nat.log 2 (rInfVec (primVec (w.1 - u.1, w.2 - u.2))))
    set U1 := U.filter condHalf
    set U2 := U.filter fun u => ¬ condHalf u
    have hPart12 : U = U1 ∪ U2 := by ext u; simp only [U1, U2, Finset.mem_union, Finset.mem_filter]; tauto
    have hDisj12 : Disjoint U1 U2 := Finset.disjoint_left.mpr fun u h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hPart12, Finset.sum_union hDisj12]
    have hBoundU1 : ∑ u ∈ U1, K_gt n E_lo E_max u * K_gt n E_lo E_max (w.1 - u.1, w.2 - u.2) ≤
        ∑ gp ∈ pairs, 600 * (n : ℝ) ^ 2 * (1 + Real.log (4 * (n : ℝ) / (rInfVec w : ℝ))) /
          (((gp.1 / Nat.gcd gp.1 gp.2 : ℕ) : ℝ) * ((gp.2 / Nat.gcd gp.1 gp.2 : ℕ) : ℝ)) := by
      have hSub1 : U1 ⊆ pairs.biUnion fun gp => (openBox n).filter fun u =>
          u ∈ openBox n ∧ (w.1 - u.1, w.2 - u.2) ∈ openBox n ∧
          u ≠ (0, 0) ∧ (w.1 - u.1, w.2 - u.2) ≠ (0, 0) ∧
          E_max < (rInfVec (primVec u) : ℝ) ∧ E_max < (rInfVec (primVec (w.1 - u.1, w.2 - u.2)) : ℝ) ∧
          gcdVec u = gp.1 ∧ gcdVec (w.1 - u.1, w.2 - u.2) = gp.2 ∧
          (gp.1 / Nat.gcd gp.1 gp.2) * 2 ^ (Nat.log 2 (rInfVec (primVec u))) ≤
            (gp.2 / Nat.gcd gp.1 gp.2) * 2 ^ (Nat.log 2 (rInfVec (primVec (w.1 - u.1, w.2 - u.2)))) := by
        intro u hu
        have hu1 := Finset.mem_filter.mp hu
        have huU := Finset.mem_filter.mp hu1.1
        have hG := hGcdB u hu1.1
        refine Finset.mem_biUnion.mpr ⟨(gcdVec u, gcdVec (w.1 - u.1, w.2 - u.2)),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hG.1, hG.2.1⟩, Finset.mem_Icc.mpr ⟨hG.2.2.1, hG.2.2.2.1⟩⟩, hG.2.2.2.2⟩,
          Finset.mem_filter.mpr ⟨huU.1, huU.2.1, huU.2.2.1, huU.2.2.2.1, huU.2.2.2.2.1, huU.2.2.2.2.2.1, huU.2.2.2.2.2.2, rfl, rfl, hu1.2⟩⟩
      calc _ ≤ ∑ gp ∈ pairs, ∑ u ∈ (openBox n).filter fun u =>
                u ∈ openBox n ∧ (w.1 - u.1, w.2 - u.2) ∈ openBox n ∧
                u ≠ (0, 0) ∧ (w.1 - u.1, w.2 - u.2) ≠ (0, 0) ∧
                E_max < (rInfVec (primVec u) : ℝ) ∧ E_max < (rInfVec (primVec (w.1 - u.1, w.2 - u.2)) : ℝ) ∧
                gcdVec u = gp.1 ∧ gcdVec (w.1 - u.1, w.2 - u.2) = gp.2 ∧
                (gp.1 / Nat.gcd gp.1 gp.2) * 2 ^ (Nat.log 2 (rInfVec (primVec u))) ≤
                  (gp.2 / Nat.gcd gp.1 gp.2) * 2 ^ (Nat.log 2 (rInfVec (primVec (w.1 - u.1, w.2 - u.2)))),
                K_gt n E_lo E_max u * K_gt n E_lo E_max (w.1 - u.1, w.2 - u.2) :=
              le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub1 fun _ _ _ => mul_nonneg (K_gt_nonneg _ _ _ _) (K_gt_nonneg _ _ _ _))
                (Geometry.sum_biUnion_le_sum _ _ _ fun _ => mul_nonneg (K_gt_nonneg _ _ _ _) (K_gt_nonneg _ _ _ _))
        _ ≤ _ := Finset.sum_le_sum fun gp hgp => by
              have hp := Finset.mem_filter.mp hgp
              have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp.1).1
              have hp2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp.1).2
              exact hHalfPair w hw hw0 gp.1 gp.2 hp1.1 hp1.2 hp2.1 hp2.2 hp.2
    -- Map `U2` into `U1` via the involution `u ↦ (w.1 - u.1, w.2 - u.2)`!
    have hBoundU2 : ∑ u ∈ U2, K_gt n E_lo E_max u * K_gt n E_lo E_max (w.1 - u.1, w.2 - u.2) ≤
        ∑ u ∈ U1, K_gt n E_lo E_max u * K_gt n E_lo E_max (w.1 - u.1, w.2 - u.2) := by
      let sw : ℤ × ℤ → ℤ × ℤ := fun u => (w.1 - u.1, w.2 - u.2)
      have hSwInv : ∀ u : ℤ × ℤ, sw (sw u) = u := fun u => by dsimp [sw]; ext <;> ring
      have hInj : Set.InjOn sw U2 := fun a _ b _ h => by have := congrArg sw h; rwa [hSwInv, hSwInv] at this
      have hSub : U2.image sw ⊆ U1 := fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        have hu2 := Finset.mem_filter.mp hu
        have huU := Finset.mem_filter.mp hu2.1
        have hSubEq : (w.1 - (sw u).1, w.2 - (sw u).2) = u := hSwInv u
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huU.2.2.1, huU.2.2.1, by rw [hSubEq]; exact huU.2.1,
          huU.2.2.2.2.1, by rw [hSubEq]; exact huU.2.2.2.1, huU.2.2.2.2.2.2, by rw [hSubEq]; exact huU.2.2.2.2.2.1⟩, ?_⟩
        dsimp only [condHalf, sw] at hu2 ⊢
        have hSubEq' : (w.1 - (w.1 - u.1), w.2 - (w.2 - u.2)) = u := by ext <;> ring
        rw [hSubEq', Nat.gcd_comm]
        exact le_of_not_ge hu2.2
      have hEq : ∑ u ∈ U2, K_gt n E_lo E_max u * K_gt n E_lo E_max (w.1 - u.1, w.2 - u.2) =
          ∑ v ∈ U2.image sw, K_gt n E_lo E_max v * K_gt n E_lo E_max (w.1 - v.1, w.2 - v.2) := by
        rw [Finset.sum_image (f := fun v => K_gt n E_lo E_max v * K_gt n E_lo E_max (w.1 - v.1, w.2 - v.2))
          (fun a ha b hb h => hInj ha hb h)]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hSubEq : (w.1 - (sw u).1, w.2 - (sw u).2) = u := by dsimp [sw]; ext <;> ring
        rw [hSubEq, mul_comm]
      rw [hEq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (K_gt_nonneg _ _ _ _) (K_gt_nonneg _ _ _ _)
    linarith
  -- Finally bound `∑ gp ∈ pairs, 1 / (a₁ * a₂) ≤ τ(gcdVec w) * (1 + ln(n / E_max))²`:
  let φ : ℕ × ℕ → (ℕ × ℕ) × ℕ := fun gp => ((Nat.gcd gp.1 gp.2, gp.1 / Nat.gcd gp.1 gp.2), gp.2 / Nat.gcd gp.1 gp.2)
  have hInjφ : Set.InjOn φ pairs := fun p₁ _ p₂ _ hEq => by
    have hg : Nat.gcd p₁.1 p₁.2 = Nat.gcd p₂.1 p₂.2 := congrArg (fun x => x.1.1) hEq
    have hu : p₁.1 / Nat.gcd p₁.1 p₁.2 = p₂.1 / Nat.gcd p₂.1 p₂.2 := congrArg (fun x => x.1.2) hEq
    have hv : p₁.2 / Nat.gcd p₁.1 p₁.2 = p₂.2 / Nat.gcd p₂.1 p₂.2 := congrArg Prod.snd hEq
    ext
    · rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2), ← Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2), hu, hg]
    · rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2), ← Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2), hv, hg]
  have hSubφ : pairs.image φ ⊆ ((gcdVec w).divisors ×ˢ Finset.Icc 1 G_max) ×ˢ Finset.Icc 1 G_max := by
    intro t ht; rcases Finset.mem_image.mp ht with ⟨gp, hgp, rfl⟩
    have hp := Finset.mem_filter.mp hgp
    have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp.1).1
    have hp2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp.1).2
    have hgPos : 0 < Nat.gcd gp.1 gp.2 := Nat.gcd_pos_of_pos_left gp.2 hp1.1
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hp.2, (gcdVec_pos_of_ne_zero hw0).ne'⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.gcd_le_left gp.2 hp1.1) hgPos, le_trans (Nat.div_le_self _ _) hp1.2⟩⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.gcd_le_right gp.1 hp2.1) hgPos, le_trans (Nat.div_le_self _ _) hp2.2⟩⟩
  have hSumPairs : ∑ gp ∈ pairs, (1 : ℝ) / (((gp.1 / Nat.gcd gp.1 gp.2 : ℕ) : ℝ) * ((gp.2 / Nat.gcd gp.1 gp.2 : ℕ) : ℝ)) ≤
      ((gcdVec w).divisors.card : ℝ) * (1 + Real.log ((n : ℝ) / E_max)) ^ 2 := by
    have hEqImg : ∑ gp ∈ pairs, (1 : ℝ) / (((gp.1 / Nat.gcd gp.1 gp.2 : ℕ) : ℝ) * ((gp.2 / Nat.gcd gp.1 gp.2 : ℕ) : ℝ)) =
        ∑ t ∈ pairs.image φ, (1 : ℝ) / ((t.1.2 : ℝ) * (t.2 : ℝ)) := by
      rw [Finset.sum_image (f := fun t : (ℕ × ℕ) × ℕ => (1 : ℝ) / ((t.1.2 : ℝ) * (t.2 : ℝ))) (fun a ha b hb h => hInjφ ha hb h)]
    rw [hEqImg]
    have hHarmG : ∑ a ∈ Finset.Icc 1 G_max, (1 : ℝ) / (a : ℝ) ≤ 1 + Real.log ((n : ℝ) / E_max) :=
      le_trans (harmonic_sum_le hGmax1) (by
        have hLog := Real.log_le_log (Nat.cast_pos.mpr hGmax1) hGmaxLe; linarith)
    calc _ ≤ ∑ t ∈ ((gcdVec w).divisors ×ˢ Finset.Icc 1 G_max) ×ˢ Finset.Icc 1 G_max,
              (1 : ℝ) / ((t.1.2 : ℝ) * (t.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSubφ (fun _ _ _ => by positivity)
      _ = ((gcdVec w).divisors.card : ℝ) * (∑ a ∈ Finset.Icc 1 G_max, (1 : ℝ) / (a : ℝ)) ^ 2 := by
          rw [Finset.sum_product, Finset.sum_product]
          have hIn : ∀ a₁ : ℕ, ∑ a₂ ∈ Finset.Icc 1 G_max, (1 : ℝ) / ((a₁ : ℝ) * (a₂ : ℝ)) =
              ((1 : ℝ) / (a₁ : ℝ)) * ∑ a₂ ∈ Finset.Icc 1 G_max, (1 : ℝ) / (a₂ : ℝ) := fun a₁ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          simp_rw [hIn]
          have hMid : ∑ a₁ ∈ Finset.Icc 1 G_max,
              ((1 : ℝ) / (a₁ : ℝ)) * ∑ a₂ ∈ Finset.Icc 1 G_max, (1 : ℝ) / (a₂ : ℝ) =
              (∑ a ∈ Finset.Icc 1 G_max, (1 : ℝ) / (a : ℝ)) ^ 2 := by
            rw [← Finset.sum_mul, sq]
          simp_rw [hMid]
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((gcdVec w).divisors.card : ℝ) * (1 + Real.log ((n : ℝ) / E_max)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hHarmG 2) (Nat.cast_nonneg _)
  calc _ ≤ 2 * ∑ gp ∈ pairs, 600 * (n : ℝ) ^ 2 * (1 + Real.log (4 * (n : ℝ) / (rInfVec w : ℝ))) /
            (((gp.1 / Nat.gcd gp.1 gp.2 : ℕ) : ℝ) * ((gp.2 / Nat.gcd gp.1 gp.2 : ℕ) : ℝ)) := hSplitU
    _ = 1200 * (n : ℝ) ^ 2 * (1 + Real.log (4 * (n : ℝ) / (rInfVec w : ℝ))) *
          ∑ gp ∈ pairs, (1 : ℝ) / (((gp.1 / Nat.gcd gp.1 gp.2 : ℕ) : ℝ) * ((gp.2 / Nat.gcd gp.1 gp.2 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 1200 * (n : ℝ) ^ 2 * (1 + Real.log (4 * (n : ℝ) / (rInfVec w : ℝ))) *
          (((gcdVec w).divisors.card : ℝ) * (1 + Real.log ((n : ℝ) / E_max)) ^ 2) :=
        mul_le_mul_of_nonneg_left hSumPairs (by positivity)
    _ = _ := by ring

/-- **Estimate (c) Master Steep `L⁴` Parseval Bound**:
    For ALL `1 ≤ E_max ≤ n` with `2 * n ≤ E_max²`, `N ≥ 4 * n`, and unit-bounded ray-constant `φ`:
    ```
      (1 / N²) ∑_ξ ‖K̂_>^φ(ξ)‖⁴ ≤ 576 * n⁶ / E_max² + 5 * 10^{10} * n⁶ * (1 + ln(n / E_max))⁴!
    ``` -/
theorem L4_K_gtMod_parseval {N n : ℕ} [NeZero N] (hn : 1 ≤ n) (hN : 4 * n ≤ N)
    {E_lo E_max : ℝ} (hE1 : 1 ≤ E_max) (hEn : E_max ≤ (n : ℝ)) (hE2 : 2 * (n : ℝ) ≤ E_max ^ 2)
    {φ : ℤ × ℤ → ℂ} (hφ : ∀ e, ‖φ e‖ ≤ 1) :
    ((1 : ℝ) / ((N : ℝ) ^ 2)) *
      ∑ ξ : ZMod N × ZMod N, ‖dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ)) ξ‖ ^ 4 ≤
      576 * (n : ℝ) ^ 6 / E_max ^ 2 +
      50000000000 * (n : ℝ) ^ 6 * (1 + Real.log ((n : ℝ) / E_max)) ^ 4 := by
  rw [parseval_L4_2D]
  have hConv : conv2D N (embedTorusC N n (K_gtMod n E_lo E_max φ)) (embedTorusC N n (K_gtMod n E_lo E_max φ)) =
      embedTorusC N n (convZC n (K_gtMod n E_lo E_max φ) (K_gtMod n E_lo E_max φ)) :=
    funext fun z => conv2D_embedTorusC_eq hN _ _ (fun _ h => K_gtMod_eq_zero_of_not_box h) (fun _ h => K_gtMod_eq_zero_of_not_box h) z
  rw [hConv, sum_normSq_embedTorusC hN]
  have hPtLe : ∀ w ∈ openBox (2 * n),
      ‖convZC n (K_gtMod n E_lo E_max φ) (K_gtMod n E_lo E_max φ) w‖ ^ 2 ≤
        (convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) w) ^ 2 := fun w _ => by
    have hNorm : ‖convZC n (K_gtMod n E_lo E_max φ) (K_gtMod n E_lo E_max φ) w‖ ≤
        convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) w := by
      unfold convZC convZ
      calc ‖∑ u ∈ openBox n, _‖
          ≤ ∑ u ∈ openBox n, ‖K_gtMod n E_lo E_max φ u * K_gtMod n E_lo E_max φ (w.1 - u.1, w.2 - u.2)‖ := norm_sum_le _ _
        _ ≤ ∑ u ∈ openBox n, K_gt n E_lo E_max u * K_gt n E_lo E_max (w.1 - u.1, w.2 - u.2) :=
            Finset.sum_le_sum fun u _ => by rw [norm_mul]; exact mul_le_mul (norm_K_gtMod_le hφ u) (norm_K_gtMod_le hφ _) (norm_nonneg _) (K_gt_nonneg _ _ _ _)
        _ ≤ ∑ u ∈ intBox n, K_gt n E_lo E_max u * K_gt n E_lo E_max (w.1 - u.1, w.2 - u.2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => mul_nonneg (K_gt_nonneg _ _ _ _) (K_gt_nonneg _ _ _ _)
    exact pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  have h0Mem : (0, 0) ∈ openBox (2 * n) := mem_openBox_iff.mpr (by simp; omega)
  have hSplit0 : ∑ w ∈ openBox (2 * n), (convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) w) ^ 2 =
      (convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) (0, 0)) ^ 2 +
      ∑ w ∈ (openBox (2 * n)).erase (0, 0), (convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) w) ^ 2 :=
    (Finset.add_sum_erase _ _ h0Mem).symm
  have hZeroSq : (convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) (0, 0)) ^ 2 ≤ 576 * (n : ℝ) ^ 6 / E_max ^ 2 := by
    have h0NN : 0 ≤ convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) (0, 0) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (K_gt_nonneg _ _ _ _) (K_gt_nonneg _ _ _ _)
    have hSq := pow_le_pow_left₀ h0NN (convZ_K_gt_zero_le n hE1) 2
    linarith [show (24 * (n : ℝ) ^ 3 / E_max) ^ 2 = 576 * (n : ℝ) ^ 6 / E_max ^ 2 by ring]
  -- Bound the `L²` geometric weight `∑_{w ≠ 0} τ(gcdVec w)² * (1 + ln(4 n / rInfVec w))² ≤ 32000 * n²`:
  have hGeoL2 : ∑ w ∈ (openBox (2 * n)).erase (0, 0),
      ((gcdVec w).divisors.card : ℝ) ^ 2 * (1 + Real.log (4 * (n : ℝ) / (rInfVec w : ℝ))) ^ 2 ≤ 32000 * (n : ℝ) ^ 2 := by
    set Wnz := (openBox (2 * n)).erase (0, 0)
    have hSubG : Wnz ⊆ (Finset.Icc 1 (2 * n)).biUnion fun g => Wnz.filter fun w => gcdVec w = g := by
      intro w hw
      have hwB := mem_openBox_iff.mp (Finset.mem_of_mem_erase hw)
      have hwNe := Finset.ne_of_mem_erase hw
      have hgPos : 1 ≤ gcdVec w := gcdVec_pos_of_ne_zero hwNe
      have hgLe : gcdVec w ≤ 2 * n := by
        have hEq := mul_primVec_eq w
        have hr1 : 1 ≤ rInfVec (primVec w) := (rInfVec_primVec_bounds_of_openBox (Finset.mem_of_mem_erase hw) hwNe).1
        have hx : w.1.natAbs = gcdVec w * (primVec w).1.natAbs := by
          have := congrArg (fun p : ℤ × ℤ => p.1.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
        have hy : w.2.natAbs = gcdVec w * (primVec w).2.natAbs := by
          have := congrArg (fun p : ℤ × ℤ => p.2.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
        have hInf : gcdVec w * rInfVec (primVec w) = rInfVec w := by unfold rInfVec; rw [hx, hy, Nat.mul_max_mul_left]
        have hLt : rInfVec w < 2 * n := by unfold rInfVec; omega
        have : gcdVec w ≤ gcdVec w * rInfVec (primVec w) := Nat.le_mul_of_pos_right _ hr1
        omega
      exact Finset.mem_biUnion.mpr ⟨gcdVec w, Finset.mem_Icc.mpr ⟨hgPos, hgLe⟩, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
    have hPerG : ∀ g ∈ Finset.Icc 1 (2 * n),
        ∑ w ∈ Wnz.filter (fun w => gcdVec w = g),
          ((gcdVec w).divisors.card : ℝ) ^ 2 * (1 + Real.log (4 * (n : ℝ) / (rInfVec w : ℝ))) ^ 2 ≤
        2000 * (n : ℝ) ^ 2 * (((g.divisors.card : ℝ) ^ 2) / ((g : ℝ) ^ 2)) := by
      intro g hg
      have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
      have hgPos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg1
      set Wg := Wnz.filter fun w => gcdVec w = g
      set M := (2 * n) / g
      have hSubR : Wg ⊆ (Finset.Icc 1 M).biUnion fun r => Wg.filter fun w => rInfVec (primVec w) = r := by
        intro w hw
        have hwF := Finset.mem_filter.mp hw
        have hwNe := Finset.ne_of_mem_erase hwF.1
        have hwB := mem_openBox_iff.mp (Finset.mem_of_mem_erase hwF.1)
        have hr1 : 1 ≤ rInfVec (primVec w) := (rInfVec_primVec_bounds_of_openBox (Finset.mem_of_mem_erase hwF.1) hwNe).1
        have hEq := mul_primVec_eq w; rw [hwF.2] at hEq
        have hx : w.1.natAbs = g * (primVec w).1.natAbs := by
          have := congrArg (fun p : ℤ × ℤ => p.1.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
        have hy : w.2.natAbs = g * (primVec w).2.natAbs := by
          have := congrArg (fun p : ℤ × ℤ => p.2.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
        have hInf : g * rInfVec (primVec w) = rInfVec w := by unfold rInfVec; rw [hx, hy, Nat.mul_max_mul_left]
        have hLt : g * rInfVec (primVec w) ≤ 2 * n := by rw [hInf]; unfold rInfVec; omega
        exact Finset.mem_biUnion.mpr ⟨rInfVec (primVec w), Finset.mem_Icc.mpr ⟨hr1, (Nat.le_div_iff_mul_le hg1).mpr (by linarith)⟩,
          Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
      have hPerR : ∀ r ∈ Finset.Icc 1 M,
          ∑ w ∈ Wg.filter (fun w => rInfVec (primVec w) = r),
            ((gcdVec w).divisors.card : ℝ) ^ 2 * (1 + Real.log (4 * (n : ℝ) / (rInfVec w : ℝ))) ^ 2 ≤
          ((g.divisors.card : ℝ) ^ 2) * (600 * (n : ℝ) / (g : ℝ)) * Real.sqrt ((r : ℝ) * ((g : ℝ) / (n : ℝ))) * 0 +
          ((g.divisors.card : ℝ) ^ 2) * (300 * Real.sqrt (4 * (n : ℝ) / (g : ℝ)) * Real.sqrt (r : ℝ)) := by
        intro r hr
        rw [mul_zero, zero_add]
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
        set Wgr := Wg.filter fun w => rInfVec (primVec w) = r
        have hInjW : Set.InjOn primVec Wgr := fun w₁ hw₁ w₂ hw₂ hEq => by
          have hg1' := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).2
          have hg2' := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).2
          rw [← mul_primVec_eq w₁, ← mul_primVec_eq w₂, hg1', hg2', hEq]
        have hSubE : Wgr.image primVec ⊆ (intBox r).filter fun e => rInfVec e = r := fun e he => by
          rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
          have hrEq := (Finset.mem_filter.mp hw).2
          refine Finset.mem_filter.mpr ⟨?_, hrEq⟩
          simp only [intBox, Finset.mem_product, Finset.mem_Icc]; unfold rInfVec at hrEq; omega
        have hCardWgr : (Wgr.card : ℝ) ≤ 12 * (r : ℝ) := by
          have hNat : Wgr.card ≤ ((intBox r).filter fun e => rInfVec e = r).card := by
            rw [← Finset.card_image_of_injOn hInjW]; exact Finset.card_le_card hSubE
          exact_mod_cast le_trans hNat (card_rInfVec_eq_le r hr1)
        have hEachW : ∀ w ∈ Wgr,
            ((gcdVec w).divisors.card : ℝ) ^ 2 * (1 + Real.log (4 * (n : ℝ) / (rInfVec w : ℝ))) ^ 2 ≤
            ((g.divisors.card : ℝ) ^ 2) * (25 * Real.sqrt (4 * (n : ℝ) / ((g : ℝ) * (r : ℝ)))) := by
          intro w hw
          have hwF := Finset.mem_filter.mp hw
          have hwG := Finset.mem_filter.mp hwF.1
          rw [hwG.2]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hInfEq : rInfVec w = g * r := by
            have hEq := mul_primVec_eq w; rw [hwG.2] at hEq
            have hx : w.1.natAbs = g * (primVec w).1.natAbs := by
              have := congrArg (fun p : ℤ × ℤ => p.1.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
            have hy : w.2.natAbs = g * (primVec w).2.natAbs := by
              have := congrArg (fun p : ℤ × ℤ => p.2.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
            have hInf : rInfVec w = g * rInfVec (primVec w) := by
              unfold rInfVec; rw [hx, hy, Nat.mul_max_mul_left]
            rw [hInf, hwF.2]
          have hGe1 : (1 : ℝ) ≤ 4 * (n : ℝ) / ((g : ℝ) * (r : ℝ)) := by
            have hLe : g * r ≤ 2 * n := by
              have h1 := (Finset.mem_Icc.mp hr).2
              exact le_trans (Nat.mul_le_mul_left g h1) (Nat.mul_div_le (2 * n) g)
            rw [one_le_div (by positivity)]; have : (g : ℝ) * (r : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hLe
            linarith [show (0 : ℝ) < (n : ℝ) by positivity]
          have hLog5 := one_add_log_le_five_rpow_quarter hGe1
          have hSq := pow_le_pow_left₀ (by have := Real.log_nonneg hGe1; linarith) hLog5 2
          have hRpowSq : (5 * (4 * (n : ℝ) / ((g : ℝ) * (r : ℝ))) ^ ((1 : ℝ) / 4)) ^ 2 =
              25 * Real.sqrt (4 * (n : ℝ) / ((g : ℝ) * (r : ℝ))) := by
            rw [mul_pow, ← Real.rpow_natCast (_ ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul (by positivity),
                show ((1 : ℝ) / 4) * (2 : ℕ) = (1 : ℝ) / 2 by push_cast; ring, ← Real.sqrt_eq_rpow]; norm_num
          rw [hInfEq, Nat.cast_mul]; linarith
        calc _ ≤ (Wgr.card : ℝ) * (((g.divisors.card : ℝ) ^ 2) * (25 * Real.sqrt (4 * (n : ℝ) / ((g : ℝ) * (r : ℝ))))) :=
              le_trans (Finset.sum_le_sum hEachW) (by simp)
          _ ≤ (12 * (r : ℝ)) * (((g.divisors.card : ℝ) ^ 2) * (25 * Real.sqrt (4 * (n : ℝ) / ((g : ℝ) * (r : ℝ))))) :=
              mul_le_mul_of_nonneg_right hCardWgr (by positivity)
          _ = ((g.divisors.card : ℝ) ^ 2) * (300 * Real.sqrt (4 * (n : ℝ) / (g : ℝ)) * Real.sqrt (r : ℝ)) := by
              have hDiv : 4 * (n : ℝ) / ((g : ℝ) * (r : ℝ)) = (4 * (n : ℝ) / (g : ℝ)) / (r : ℝ) := by ring
              rw [hDiv, Real.sqrt_div (by positivity)]
              have hSr : (r : ℝ) / Real.sqrt (r : ℝ) = Real.sqrt (r : ℝ) := by
                rw [div_eq_iff (Real.sqrt_pos.mpr hrPos).ne', Real.mul_self_sqrt hrPos.le]
              calc (12 * (r : ℝ)) * (((g.divisors.card : ℝ) ^ 2) * (25 * (Real.sqrt (4 * (n : ℝ) / (g : ℝ)) / Real.sqrt (r : ℝ))))
                  = ((g.divisors.card : ℝ) ^ 2) * (300 * Real.sqrt (4 * (n : ℝ) / (g : ℝ)) * ((r : ℝ) / Real.sqrt (r : ℝ))) := by ring
                _ = _ := by rw [hSr]
      have hMLe : (M : ℝ) ≤ 2 * (n : ℝ) / (g : ℝ) := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using Nat.cast_div_le (m := 2 * n) (n := g) (α := ℝ)
      calc _ ≤ ∑ r ∈ Finset.Icc 1 M, ((g.divisors.card : ℝ) ^ 2) * (300 * Real.sqrt (4 * (n : ℝ) / (g : ℝ)) * Real.sqrt (r : ℝ)) := by
            refine le_trans (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSubR fun _ _ _ => by positivity)
              (Geometry.sum_biUnion_le_sum _ _ _ fun _ => by positivity)) ?_
            exact Finset.sum_le_sum fun r hr => by simpa only [mul_zero, zero_add] using hPerR r hr
        _ ≤ ∑ _r ∈ Finset.Icc 1 M, ((g.divisors.card : ℝ) ^ 2) * (300 * Real.sqrt (4 * (n : ℝ) / (g : ℝ)) * Real.sqrt (2 * (n : ℝ) / (g : ℝ))) :=
            Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (le_trans (by exact_mod_cast (Finset.mem_Icc.mp hr).2) hMLe)) (by positivity)) (sq_nonneg _)
        _ = (M : ℝ) * (((g.divisors.card : ℝ) ^ 2) * (300 * Real.sqrt (4 * (n : ℝ) / (g : ℝ)) * Real.sqrt (2 * (n : ℝ) / (g : ℝ)))) := by simp
        _ ≤ (2 * (n : ℝ) / (g : ℝ)) * (((g.divisors.card : ℝ) ^ 2) * (300 * Real.sqrt (4 * (n : ℝ) / (g : ℝ)) * Real.sqrt (2 * (n : ℝ) / (g : ℝ)))) :=
            mul_le_mul_of_nonneg_right hMLe (by positivity)
        _ ≤ 2000 * (n : ℝ) ^ 2 * (((g.divisors.card : ℝ) ^ 2) / ((g : ℝ) ^ 2)) := by
            have hSqProd : Real.sqrt (4 * (n : ℝ) / (g : ℝ)) * Real.sqrt (2 * (n : ℝ) / (g : ℝ)) ≤ 3 * ((n : ℝ) / (g : ℝ)) := by
              rw [← Real.sqrt_mul (by positivity)]
              have h1 : 4 * (n : ℝ) / (g : ℝ) * (2 * (n : ℝ) / (g : ℝ)) ≤ (3 * ((n : ℝ) / (g : ℝ))) ^ 2 := by
                have hEq8 : 4 * (n : ℝ) / (g : ℝ) * (2 * (n : ℝ) / (g : ℝ)) = 8 * ((n : ℝ) / (g : ℝ)) ^ 2 := by ring
                have hEq9 : (3 * ((n : ℝ) / (g : ℝ))) ^ 2 = 9 * ((n : ℝ) / (g : ℝ)) ^ 2 := by ring
                rw [hEq8, hEq9]
                linarith [show (0 : ℝ) ≤ ((n : ℝ) / (g : ℝ)) ^ 2 by positivity]
              exact le_trans (Real.sqrt_le_sqrt h1) (Real.sqrt_sq (by positivity)).le
            calc (2 * (n : ℝ) / (g : ℝ)) * (((g.divisors.card : ℝ) ^ 2) * (300 * Real.sqrt (4 * (n : ℝ) / (g : ℝ)) * Real.sqrt (2 * (n : ℝ) / (g : ℝ))))
                = (2 * (n : ℝ) / (g : ℝ)) * ((g.divisors.card : ℝ) ^ 2) * 300 * (Real.sqrt (4 * (n : ℝ) / (g : ℝ)) * Real.sqrt (2 * (n : ℝ) / (g : ℝ))) := by ring
              _ ≤ (2 * (n : ℝ) / (g : ℝ)) * ((g.divisors.card : ℝ) ^ 2) * 300 * (3 * ((n : ℝ) / (g : ℝ))) :=
                  mul_le_mul_of_nonneg_left hSqProd (by positivity)
              _ = 1800 * (n : ℝ) ^ 2 * (((g.divisors.card : ℝ) ^ 2) / ((g : ℝ) ^ 2)) := by ring
              _ ≤ 2000 * (n : ℝ) ^ 2 * (((g.divisors.card : ℝ) ^ 2) / ((g : ℝ) ^ 2)) := by
                  linarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 * (((g.divisors.card : ℝ) ^ 2) / ((g : ℝ) ^ 2)) by positivity]
    calc _ ≤ ∑ g ∈ Finset.Icc 1 (2 * n), 2000 * (n : ℝ) ^ 2 * (((g.divisors.card : ℝ) ^ 2) / ((g : ℝ) ^ 2)) :=
          le_trans (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSubG fun _ _ _ => by positivity)
            (Geometry.sum_biUnion_le_sum _ _ _ fun _ => by positivity)) (Finset.sum_le_sum hPerG)
      _ = 2000 * (n : ℝ) ^ 2 * ∑ g ∈ Finset.Icc 1 (2 * n), ((g.divisors.card : ℝ) ^ 2) / ((g : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2000 * (n : ℝ) ^ 2 * 16 := mul_le_mul_of_nonneg_left (sum_tau_sq_div_sq_le_16 (2 * n)) (by positivity)
      _ = 32000 * (n : ℝ) ^ 2 := by ring
  have hNzSq : ∑ w ∈ (openBox (2 * n)).erase (0, 0), (convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) w) ^ 2 ≤
      50000000000 * (n : ℝ) ^ 6 * (1 + Real.log ((n : ℝ) / E_max)) ^ 4 := by
    have hPerW : ∀ w ∈ (openBox (2 * n)).erase (0, 0),
        (convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) w) ^ 2 ≤
          ((1200 : ℝ) ^ 2 * (n : ℝ) ^ 4 * (1 + Real.log ((n : ℝ) / E_max)) ^ 4) *
          (((gcdVec w).divisors.card : ℝ) ^ 2 * (1 + Real.log (4 * (n : ℝ) / (rInfVec w : ℝ))) ^ 2) := fun w hw => by
      have h0NN : 0 ≤ convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) w :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (K_gt_nonneg _ _ _ _) (K_gt_nonneg _ _ _ _)
      have hSq := pow_le_pow_left₀ h0NN (convZ_K_gt_ne_zero_le n hn hE1 hEn hE2 w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw)) 2
      linarith [show (1200 * (n : ℝ) ^ 2 * (1 + Real.log (4 * (n : ℝ) / (rInfVec w : ℝ))) *
          ((gcdVec w).divisors.card : ℝ) * (1 + Real.log ((n : ℝ) / E_max)) ^ 2) ^ 2 =
          ((1200 : ℝ) ^ 2 * (n : ℝ) ^ 4 * (1 + Real.log ((n : ℝ) / E_max)) ^ 4) *
          (((gcdVec w).divisors.card : ℝ) ^ 2 * (1 + Real.log (4 * (n : ℝ) / (rInfVec w : ℝ))) ^ 2) by ring]
    calc _ ≤ ((1200 : ℝ) ^ 2 * (n : ℝ) ^ 4 * (1 + Real.log ((n : ℝ) / E_max)) ^ 4) *
              ∑ w ∈ (openBox (2 * n)).erase (0, 0),
                ((gcdVec w).divisors.card : ℝ) ^ 2 * (1 + Real.log (4 * (n : ℝ) / (rInfVec w : ℝ))) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hPerW
      _ ≤ ((1200 : ℝ) ^ 2 * (n : ℝ) ^ 4 * (1 + Real.log ((n : ℝ) / E_max)) ^ 4) * (32000 * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hGeoL2 (by positivity)
      _ ≤ 50000000000 * (n : ℝ) ^ 6 * (1 + Real.log ((n : ℝ) / E_max)) ^ 4 := by
            have hNN : 0 ≤ (n : ℝ) ^ 6 * (1 + Real.log ((n : ℝ) / E_max)) ^ 4 := by positivity
            nlinarith
  calc ∑ w ∈ openBox (2 * n), ‖convZC n (K_gtMod n E_lo E_max φ) (K_gtMod n E_lo E_max φ) w‖ ^ 2
      ≤ ∑ w ∈ openBox (2 * n), (convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) w) ^ 2 := Finset.sum_le_sum hPtLe
    _ ≤ 576 * (n : ℝ) ^ 6 / E_max ^ 2 + 50000000000 * (n : ℝ) ^ 6 * (1 + Real.log ((n : ℝ) / E_max)) ^ 4 := by
        rw [hSplit0]; linarith

/-! ### 2B. Ray-Sum Reduction, Major Arcs (`Estimate (d)`) & Minor Arcs (`Estimate (e)`) -/

lemma dirKernCap_mono_H {H₁ H₂ : ℝ} (h : H₁ ≤ H₂) (α : ℝ) :
    dirKernCap H₁ α ≤ dirKernCap H₂ α := by
  unfold dirKernCap; split_ifs
  · exact h
  · exact min_le_min_right _ h

lemma dirKernCap_neg (H α : ℝ) : dirKernCap H (-α) = dirKernCap H α := by
  unfold dirKernCap; rw [distToInt_neg]

lemma dirKernCap_add_int (H α : ℝ) (m : ℤ) :
    dirKernCap H (α + (m : ℝ)) = dirKernCap H α := by
  unfold dirKernCap; rw [distToInt_add_int]

lemma dirKernCap_sub_int (H α : ℝ) (m : ℤ) :
    dirKernCap H (α - (m : ℝ)) = dirKernCap H α := by
  unfold dirKernCap; rw [distToInt_sub_int]

lemma e1D_intCast {N : ℕ} [NeZero N] (z : ℤ) :
    e1D N (z : ZMod N) = Complex.exp ((2 * Real.pi * ((z : ℝ) / (N : ℝ)) : ℝ) * Complex.I) := by
  have hNpos : 0 < N := NeZero.pos N
  have hNZpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hNpos
  set q : ℤ := z / (N : ℤ)
  set r : ℕ := (z % (N : ℤ)).toNat
  have hrZ : (r : ℤ) = z % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hNZpos.ne')
  have hDiv : (N : ℤ) * q + (r : ℤ) = z := by rw [hrZ]; exact Int.mul_ediv_add_emod z (N : ℤ)
  have hModEq : (z : ZMod N) = (r : ZMod N) := by
    rw [← hDiv, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add]
  rw [hModEq, e1D_of_nat_cast]
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNpos).ne'
  have hSplit : ((2 * Real.pi * ((z : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * Complex.I * ((r : ℂ) / (N : ℂ)) + (q : ℤ) * (2 * Real.pi * Complex.I) := by
    have hCast : (z : ℝ) = (N : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hDiv.symm
    have hRatio : (z : ℝ) / (N : ℝ) = (r : ℝ) / (N : ℝ) + (q : ℝ) := by rw [hCast]; field_simp [hNne]; ring
    rw [hRatio]; push_cast; ring
  rw [hSplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma chi2D_neg_toTorus_eq_exp {N : ℕ} [NeZero N] (ξ : ZMod N × ZMod N) (w : ℤ × ℤ) :
    chi2D N ξ (-(toTorus N w)) =
      Complex.exp ((2 * Real.pi *
        (-(((ξ.1.val : ℝ) / (N : ℝ)) * (w.1 : ℝ) + ((ξ.2.val : ℝ) / (N : ℝ)) * (w.2 : ℝ))) : ℝ) * Complex.I) := by
  unfold chi2D toTorus
  have hCast : ξ.1 * (-(w.1 : ZMod N)) + ξ.2 * (-(w.2 : ZMod N)) =
      (((-(ξ.1.val : ℤ) * w.1 - (ξ.2.val : ℤ) * w.2 : ℤ)) : ZMod N) := by
    push_cast; simp; ring
  simp only [Prod.fst_neg, Prod.snd_neg]
  rw [hCast, e1D_intCast]
  congr 2; push_cast; ring

lemma gcdVec_mul_nat_eq {e : ℤ × ℤ} (he : IsPrimitiveVec e) (g : ℕ) :
    gcdVec ((g : ℤ) * e.1, (g : ℤ) * e.2) = g := by
  unfold gcdVec
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
  have h1 : Nat.gcd e.1.natAbs e.2.natAbs = 1 := he
  rw [h1, mul_one]

lemma primVec_mul_nat_eq {e : ℤ × ℤ} (he : IsPrimitiveVec e) {g : ℕ} (hg : 1 ≤ g) :
    primVec ((g : ℤ) * e.1, (g : ℤ) * e.2) = e := by
  unfold primVec
  rw [gcdVec_mul_nat_eq he g]
  have hgZ : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  exact Prod.ext (Int.mul_ediv_cancel_left e.1 hgZ) (Int.mul_ediv_cancel_left e.2 hgZ)

/-- Nonnegative ray-collapsed Dirichlet-kernel majorant for `‖K̂_≤^φ(ξ)‖` over shells `r ∈ [R_lo, R_hi]`. -/
noncomputable def raySumK (n R_lo R_hi : ℕ) (α₁ α₂ : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc R_lo R_hi,
    ((n : ℝ) / (r : ℝ)) *
      ∑ e ∈ (intBox r).filter (fun e => rInfVec e = r),
        dirKernCap ((n : ℝ) / (r : ℝ)) (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ))

/-- **Ray-Sum Master Reduction**: for any ray-constant unit-modulus modulation `φ`,
    `‖K̂_≤^φ(ξ)‖ ≤ raySumK n R_lo R_hi (ξ₁/N) (ξ₂/N)`! -/
theorem norm_dft2D_K_leMod_le_raySum {N n : ℕ} [NeZero N] (hn : 1 ≤ n) (hN : 4 * n ≤ N)
    {E_lo E_max : ℝ} (hElo : 0 ≤ E_lo) {φ : ℤ × ℤ → ℂ} (hφ : ∀ e, ‖φ e‖ ≤ 1)
    (ξ : ZMod N × ZMod N) :
    ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) ξ‖ ≤
      raySumK n (max 1 (Nat.floor E_lo + 1)) (min n (Nat.floor E_max))
        ((ξ.1.val : ℝ) / (N : ℝ)) ((ξ.2.val : ℝ) / (N : ℝ)) := by
  set α₁ : ℝ := (ξ.1.val : ℝ) / (N : ℝ)
  set α₂ : ℝ := (ξ.2.val : ℝ) / (N : ℝ)
  set R_lo : ℕ := max 1 (Nat.floor E_lo + 1)
  set R_hi : ℕ := min n (Nat.floor E_max)
  rw [dft2D_embedTorusC_eq_openBox hN _ (fun _ h => K_leMod_eq_zero_of_not_box h)]
  set U := (openBox n).filter fun w =>
    w ≠ (0, 0) ∧ E_lo < (rInfVec (primVec w) : ℝ) ∧ (rInfVec (primVec w) : ℝ) ≤ E_max
  have hResU : ∑ w ∈ openBox n, K_leMod n E_lo E_max φ w * chi2D N ξ (-(toTorus N w)) =
      ∑ w ∈ U, K_leMod n E_lo E_max φ w * chi2D N ξ (-(toTorus N w)) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun w hw hwNot => ?_
    have h0 : K_leMod n E_lo E_max φ w = 0 := by
      unfold K_leMod K_le K0
      split_ifs with h1 h2
      · exfalso; exact hwNot (Finset.mem_filter.mpr ⟨hw, h2.2.1, h2.1, h1⟩)
      all_goals simp
    rw [h0, zero_mul]
  rw [hResU]
  -- Partition `U` by `(r, e)` where `r ∈ Icc R_lo R_hi` and `e ∈ P_r := {e ∈ intBox r | rInfVec e = r ∧ IsPrimitiveVec e}`:
  let P_r : ℕ → Finset (ℤ × ℤ) := fun r => (intBox r).filter fun e => rInfVec e = r ∧ IsPrimitiveVec e
  let ray : ℤ × ℤ → Finset (ℤ × ℤ) := fun e => U.filter fun w => primVec w = e
  have hPartU : U = (Finset.Icc R_lo R_hi).biUnion fun r => (P_r r).biUnion ray := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_Icc, P_r, ray, Finset.mem_filter]
    constructor
    · intro hw
      have hwF := Finset.mem_filter.mp hw
      have hrB := rInfVec_primVec_bounds_of_openBox hwF.1 hwF.2.1
      have hrGeLo : R_lo ≤ rInfVec (primVec w) := by
        dsimp only [R_lo]; refine max_le hrB.1 ?_
        have hFl : (Nat.floor E_lo : ℝ) ≤ E_lo := Nat.floor_le hElo
        have hLt : (Nat.floor E_lo : ℝ) < (rInfVec (primVec w) : ℝ) := lt_of_le_of_lt hFl hwF.2.2.1
        have : Nat.floor E_lo < rInfVec (primVec w) := by exact_mod_cast hLt
        omega
      have hrLeHi : rInfVec (primVec w) ≤ R_hi := by
        dsimp only [R_hi]; refine le_min hrB.2 ?_
        have hEmax0 : 0 ≤ E_max := le_trans (Nat.cast_nonneg _) hwF.2.2.2
        exact (Nat.le_floor_iff hEmax0).mpr hwF.2.2.2
      have hInBox : primVec w ∈ intBox (rInfVec (primVec w)) := by
        simp only [intBox, Finset.mem_product, Finset.mem_Icc]; unfold rInfVec; omega
      exact ⟨rInfVec (primVec w), ⟨hrGeLo, hrLeHi⟩, primVec w, ⟨hInBox, rfl, isPrimitiveVec_primVec hwF.2.1⟩, hw, rfl⟩
    · rintro ⟨_, _, _, _, hw, _⟩; exact hw
  have hDisjR : (Finset.Icc R_lo R_hi : Set ℕ).PairwiseDisjoint (fun r => (P_r r).biUnion ray) := by
    intro r₁ _ r₂ _ hne; show Disjoint _ _; rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨e₁, he₁, hw₁⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨e₂, he₂, hw₂⟩
    have hEq1 := (Finset.mem_filter.mp hw₁).2; have hEq2 := (Finset.mem_filter.mp hw₂).2
    have hr1 := (Finset.mem_filter.mp he₁).2.1; have hr2 := (Finset.mem_filter.mp he₂).2.1
    rw [← hEq1] at hr1; rw [← hEq2] at hr2; exact hne (hr1.symm.trans hr2)
  have hDisjE : ∀ r, (P_r r : Set (ℤ × ℤ)).PairwiseDisjoint ray := fun r e₁ _ e₂ _ hne => by
    show Disjoint _ _; rw [Finset.disjoint_left]
    intro w h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hPartU, Finset.sum_biUnion hDisjR]
  calc ‖∑ r ∈ Finset.Icc R_lo R_hi, ∑ w ∈ (P_r r).biUnion ray, K_leMod n E_lo E_max φ w * chi2D N ξ (-(toTorus N w))‖
      ≤ ∑ r ∈ Finset.Icc R_lo R_hi, ‖∑ w ∈ (P_r r).biUnion ray, K_leMod n E_lo E_max φ w * chi2D N ξ (-(toTorus N w))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.Icc R_lo R_hi,
          ∑ e ∈ P_r r, ‖∑ w ∈ ray e, K_leMod n E_lo E_max φ w * chi2D N ξ (-(toTorus N w))‖ :=
        Finset.sum_le_sum fun r _ => by rw [Finset.sum_biUnion (hDisjE r)]; exact norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.Icc R_lo R_hi,
          ∑ e ∈ P_r r, ((n : ℝ) / (r : ℝ)) * dirKernCap ((n : ℝ) / (r : ℝ)) (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) := by
        refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun e he => ?_
        have hr1 : 1 ≤ r := le_trans (le_max_left _ _) (Finset.mem_Icc.mp hr).1
        have heF := Finset.mem_filter.mp he
        have hrE : rInfVec e = r := heF.2.1
        have hPrimE : IsPrimitiveVec e := heF.2.2
        by_cases hEmp : ray e = ∅
        · rw [hEmp, Finset.sum_empty, norm_zero]; exact mul_nonneg (by positivity) (dirKernCap_nonneg (by positivity) _)
        · have hNE : (ray e).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmp
          rcases hNE with ⟨w₀, hw₀⟩
          have hw₀U := Finset.mem_filter.mp (Finset.mem_filter.mp hw₀).1
          have hw₀E : primVec w₀ = e := (Finset.mem_filter.mp hw₀).2
          have hEloLt : E_lo < (r : ℝ) := by rw [← hrE, ← hw₀E]; exact hw₀U.2.2.1
          have hEmaxGe : (r : ℝ) ≤ E_max := by rw [← hrE, ← hw₀E]; exact hw₀U.2.2.2
          -- Exact bijection `g ∈ Icc 1 ((n - 1) / r) ↦ ((g : ℤ) * e.1, (g : ℤ) * e.2) ∈ ray e`:
          set G : ℕ := (n - 1) / r
          have hRayEq : ray e = (Finset.Icc 1 G).image (fun g : ℕ => ((g : ℤ) * e.1, (g : ℤ) * e.2)) := by
            ext w; simp only [ray, U, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hwB, hwNe, _, _⟩, hpe⟩
              refine ⟨gcdVec w, ⟨gcdVec_pos_of_ne_zero hwNe, ?_⟩, ?_⟩
              · have hEq := mul_primVec_eq w; rw [hpe] at hEq
                have hx : w.1.natAbs = gcdVec w * e.1.natAbs := by
                  have := congrArg (fun p : ℤ × ℤ => p.1.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
                have hy : w.2.natAbs = gcdVec w * e.2.natAbs := by
                  have := congrArg (fun p : ℤ × ℤ => p.2.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
                have hInf : gcdVec w * r = rInfVec w := by rw [← hrE]; unfold rInfVec; rw [hx, hy, Nat.mul_max_mul_left]
                have hLt : gcdVec w * r ≤ n - 1 := by
                  have := mem_openBox_iff.mp hwB; rw [hInf]; unfold rInfVec; omega
                exact (Nat.le_div_iff_mul_le hr1).mpr hLt
              · have := mul_primVec_eq w; rwa [hpe] at this
            · rintro ⟨g, ⟨hg1, hgG⟩, rfl⟩
              have hgr : g * r ≤ n - 1 := (Nat.le_div_iff_mul_le hr1).mp hgG
              have hPr : primVec ((g : ℤ) * e.1, (g : ℤ) * e.2) = e := primVec_mul_nat_eq hPrimE hg1
              have hxLt : ((g : ℤ) * e.1).natAbs < n := by
                rw [Int.natAbs_mul, Int.natAbs_natCast]
                have : e.1.natAbs ≤ r := by rw [← hrE]; exact le_max_left _ _
                have := Nat.mul_le_mul_left g this; omega
              have hyLt : ((g : ℤ) * e.2).natAbs < n := by
                rw [Int.natAbs_mul, Int.natAbs_natCast]
                have : e.2.natAbs ≤ r := by rw [← hrE]; exact le_max_right _ _
                have := Nat.mul_le_mul_left g this; omega
              have hNe0 : ((g : ℤ) * e.1, (g : ℤ) * e.2) ≠ (0, 0) := by
                intro h0; have := congrArg gcdVec h0
                rw [gcdVec_mul_nat_eq hPrimE g] at this
                unfold gcdVec at this; simp at this; omega
              exact ⟨⟨mem_openBox_iff.mpr ⟨hxLt, hyLt⟩, hNe0, by rwa [hPr, hrE], by rwa [hPr, hrE]⟩, hPr⟩
          have hInjG : Set.InjOn (fun g : ℕ => ((g : ℤ) * e.1, (g : ℤ) * e.2)) (Finset.Icc 1 G) := fun g₁ _ g₂ _ hEq => by
            have := congrArg gcdVec hEq; rwa [gcdVec_mul_nat_eq hPrimE g₁, gcdVec_mul_nat_eq hPrimE g₂] at this
          rw [hRayEq, Finset.sum_image (fun a ha b hb h => hInjG ha hb h)]
          have hTerm : ∀ g ∈ Finset.Icc 1 G,
              K_leMod n E_lo E_max φ ((g : ℤ) * e.1, (g : ℤ) * e.2) *
                chi2D N ξ (-(toTorus N ((g : ℤ) * e.1, (g : ℤ) * e.2))) =
              (((n : ℝ) / (r : ℝ) : ℂ) * φ e) *
                Complex.exp ((2 * Real.pi * ((g : ℝ) * (-(α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)))) : ℝ) * Complex.I) := fun g hg => by
            have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
            have hgG : g ≤ G := (Finset.mem_Icc.mp hg).2
            have hPr : primVec ((g : ℤ) * e.1, (g : ℤ) * e.2) = e := primVec_mul_nat_eq hPrimE hg1
            have hgr : g * r ≤ n - 1 := (Nat.le_div_iff_mul_le hr1).mp hgG
            have hxLt : ((g : ℤ) * e.1).natAbs < n := by
              rw [Int.natAbs_mul, Int.natAbs_natCast]
              have : e.1.natAbs ≤ r := by rw [← hrE]; exact le_max_left _ _
              have := Nat.mul_le_mul_left g this; omega
            have hyLt : ((g : ℤ) * e.2).natAbs < n := by
              rw [Int.natAbs_mul, Int.natAbs_natCast]
              have : e.2.natAbs ≤ r := by rw [← hrE]; exact le_max_right _ _
              have := Nat.mul_le_mul_left g this; omega
            have hNe0 : ((g : ℤ) * e.1, (g : ℤ) * e.2) ≠ (0, 0) := by
              intro h0; have := congrArg gcdVec h0
              rw [gcdVec_mul_nat_eq hPrimE g] at this
              unfold gcdVec at this; simp at this; omega
            have hK : K_leMod n E_lo E_max φ ((g : ℤ) * e.1, (g : ℤ) * e.2) = (((n : ℝ) / (r : ℝ) : ℂ) * φ e) := by
              unfold K_leMod K_le K0; rw [hPr, hrE]
              rw [ite_eq_left hEmaxGe, ite_eq_left ⟨hEloLt, hNe0, hxLt, hyLt⟩]
              push_cast; rfl
            rw [hK, chi2D_neg_toTorus_eq_exp]
            congr 1; congr 1; dsimp only [α₁, α₂]; push_cast; ring
          rw [Finset.sum_congr rfl hTerm, ← Finset.mul_sum, norm_mul, norm_mul,
              show ‖((n : ℝ) / (r : ℝ) : ℂ)‖ = (n : ℝ) / (r : ℝ) by
                rw [show ((n : ℝ) / (r : ℝ) : ℂ) = (((n : ℝ) / (r : ℝ) : ℝ) : ℂ) by push_cast; rfl,
                    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]]
          have hGeom := norm_geom_sum_exp_le_dirKernCap G (-(α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)))
          rw [dirKernCap_neg] at hGeom
          have hGLe : (G : ℝ) ≤ (n : ℝ) / (r : ℝ) := le_trans (Nat.cast_div_le (m := n - 1) (n := r) (α := ℝ))
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (Nat.cast_nonneg r))
          have hCap := le_trans hGeom (dirKernCap_mono_H hGLe _)
          have hPhi : (n : ℝ) / (r : ℝ) * ‖φ e‖ ≤ (n : ℝ) / (r : ℝ) := mul_le_of_le_one_right (by positivity) (hφ e)
          exact mul_le_mul hPhi hCap (norm_nonneg _) (by positivity)
    _ ≤ raySumK n R_lo R_hi α₁ α₂ := by
        unfold raySumK
        refine Finset.sum_le_sum fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by
          have := Finset.mem_filter.mp he; exact Finset.mem_filter.mpr ⟨this.1, this.2.1⟩)
          fun _ _ _ => mul_nonneg (by positivity) (dirKernCap_nonneg (by positivity) _)

/-- **Dyadic Shell Reduction for `raySumK`**: collapses shell-by-shell rays into dyadic full boxes `intBox (2 * 2^j)`! -/
theorem raySumK_le_dyadic_shells (n : ℕ) {R_lo R_hi : ℕ} (hLo : 1 ≤ R_lo) (_hLe : R_lo ≤ R_hi)
    (α₁ α₂ : ℝ) :
    raySumK n R_lo R_hi α₁ α₂ ≤
      ∑ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi),
        ((n : ℝ) / ((2 : ℝ) ^ j)) *
          ∑ e ∈ intBox (2 * 2 ^ j),
            dirKernCap ((n : ℝ) / ((2 : ℝ) ^ j)) (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) := by
  set J_lo := Nat.log 2 R_lo
  set J_hi := Nat.log 2 R_hi
  have hSubR : Finset.Icc R_lo R_hi ⊆ (Finset.Icc J_lo J_hi).biUnion fun j => Finset.Icc (2 ^ j) (2 * 2 ^ j - 1) := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 r, Finset.mem_Icc.mpr ⟨Nat.log_mono_right hr1, Nat.log_mono_right hr2⟩,
      Finset.mem_Icc.mpr ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩⟩
    have hLt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r
    rw [pow_succ'] at hLt; omega
  unfold raySumK
  calc _ ≤ ∑ j ∈ Finset.Icc J_lo J_hi,
            ∑ r ∈ Finset.Icc (2 ^ j : ℕ) (2 * 2 ^ j - 1),
              ((n : ℝ) / (r : ℝ)) *
                ∑ e ∈ (intBox r).filter (fun e => rInfVec e = r),
                  dirKernCap ((n : ℝ) / (r : ℝ)) (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSubR fun _ _ _ =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dirKernCap_nonneg (by positivity) _))
          (Geometry.sum_biUnion_le_sum _ _ _ fun _ =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dirKernCap_nonneg (by positivity) _))
    _ ≤ ∑ j ∈ Finset.Icc J_lo J_hi,
          ((n : ℝ) / ((2 : ℝ) ^ j)) *
            ∑ e ∈ intBox (2 * 2 ^ j),
              dirKernCap ((n : ℝ) / ((2 : ℝ) ^ j)) (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hPowPos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        have hEachR : ∀ r ∈ Finset.Icc (2 ^ j : ℕ) (2 * 2 ^ j - 1),
            ((n : ℝ) / (r : ℝ)) *
              ∑ e ∈ (intBox r).filter (fun e => rInfVec e = r),
                dirKernCap ((n : ℝ) / (r : ℝ)) (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) ≤
            ((n : ℝ) / ((2 : ℝ) ^ j)) *
              ∑ e ∈ (intBox r).filter (fun e => rInfVec e = r),
                dirKernCap ((n : ℝ) / ((2 : ℝ) ^ j)) (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) := fun r hr => by
          have hGe : (2 : ℝ) ^ j ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
          have hDivLe : (n : ℝ) / (r : ℝ) ≤ (n : ℝ) / ((2 : ℝ) ^ j) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg n) hPowPos hGe
          exact mul_le_mul hDivLe (Finset.sum_le_sum fun _ _ => dirKernCap_mono_H hDivLe _)
            (Finset.sum_nonneg fun _ _ => dirKernCap_nonneg (by positivity) _) (by positivity)
        have hDisj : (Finset.Icc (2 ^ j : ℕ) (2 * 2 ^ j - 1) : Set ℕ).PairwiseDisjoint
            (fun r => (intBox r).filter fun e => rInfVec e = r) := fun r₁ _ r₂ _ hne => by
          show Disjoint _ _; rw [Finset.disjoint_left]
          intro e h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hSubBox : (Finset.Icc (2 ^ j : ℕ) (2 * 2 ^ j - 1)).biUnion (fun r => (intBox r).filter fun e => rInfVec e = r) ⊆
            intBox (2 * 2 ^ j) := fun e he => by
          rcases Finset.mem_biUnion.mp he with ⟨r, hr, heF⟩
          have hrLe : r ≤ 2 * 2 ^ j := le_trans (Finset.mem_Icc.mp hr).2 (Nat.sub_le _ _)
          have hInf := (Finset.mem_filter.mp heF).2
          simp only [intBox, Finset.mem_product, Finset.mem_Icc]; unfold rInfVec at hInf; omega
        calc _ ≤ ∑ r ∈ Finset.Icc (2 ^ j : ℕ) (2 * 2 ^ j - 1),
                  ((n : ℝ) / ((2 : ℝ) ^ j)) *
                    ∑ e ∈ (intBox r).filter (fun e => rInfVec e = r),
                      dirKernCap ((n : ℝ) / ((2 : ℝ) ^ j)) (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) :=
              Finset.sum_le_sum hEachR
          _ = ((n : ℝ) / ((2 : ℝ) ^ j)) *
                ∑ e ∈ (Finset.Icc (2 ^ j : ℕ) (2 * 2 ^ j - 1)).biUnion (fun r => (intBox r).filter fun e => rInfVec e = r),
                  dirKernCap ((n : ℝ) / ((2 : ℝ) ^ j)) (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) := by
              rw [← Finset.mul_sum, Finset.sum_biUnion hDisj]
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hSubBox fun _ _ _ => dirKernCap_nonneg (by positivity) _)
              (by positivity)

lemma sum_inv_pow_two_Icc_le (a b : ℕ) :
    ∑ j ∈ Finset.Icc a b, (1 : ℝ) / ((2 : ℝ) ^ j) ≤ 2 / ((2 : ℝ) ^ a) := by
  induction b with
  | zero =>
    by_cases ha : a = 0
    · subst ha; norm_num
    · have hE : Finset.Icc a 0 = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hE, Finset.sum_empty]; positivity
  | succ m ih =>
    by_cases hLt : m + 1 < a
    · have hE : Finset.Icc a (m + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hE, Finset.sum_empty]; positivity
    · -- Stronger inductive invariant: `∑ j ∈ Icc a b, 1 / 2^j ≤ 2 / 2^a - 1 / 2^b` for `a ≤ b`!
      have hStrong : ∀ k : ℕ, ∑ j ∈ Finset.Icc a (a + k), (1 : ℝ) / ((2 : ℝ) ^ j) ≤
          2 / ((2 : ℝ) ^ a) - 1 / ((2 : ℝ) ^ (a + k)) := by
        intro k; induction k with
        | zero => simp; ring_nf; linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ a by positivity]
        | succ d ihd =>
          have hIns : Finset.Icc a (a + (d + 1)) = insert (a + (d + 1)) (Finset.Icc a (a + d)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIns, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          have hHalf : (1 : ℝ) / ((2 : ℝ) ^ (a + d)) = 2 * (1 / ((2 : ℝ) ^ (a + (d + 1)))) := by
            rw [show a + (d + 1) = (a + d) + 1 by omega, pow_succ]; ring
          linarith
      have hEq : a + (m + 1 - a) = m + 1 := by omega
      have h1 := hStrong (m + 1 - a); rw [hEq] at h1
      linarith [show (0 : ℝ) ≤ 1 / ((2 : ℝ) ^ (m + 1)) by positivity]

lemma dyadic_shell_helpers {R_lo R_hi : ℕ} (hLo : 1 ≤ R_lo) (hLe : R_lo ≤ R_hi) :
    ((Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi)).card : ℝ) ≤ 1 + 2 * Real.log (2 * (R_hi : ℝ)) ∧
    (∑ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi), (2 : ℝ) ^ j) ≤ 2 * (R_hi : ℝ) ∧
    (∑ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi), (1 : ℝ) / ((2 : ℝ) ^ j)) ≤ 4 / (R_lo : ℝ) := by
  have h1 : ((Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi)).card : ℝ) ≤ 1 + 2 * Real.log (2 * (R_hi : ℝ)) := by
    have hRhi1 : (1 : ℝ) ≤ (R_hi : ℝ) := Nat.one_le_cast.mpr (le_trans hLo hLe)
    have hD := card_dyadic_interval_le (L := (1 : ℝ)) (U := 2 * (R_hi : ℝ)) zero_lt_one (by linarith)
      (Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi)) (fun j hj => by
        rcases Finset.mem_Icc.mp hj with ⟨_, hjHi⟩
        refine ⟨one_le_pow₀ (by norm_num), ?_⟩
        have hPow : 2 ^ j ≤ R_hi := le_trans (Nat.pow_le_pow_right (by norm_num) hjHi) (Nat.pow_log_le_self 2 (by omega))
        have hPowR : (2 : ℝ) ^ j ≤ (R_hi : ℝ) := by exact_mod_cast hPow
        have hHiPos : (0 : ℝ) < (R_hi : ℝ) := Nat.cast_pos.mpr (by omega)
        linarith)
    simpa [div_one] using hD
  have h2 : (∑ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi), (2 : ℝ) ^ j) ≤ 2 * (R_hi : ℝ) := by
    have hSub : Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi) ⊆ Finset.range (Nat.log 2 R_hi + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
    calc _ ≤ ∑ j ∈ Finset.range (Nat.log 2 R_hi + 1), (2 : ℝ) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity
      _ ≤ 2 * (2 : ℝ) ^ (Nat.log 2 R_hi) := sum_pow_two_Iic_le _
      _ ≤ 2 * (R_hi : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 2 (by omega)) zero_le_two
  have h3 : (∑ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi), (1 : ℝ) / ((2 : ℝ) ^ j)) ≤ 4 / (R_lo : ℝ) := by
    have hLt : (R_lo : ℝ) < 2 * (2 : ℝ) ^ (Nat.log 2 R_lo) := by
      have hN := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) R_lo
      rw [pow_succ'] at hN; exact_mod_cast hN
    calc _ ≤ 2 / ((2 : ℝ) ^ (Nat.log 2 R_lo)) := sum_inv_pow_two_Icc_le _ _
      _ = 4 / (2 * (2 : ℝ) ^ (Nat.log 2 R_lo)) := by ring
      _ ≤ 4 / (R_lo : ℝ) := div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hLo) hLt.le
  exact ⟨h1, h2, h3⟩

/-! #### 2D Major Arcs (`IsMajorArc2D`, `majorArcs2D`) & Shift Stability -/

/-- Jointly reduced 2D major arc predicate on `𝕋_N²` at scale `Q`:
    `ξ_i / N ≡ a_i / q + β_i / N (mod ℤ)` with `1 ≤ q ≤ Q`, `gcd(gcd(|a₁|, |a₂|), q) = 1`, `|β_i| ≤ Q`. -/
def IsMajorArc2D (N : ℕ) (Q : ℝ) (ξ : ZMod N × ZMod N) : Prop :=
  ∃ (a₁ a₂ : ℤ) (q : ℕ) (β₁ β₂ : ℝ),
    1 ≤ q ∧ (q : ℝ) ≤ Q ∧
    Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) q = 1 ∧
    |β₁| ≤ Q ∧ |β₂| ≤ Q ∧
    distToInt ((ξ.1.val : ℝ) / (N : ℝ) - ((a₁ : ℝ) / (q : ℝ) + β₁ / (N : ℝ))) = 0 ∧
    distToInt ((ξ.2.val : ℝ) / (N : ℝ) - ((a₂ : ℝ) / (q : ℝ) + β₂ / (N : ℝ))) = 0

/-- Major-arc subset `M(Q) ⊆ 𝕋_N²`. -/
noncomputable def majorArcs2D (N : ℕ) [NeZero N] (Q : ℝ) : Finset (ZMod N × ZMod N) :=
  Finset.univ.filter (IsMajorArc2D N Q)

/-- Unreduced major-arc witness automatically reduces to `IsMajorArc2D N Q ξ`! -/
lemma isMajorArc2D_of_unreduced {N : ℕ} {Q : ℝ} {ξ : ZMod N × ZMod N}
    {a₁ a₂ : ℤ} {q : ℕ} {β₁ β₂ : ℝ}
    (hq1 : 1 ≤ q) (hqQ : (q : ℝ) ≤ Q) (hβ₁ : |β₁| ≤ Q) (hβ₂ : |β₂| ≤ Q)
    (h1 : distToInt ((ξ.1.val : ℝ) / (N : ℝ) - ((a₁ : ℝ) / (q : ℝ) + β₁ / (N : ℝ))) = 0)
    (h2 : distToInt ((ξ.2.val : ℝ) / (N : ℝ) - ((a₂ : ℝ) / (q : ℝ) + β₂ / (N : ℝ))) = 0) :
    IsMajorArc2D N Q ξ := by
  set d : ℕ := Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) q
  have hdPos : 0 < d := Nat.gcd_pos_of_pos_right _ hq1
  have hdQ : d ∣ q := Nat.gcd_dvd_right _ _
  have hd1 : d ∣ a₁.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hd2 : d ∣ a₂.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  set q' : ℕ := q / d
  set a₁' : ℤ := a₁ / (d : ℤ)
  set a₂' : ℤ := a₂ / (d : ℤ)
  have hq'1 : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd hq1 hdQ) hdPos
  have hq'Le : (q' : ℝ) ≤ Q := le_trans (by exact_mod_cast Nat.div_le_self q d) hqQ
  have hqMul : d * q' = q := Nat.mul_div_cancel' hdQ
  have ha1Mul : (d : ℤ) * a₁' = a₁ := Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hd1)
  have ha2Mul : (d : ℤ) * a₂' = a₂ := Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hd2)
  have hCop : Nat.gcd (Nat.gcd a₁'.natAbs a₂'.natAbs) q' = 1 := by
    have hAbs1 : d * a₁'.natAbs = a₁.natAbs := by
      have := congrArg Int.natAbs ha1Mul; simpa [Int.natAbs_mul] using this
    have hAbs2 : d * a₂'.natAbs = a₂.natAbs := by
      have := congrArg Int.natAbs ha2Mul; simpa [Int.natAbs_mul] using this
    have hG : d * Nat.gcd (Nat.gcd a₁'.natAbs a₂'.natAbs) q' = d := by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, hAbs1, hAbs2, hqMul]
    exact Nat.eq_of_mul_eq_mul_left hdPos (by linarith)
  have hdR : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hdPos).ne'
  have hq'R : (q' : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq'1).ne'
  have hRat1 : (a₁' : ℝ) / (q' : ℝ) = (a₁ : ℝ) / (q : ℝ) := by
    have h1' : (a₁ : ℝ) = (d : ℝ) * (a₁' : ℝ) := by exact_mod_cast ha1Mul.symm
    have h2' : (q : ℝ) = (d : ℝ) * (q' : ℝ) := by exact_mod_cast hqMul.symm
    rw [h1', h2']; field_simp [hdR, hq'R]
  have hRat2 : (a₂' : ℝ) / (q' : ℝ) = (a₂ : ℝ) / (q : ℝ) := by
    have h1' : (a₂ : ℝ) = (d : ℝ) * (a₂' : ℝ) := by exact_mod_cast ha2Mul.symm
    have h2' : (q : ℝ) = (d : ℝ) * (q' : ℝ) := by exact_mod_cast hqMul.symm
    rw [h1', h2']; field_simp [hdR, hq'R]
  exact ⟨a₁', a₂', q', β₁, β₂, hq'1, hq'Le, hCop, hβ₁, hβ₂, by rwa [hRat1], by rwa [hRat2]⟩

/-- Shift stability of minor arcs: if `ξ ∉ M(2 Q)` and `R = toTorus N r` with `|r.1|, |r.2| ≤ Q`,
    then `ξ - R ∉ M(Q)`! -/
lemma not_mem_majorArcs2D_sub_shift {N : ℕ} [NeZero N] {Q : ℝ}
    {ξ : ZMod N × ZMod N} (hMin : ξ ∉ majorArcs2D N (2 * Q))
    {r : ℤ × ℤ} (hr1 : |(r.1 : ℝ)| ≤ Q) (hr2 : |(r.2 : ℝ)| ≤ Q) :
    ξ - toTorus N r ∉ majorArcs2D N Q := by
  intro hMem
  have hArc := (Finset.mem_filter.mp hMem).2
  rcases hArc with ⟨a₁, a₂, q, β₁, β₂, hq1, hqQ, hCop, hβ₁, hβ₂, hd1, hd2⟩
  apply hMin
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hQ0 : 0 ≤ Q := le_trans (abs_nonneg _) hβ₁
  -- Relate `(ξ - toTorus N r).i.val / N` to `ξ.i.val / N - r.i / N` mod `ℤ`:
  have hModShift : ∀ (x : ZMod N) (m : ℤ),
      distToInt (((x - (m : ZMod N)).val : ℝ) / (N : ℝ) - ((x.val : ℝ) / (N : ℝ) - (m : ℝ) / (N : ℝ))) = 0 := fun x m => by
    have hZ : (((((x - (m : ZMod N)).val : ℤ) - ((x.val : ℤ) - m) : ℤ)) : ZMod N) = 0 := by
      push_cast; simp
    have hDvd : (N : ℤ) ∣ ((x - (m : ZMod N)).val : ℤ) - ((x.val : ℤ) - m) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hZ
    rcases hDvd with ⟨k, hk⟩
    rw [distToInt_eq_zero_iff]; refine ⟨k, ?_⟩
    have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos N)).ne'
    have hCast : ((x - (m : ZMod N)).val : ℝ) - ((x.val : ℝ) - (m : ℝ)) = (N : ℝ) * (k : ℝ) := by exact_mod_cast hk
    field_simp [hNne]; linarith
  have hAdd0 : ∀ {u v : ℝ}, distToInt u = 0 → distToInt v = 0 → distToInt (u + v) = 0 := fun {u v} hu hv =>
    le_antisymm (le_trans (distToInt_add_le u v) (by rw [hu, hv, add_zero])) (distToInt_nonneg _)
  have hSub0 : ∀ {u v : ℝ}, distToInt u = 0 → distToInt v = 0 → distToInt (u - v) = 0 := fun {u v} hu hv => by
    rw [sub_eq_add_neg]; exact hAdd0 hu (by rw [distToInt_neg]; exact hv)
  have hNew1 : distToInt ((ξ.1.val : ℝ) / (N : ℝ) - ((a₁ : ℝ) / (q : ℝ) + (β₁ + (r.1 : ℝ)) / (N : ℝ))) = 0 := by
    have h := hSub0 hd1 (hModShift ξ.1 r.1)
    have hEq : ((ξ - toTorus N r).1.val : ℝ) / (N : ℝ) - ((a₁ : ℝ) / (q : ℝ) + β₁ / (N : ℝ)) -
        (((ξ.1 - (r.1 : ZMod N)).val : ℝ) / (N : ℝ) - ((ξ.1.val : ℝ) / (N : ℝ) - (r.1 : ℝ) / (N : ℝ))) =
        (ξ.1.val : ℝ) / (N : ℝ) - ((a₁ : ℝ) / (q : ℝ) + (β₁ + (r.1 : ℝ)) / (N : ℝ)) := by
      dsimp only [toTorus, Prod.fst_sub]; ring
    rwa [hEq] at h
  have hNew2 : distToInt ((ξ.2.val : ℝ) / (N : ℝ) - ((a₂ : ℝ) / (q : ℝ) + (β₂ + (r.2 : ℝ)) / (N : ℝ))) = 0 := by
    have h := hSub0 hd2 (hModShift ξ.2 r.2)
    have hEq : ((ξ - toTorus N r).2.val : ℝ) / (N : ℝ) - ((a₂ : ℝ) / (q : ℝ) + β₂ / (N : ℝ)) -
        (((ξ.2 - (r.2 : ZMod N)).val : ℝ) / (N : ℝ) - ((ξ.2.val : ℝ) / (N : ℝ) - (r.2 : ℝ) / (N : ℝ))) =
        (ξ.2.val : ℝ) / (N : ℝ) - ((a₂ : ℝ) / (q : ℝ) + (β₂ + (r.2 : ℝ)) / (N : ℝ)) := by
      dsimp only [toTorus, Prod.snd_sub]; ring
    rwa [hEq] at h
  exact ⟨a₁, a₂, q, β₁ + (r.1 : ℝ), β₂ + (r.2 : ℝ), hq1, by linarith, hCop,
    le_trans (abs_add_le _ _) (by linarith), le_trans (abs_add_le _ _) (by linarith), hNew1, hNew2⟩

/-! #### Estimate (e): Minor-Arc Power-Saving Bounds (`raySumK_minorArc_le`) -/

lemma sum_intBox_dirKernCap_swap (M : ℕ) (H α₁ α₂ : ℝ) :
    ∑ e ∈ intBox M, dirKernCap H (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) =
      ∑ e ∈ intBox M, dirKernCap H (α₂ * (e.1 : ℝ) + α₁ * (e.2 : ℝ)) := by
  unfold intBox
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [add_comm]

lemma card_Icc_two_R_le {R : ℕ} (hR : 1 ≤ R) :
    ((Finset.Icc (-(2 * (R : ℤ))) (2 * (R : ℤ))).card : ℝ) ≤ 5 * (R : ℝ) := by
  have hCard : (Finset.Icc (-(2 * (R : ℤ))) (2 * (R : ℤ))).card = 4 * R + 1 := by
    rw [Int.card_Icc]; omega
  rw [hCard]; push_cast
  have h1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR
  linarith

lemma sum_intBox_dirKernCap_vaughan {R : ℕ} (hR : 1 ≤ R) {H α₁ α₂ : ℝ} (hH : 0 ≤ H)
    {a : ℤ} {q : ℕ} (hq : 1 ≤ q) (hCop : Nat.Coprime a.natAbs q)
    (hApprox : |α₁ - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) :
    ∑ e ∈ intBox (2 * R), dirKernCap H (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) ≤
      (5 * (R : ℝ)) * ((5 * (R : ℝ) / (q : ℝ) + 1) * (5 * H + (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
  unfold intBox
  rw [Finset.sum_product, Finset.sum_comm]
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hLog0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hq)
  have hC : ((Finset.Icc (-((2 * R : ℕ) : ℤ)) ((2 * R : ℕ) : ℤ)).card : ℝ) ≤ 5 * (R : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using card_Icc_two_R_le hR
  have hEach : ∀ y ∈ Finset.Icc (-((2 * R : ℕ) : ℤ)) ((2 * R : ℕ) : ℤ),
      ∑ x ∈ Finset.Icc (-((2 * R : ℕ) : ℤ)) ((2 * R : ℕ) : ℤ),
        dirKernCap H (α₁ * (x : ℝ) + α₂ * (y : ℝ)) ≤
      (5 * (R : ℝ) / (q : ℝ) + 1) * (5 * H + (q : ℝ) * (1 + Real.log (q : ℝ))) := fun y _ => by
    have hV := vaughan_spacing_sum_le hq hCop hH hApprox (θ := α₂ * (y : ℝ)) (-((2 * R : ℕ) : ℤ)) ((2 * R : ℕ) : ℤ)
    refine le_trans hV (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [div_le_div_of_nonneg_right hC hqPos.le]
  calc _ ≤ ∑ _y ∈ Finset.Icc (-((2 * R : ℕ) : ℤ)) ((2 * R : ℕ) : ℤ),
            (5 * (R : ℝ) / (q : ℝ) + 1) * (5 * H + (q : ℝ) * (1 + Real.log (q : ℝ))) :=
          Finset.sum_le_sum hEach
    _ = ((Finset.Icc (-((2 * R : ℕ) : ℤ)) ((2 * R : ℕ) : ℤ)).card : ℝ) *
          ((5 * (R : ℝ) / (q : ℝ) + 1) * (5 * H + (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)

lemma sum_intBox_dirKernCap_linear {R : ℕ} (hR : 1 ≤ R) {H α₁ α₂ γ₁ : ℝ} (hH : 0 ≤ H)
    {a₁ : ℤ} {q₁ q : ℕ} (hq₁ : 1 ≤ q₁) (hq : 1 ≤ q) (hdvd : q₁ ∣ q)
    (hAlpha : α₁ = (a₁ : ℝ) / (q₁ : ℝ) + γ₁)
    (hγPos : 0 < |γ₁|) (hsLe : (q : ℝ) * |γ₁| ≤ 1 / 4) :
    ∑ e ∈ intBox (2 * R), dirKernCap H (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) ≤
      (5 * (R : ℝ)) * (2 * (5 * (R : ℝ) + (q : ℝ)) * ((q : ℝ) * |γ₁|) + (q : ℝ)) *
        (4 * H + (2 / ((q : ℝ) * |γ₁|)) * (1 + Real.log (2 / ((q : ℝ) * |γ₁|)))) := by
  set s : ℝ := (q : ℝ) * γ₁
  have hsAbs : |s| = (q : ℝ) * |γ₁| := by rw [abs_mul, Nat.abs_cast]
  have hsPos : 0 < |s| := by rw [hsAbs]; positivity
  have hsLe4 : |s| ≤ 1 / 4 := by rwa [hsAbs]
  have hLogPos : 0 ≤ Real.log (2 / |s|) := Real.log_nonneg ((one_le_div hsPos).mpr (by linarith))
  set M_prog : ℕ := (4 * R + 1) / q + 1
  set A0 : ℤ := -((2 * R : ℕ) : ℤ)
  set B0 : ℤ := ((2 * R : ℕ) : ℤ)
  have hSubX : Finset.Icc A0 B0 ⊆ (Finset.range q).biUnion fun r_mod =>
      (Finset.range M_prog).image fun m : ℕ => A0 + (r_mod : ℤ) + (q : ℤ) * (m : ℤ) := by
    intro x hx
    rcases Finset.mem_Icc.mp hx with ⟨hAx, hxB⟩
    set d : ℕ := (x - A0).toNat
    have hdLt : d < 4 * R + 1 := by dsimp only [d, A0, B0]; omega
    refine Finset.mem_biUnion.mpr ⟨d % q, Finset.mem_range.mpr (Nat.mod_lt d hq),
      Finset.mem_image.mpr ⟨d / q, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hdLt.le)), ?_⟩⟩
    have hDivMod : d % q + q * (d / q) = d := Nat.mod_add_div d q
    have hCast : ((d % q : ℕ) : ℤ) + (q : ℤ) * ((d / q : ℕ) : ℤ) = (d : ℤ) := by exact_mod_cast hDivMod
    have hdZ : (d : ℤ) = x - A0 := Int.toNat_of_nonneg (by omega)
    linarith
  have hEachY : ∀ y : ℤ,
      ∑ x ∈ Finset.Icc A0 B0, dirKernCap H (α₁ * (x : ℝ) + α₂ * (y : ℝ)) ≤
        (q : ℝ) * ((2 * (M_prog : ℝ) * |s| + 1) * (4 * H + (2 / |s|) * (1 + Real.log (2 / |s|)))) := fun y => by
    calc _ ≤ ∑ r_mod ∈ Finset.range q,
              ∑ x ∈ (Finset.range M_prog).image (fun m : ℕ => A0 + (r_mod : ℤ) + (q : ℤ) * (m : ℤ)),
                dirKernCap H (α₁ * (x : ℝ) + α₂ * (y : ℝ)) :=
            le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSubX fun _ _ _ => dirKernCap_nonneg hH _)
              (Geometry.sum_biUnion_le_sum _ _ _ fun _ => dirKernCap_nonneg hH _)
      _ ≤ ∑ r_mod ∈ Finset.range q,
            ∑ m ∈ Finset.range M_prog,
              dirKernCap H (α₁ * ((A0 + (r_mod : ℤ) + (q : ℤ) * (m : ℤ) : ℤ) : ℝ) + α₂ * (y : ℝ)) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_image_le_of_nonneg fun _ _ => dirKernCap_nonneg hH _
      _ ≤ ∑ _r_mod ∈ Finset.range q,
            (2 * (M_prog : ℝ) * |s| + 1) * (4 * H + (2 / |s|) * (1 + Real.log (2 / |s|))) := by
            refine Finset.sum_le_sum fun r_mod _ => ?_
            have hEqM : ∀ m : ℕ,
                dirKernCap H (α₁ * ((A0 + (r_mod : ℤ) + (q : ℤ) * (m : ℤ) : ℤ) : ℝ) + α₂ * (y : ℝ)) =
                dirKernCap H ((α₁ * ((A0 + (r_mod : ℤ) : ℤ) : ℝ) + α₂ * (y : ℝ)) + s * (m : ℝ)) := fun m => by
              have hq1Ne : (q₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq₁).ne'
              set d := q / q₁
              have hqMul : (q : ℝ) = (q₁ : ℝ) * (d : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
              have hArg : α₁ * ((A0 + (r_mod : ℤ) + (q : ℤ) * (m : ℤ) : ℤ) : ℝ) + α₂ * (y : ℝ) =
                  ((α₁ * ((A0 + (r_mod : ℤ) : ℤ) : ℝ) + α₂ * (y : ℝ)) + s * (m : ℝ)) +
                  ((a₁ * (d : ℤ) * (m : ℤ) : ℤ) : ℝ) := by
                dsimp only [s]; rw [hAlpha]; push_cast; rw [hqMul]; field_simp [hq1Ne]; ring
              rw [hArg, dirKernCap_add_int]
            simp_rw [hEqM]
            exact linear_step_sum_le hsPos hsLe4 hH M_prog
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hC : ((Finset.Icc A0 B0).card : ℝ) ≤ 5 * (R : ℝ) := by
    dsimp only [A0, B0]; simpa [Nat.cast_mul, Nat.cast_ofNat] using card_Icc_two_R_le hR
  have hQM : (q : ℝ) * (M_prog : ℝ) ≤ 5 * (R : ℝ) + (q : ℝ) := by
    dsimp only [M_prog]; push_cast
    have h1 : (q : ℝ) * (((4 * R + 1) / q : ℕ) : ℝ) ≤ ((4 * R + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_div_le (4 * R + 1) q
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR
    push_cast at h1; linarith
  have hFactor : (q : ℝ) * (2 * (M_prog : ℝ) * |s| + 1) ≤ 2 * (5 * (R : ℝ) + (q : ℝ)) * ((q : ℝ) * |γ₁|) + (q : ℝ) := by
    rw [← hsAbs]
    calc (q : ℝ) * (2 * (M_prog : ℝ) * |s| + 1) = 2 * ((q : ℝ) * (M_prog : ℝ)) * |s| + (q : ℝ) := by ring
      _ ≤ 2 * (5 * (R : ℝ) + (q : ℝ)) * |s| + (q : ℝ) := by
          linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQM zero_le_two) (abs_nonneg s)]
  unfold intBox; rw [Finset.sum_product, Finset.sum_comm]
  calc _ ≤ ∑ _y ∈ Finset.Icc A0 B0,
            (q : ℝ) * ((2 * (M_prog : ℝ) * |s| + 1) * (4 * H + (2 / |s|) * (1 + Real.log (2 / |s|)))) :=
          Finset.sum_le_sum fun y _ => hEachY y
    _ = ((Finset.Icc A0 B0).card : ℝ) *
          ((q : ℝ) * (2 * (M_prog : ℝ) * |s| + 1) * (4 * H + (2 / |s|) * (1 + Real.log (2 / |s|)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (5 * (R : ℝ)) * ((2 * (5 * (R : ℝ) + (q : ℝ)) * ((q : ℝ) * |γ₁|) + (q : ℝ)) *
          (4 * H + (2 / ((q : ℝ) * |γ₁|)) * (1 + Real.log (2 / ((q : ℝ) * |γ₁|))))) := by
          rw [← hsAbs] at hFactor ⊢
          exact mul_le_mul hC (mul_le_mul_of_nonneg_right hFactor (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

/-- **Estimate (e) Master Minor-Arc Bound (`raySumK_minorArc_le`)**:
    For ANY `ξ ∉ majorArcs2D N Q_arc` (`1 ≤ Q_arc`, `4 * √Q_arc ≤ L₁`), bounds `raySumK` explicitly! -/
theorem raySumK_minorArc_le {N n R_lo R_hi L₁ : ℕ} [NeZero N]
    (hn : 1 ≤ n) (hLo : 1 ≤ R_lo) (hLe : R_lo ≤ R_hi) (hL1 : 1 ≤ L₁)
    {Q_arc : ℝ} (hQ1 : 1 ≤ Q_arc) (hQN : Q_arc ≤ (N : ℝ)) (h4Q : 4 * Real.sqrt Q_arc ≤ (L₁ : ℝ))
    {ξ : ZMod N × ZMod N} (hMin : ξ ∉ majorArcs2D N Q_arc) :
    let L_log := 1 + 2 * Real.log (2 * (R_hi : ℝ))
    let L_N := 1 + Real.log (2 * (N : ℝ) / Q_arc)
    raySumK n R_lo R_hi ((ξ.1.val : ℝ) / (N : ℝ)) ((ξ.2.val : ℝ) / (N : ℝ)) ≤
      (125 * (n : ℝ) ^ 2 * L_log / Real.sqrt Q_arc +
       100 * (n : ℝ) ^ 2 / (R_lo : ℝ) +
       50 * (n : ℝ) * (R_hi : ℝ) * (1 + Real.log (L₁ : ℝ)) +
       5 * (n : ℝ) * (L₁ : ℝ) * (1 + Real.log (L₁ : ℝ)) * L_log) +
      (200 * (n : ℝ) ^ 2 * L_log * (Real.sqrt Q_arc / (L₁ : ℝ)) +
       160 * (n : ℝ) ^ 2 * Q_arc * (Real.sqrt Q_arc / (L₁ : ℝ)) / (R_lo : ℝ) +
       200 * (n : ℝ) * (R_hi : ℝ) * L_N +
       20 * (n : ℝ) * Q_arc * L_log * L_N +
       80 * (n : ℝ) ^ 2 * Q_arc / (R_lo : ℝ) +
       10 * (n : ℝ) * (N : ℝ) * L_log * L_N / Q_arc) := by
  intro L_log L_N
  set α₁ : ℝ := (ξ.1.val : ℝ) / (N : ℝ)
  set α₂ : ℝ := (ξ.2.val : ℝ) / (N : ℝ)
  have hDyad := dyadic_shell_helpers hLo hLe
  have hLogR0 : 0 ≤ Real.log (2 * (R_hi : ℝ)) :=
    Real.log_nonneg (by have : (1 : ℝ) ≤ (R_hi : ℝ) := Nat.one_le_cast.mpr (le_trans hLo hLe); linarith)
  have hLogL0 : 0 ≤ Real.log (L₁ : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hL1)
  have hLogN0 : 0 ≤ Real.log (2 * (N : ℝ) / Q_arc) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
  have hLlogNN : 0 ≤ L_log := by dsimp [L_log]; linarith
  have hLNNN : 0 ≤ L_N := by dsimp [L_N]; linarith
  have hTerm1NN : 0 ≤ 125 * (n : ℝ) ^ 2 * L_log / Real.sqrt Q_arc +
      100 * (n : ℝ) ^ 2 / (R_lo : ℝ) +
      50 * (n : ℝ) * (R_hi : ℝ) * (1 + Real.log (L₁ : ℝ)) +
      5 * (n : ℝ) * (L₁ : ℝ) * (1 + Real.log (L₁ : ℝ)) * L_log := by positivity
  have hTerm2NN : 0 ≤ 200 * (n : ℝ) ^ 2 * L_log * (Real.sqrt Q_arc / (L₁ : ℝ)) +
      160 * (n : ℝ) ^ 2 * Q_arc * (Real.sqrt Q_arc / (L₁ : ℝ)) / (R_lo : ℝ) +
      200 * (n : ℝ) * (R_hi : ℝ) * L_N +
      20 * (n : ℝ) * Q_arc * L_log * L_N +
      80 * (n : ℝ) ^ 2 * Q_arc / (R_lo : ℝ) +
      10 * (n : ℝ) * (N : ℝ) * L_log * L_N / Q_arc := by positivity
  -- Helper for Case 1 (Vaughan on a single coordinate `(β₁, β₂)`):
  have hCase1 : ∀ (β₁ β₂ : ℝ) (a : ℤ) (q : ℕ), 1 ≤ q → q ≤ L₁ → Nat.Coprime a.natAbs q →
      Real.sqrt Q_arc < (q : ℝ) → |β₁ - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (L₁ : ℝ)) →
      raySumK n R_lo R_hi β₁ β₂ ≤
        125 * (n : ℝ) ^ 2 * L_log / Real.sqrt Q_arc +
        100 * (n : ℝ) ^ 2 / (R_lo : ℝ) +
        50 * (n : ℝ) * (R_hi : ℝ) * (1 + Real.log (L₁ : ℝ)) +
        5 * (n : ℝ) * (L₁ : ℝ) * (1 + Real.log (L₁ : ℝ)) * L_log := by
    intro β₁ β₂ a q hq1 hqL hCop hqBig hApp
    have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hqLeL : (q : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hqL
    have hAppSq : |β₁ - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) :=
      le_trans hApp (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hqPos) (by nlinarith))
    have hLogQ : Real.log (q : ℝ) ≤ Real.log (L₁ : ℝ) := Real.log_le_log hqPos hqLeL
    have hSqrtPos : 0 < Real.sqrt Q_arc := Real.sqrt_pos.mpr (by linarith)
    refine le_trans (raySumK_le_dyadic_shells n hLo hLe β₁ β₂) ?_
    have hPerJ : ∀ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi),
        ((n : ℝ) / ((2 : ℝ) ^ j)) *
          ∑ e ∈ intBox (2 * 2 ^ j), dirKernCap ((n : ℝ) / ((2 : ℝ) ^ j)) (β₁ * (e.1 : ℝ) + β₂ * (e.2 : ℝ)) ≤
        125 * (n : ℝ) ^ 2 / Real.sqrt Q_arc +
        (25 * (n : ℝ) ^ 2) * ((1 : ℝ) / ((2 : ℝ) ^ j)) +
        (25 * (n : ℝ) * (1 + Real.log (L₁ : ℝ))) * ((2 : ℝ) ^ j) +
        5 * (n : ℝ) * (L₁ : ℝ) * (1 + Real.log (L₁ : ℝ)) := fun j _ => by
      have hR1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have hV := sum_intBox_dirKernCap_vaughan hR1 (H := (n : ℝ) / ((2 : ℝ) ^ j)) (α₂ := β₂) (by positivity) hq1 hCop hAppSq
      have hCast2 : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
      rw [hCast2] at hV
      have hPowNe : ((2 : ℝ) ^ j) ≠ 0 := by positivity
      have hMul := mul_le_mul_of_nonneg_left hV (show 0 ≤ (n : ℝ) / ((2 : ℝ) ^ j) by positivity)
      have hExp : ((n : ℝ) / ((2 : ℝ) ^ j)) *
          ((5 * ((2 : ℝ) ^ j)) * ((5 * ((2 : ℝ) ^ j) / (q : ℝ) + 1) * (5 * ((n : ℝ) / ((2 : ℝ) ^ j)) + (q : ℝ) * (1 + Real.log (q : ℝ))))) =
          125 * (n : ℝ) ^ 2 / (q : ℝ) + (25 * (n : ℝ) ^ 2) * ((1 : ℝ) / ((2 : ℝ) ^ j)) +
          (25 * (n : ℝ) * (1 + Real.log (q : ℝ))) * ((2 : ℝ) ^ j) + 5 * (n : ℝ) * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
        field_simp [hPowNe, hqPos.ne']; ring
      rw [hExp] at hMul
      have h1 : 125 * (n : ℝ) ^ 2 / (q : ℝ) ≤ 125 * (n : ℝ) ^ 2 / Real.sqrt Q_arc :=
        div_le_div_of_nonneg_left (by positivity) hSqrtPos hqBig.le
      have h3 : (25 * (n : ℝ) * (1 + Real.log (q : ℝ))) * ((2 : ℝ) ^ j) ≤
          (25 * (n : ℝ) * (1 + Real.log (L₁ : ℝ))) * ((2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
      have h4 : 5 * (n : ℝ) * (q : ℝ) * (1 + Real.log (q : ℝ)) ≤ 5 * (n : ℝ) * (L₁ : ℝ) * (1 + Real.log (L₁ : ℝ)) := by
        have hqLog0 : 0 ≤ 1 + Real.log (q : ℝ) := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hq1)]
        calc 5 * (n : ℝ) * (q : ℝ) * (1 + Real.log (q : ℝ))
            = (5 * (n : ℝ)) * ((q : ℝ) * (1 + Real.log (q : ℝ))) := by ring
          _ ≤ (5 * (n : ℝ)) * ((L₁ : ℝ) * (1 + Real.log (L₁ : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hqLeL (by linarith) hqLog0 (by positivity)) (by positivity)
          _ = _ := by ring
      linarith
    calc _ ≤ ∑ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi),
              (125 * (n : ℝ) ^ 2 / Real.sqrt Q_arc +
               (25 * (n : ℝ) ^ 2) * ((1 : ℝ) / ((2 : ℝ) ^ j)) +
               (25 * (n : ℝ) * (1 + Real.log (L₁ : ℝ))) * ((2 : ℝ) ^ j) +
               5 * (n : ℝ) * (L₁ : ℝ) * (1 + Real.log (L₁ : ℝ))) := Finset.sum_le_sum hPerJ
      _ = ((Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi)).card : ℝ) * (125 * (n : ℝ) ^ 2 / Real.sqrt Q_arc) +
          (25 * (n : ℝ) ^ 2) * (∑ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi), (1 : ℝ) / ((2 : ℝ) ^ j)) +
          (25 * (n : ℝ) * (1 + Real.log (L₁ : ℝ))) * (∑ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi), (2 : ℝ) ^ j) +
          ((Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi)).card : ℝ) * (5 * (n : ℝ) * (L₁ : ℝ) * (1 + Real.log (L₁ : ℝ))) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ L_log * (125 * (n : ℝ) ^ 2 / Real.sqrt Q_arc) +
          (25 * (n : ℝ) ^ 2) * (4 / (R_lo : ℝ)) +
          (25 * (n : ℝ) * (1 + Real.log (L₁ : ℝ))) * (2 * (R_hi : ℝ)) +
          L_log * (5 * (n : ℝ) * (L₁ : ℝ) * (1 + Real.log (L₁ : ℝ))) := by
          refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
          · exact mul_le_mul_of_nonneg_right hDyad.1 (by positivity)
          · exact mul_le_mul_of_nonneg_left hDyad.2.2 (by positivity)
          · exact mul_le_mul_of_nonneg_left hDyad.2.1 (by positivity)
          · exact mul_le_mul_of_nonneg_right hDyad.1 (by positivity)
      _ = _ := by ring
  -- Helper for Case 2 (linear spacing on a single coordinate `(β₁, β₂)`):
  have hCase2 : ∀ (β₁ β₂ γ : ℝ) (a : ℤ) (q₁ q : ℕ), 1 ≤ q₁ → 1 ≤ q → q₁ ∣ q →
      (q : ℝ) ≤ Q_arc → β₁ = (a : ℝ) / (q₁ : ℝ) + γ →
      Q_arc / (N : ℝ) < |γ| → (q : ℝ) * |γ| ≤ Real.sqrt Q_arc / (L₁ : ℝ) →
      raySumK n R_lo R_hi β₁ β₂ ≤
        200 * (n : ℝ) ^ 2 * L_log * (Real.sqrt Q_arc / (L₁ : ℝ)) +
        160 * (n : ℝ) ^ 2 * Q_arc * (Real.sqrt Q_arc / (L₁ : ℝ)) / (R_lo : ℝ) +
        200 * (n : ℝ) * (R_hi : ℝ) * L_N +
        20 * (n : ℝ) * Q_arc * L_log * L_N +
        80 * (n : ℝ) ^ 2 * Q_arc / (R_lo : ℝ) +
        10 * (n : ℝ) * (N : ℝ) * L_log * L_N / Q_arc := by
    intro β₁ β₂ γ a q₁ q hq1 hq hdvd hqQ hBeta hγBig hqγLe
    have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hQPos : 0 < Q_arc := by linarith
    have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hγPos : 0 < |γ| := lt_trans (div_pos hQPos hNPos) hγBig
    have hsLe4 : (q : ℝ) * |γ| ≤ 1 / 4 := le_trans hqγLe ((div_le_iff₀ (Nat.cast_pos.mpr hL1)).mpr (by linarith))
    have hInvS : 2 / ((q : ℝ) * |γ|) ≤ 2 * (N : ℝ) / Q_arc := by
      have hGe : Q_arc / (N : ℝ) ≤ (q : ℝ) * |γ| := by
        have h1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
        calc Q_arc / (N : ℝ) ≤ |γ| := hγBig.le
          _ = 1 * |γ| := (one_mul _).symm
          _ ≤ (q : ℝ) * |γ| := mul_le_mul_of_nonneg_right h1 hγPos.le
      calc 2 / ((q : ℝ) * |γ|) ≤ 2 / (Q_arc / (N : ℝ)) :=
            div_le_div_of_nonneg_left zero_le_two (div_pos hQPos hNPos) hGe
        _ = 2 * (N : ℝ) / Q_arc := by field_simp [hQPos.ne', hNPos.ne']
    have hLogS : 1 + Real.log (2 / ((q : ℝ) * |γ|)) ≤ L_N := by
      dsimp only [L_N]
      linarith [Real.log_le_log (by positivity) hInvS]
    have hLogS0 : 0 ≤ 1 + Real.log (2 / ((q : ℝ) * |γ|)) := by
      have : (1 : ℝ) ≤ 2 / ((q : ℝ) * |γ|) := (one_le_div (by positivity)).mpr (by linarith)
      linarith [Real.log_nonneg this]
    have hInvγ : 1 / |γ| ≤ (N : ℝ) / Q_arc := by
      calc 1 / |γ| ≤ 1 / (Q_arc / (N : ℝ)) := div_le_div_of_nonneg_left zero_le_one (div_pos hQPos hNPos) hγBig.le
        _ = (N : ℝ) / Q_arc := by field_simp [hQPos.ne', hNPos.ne']
    refine le_trans (raySumK_le_dyadic_shells n hLo hLe β₁ β₂) ?_
    have hPerJ : ∀ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi),
        ((n : ℝ) / ((2 : ℝ) ^ j)) *
          ∑ e ∈ intBox (2 * 2 ^ j), dirKernCap ((n : ℝ) / ((2 : ℝ) ^ j)) (β₁ * (e.1 : ℝ) + β₂ * (e.2 : ℝ)) ≤
        200 * (n : ℝ) ^ 2 * (Real.sqrt Q_arc / (L₁ : ℝ)) +
        (40 * (n : ℝ) ^ 2 * Q_arc * (Real.sqrt Q_arc / (L₁ : ℝ))) * ((1 : ℝ) / ((2 : ℝ) ^ j)) +
        (100 * (n : ℝ) * L_N) * ((2 : ℝ) ^ j) +
        20 * (n : ℝ) * Q_arc * L_N +
        (20 * (n : ℝ) ^ 2 * Q_arc) * ((1 : ℝ) / ((2 : ℝ) ^ j)) +
        10 * (n : ℝ) * (N : ℝ) * L_N / Q_arc := fun j _ => by
      have hR1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have hLin := sum_intBox_dirKernCap_linear hR1 (H := (n : ℝ) / ((2 : ℝ) ^ j)) (α₂ := β₂) (by positivity) hq1 hq hdvd hBeta hγPos hsLe4
      have hCast2 : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
      rw [hCast2] at hLin
      have hPowNe : ((2 : ℝ) ^ j) ≠ 0 := by positivity
      have hMul := mul_le_mul_of_nonneg_left hLin (show 0 ≤ (n : ℝ) / ((2 : ℝ) ^ j) by positivity)
      set sA : ℝ := (q : ℝ) * |γ|
      set LG : ℝ := 1 + Real.log (2 / sA)
      have hsANe : sA ≠ 0 := (by dsimp [sA]; positivity)
      have hExp : ((n : ℝ) / ((2 : ℝ) ^ j)) *
          ((5 * ((2 : ℝ) ^ j)) * (2 * (5 * ((2 : ℝ) ^ j) + (q : ℝ)) * sA + (q : ℝ)) *
            (4 * ((n : ℝ) / ((2 : ℝ) ^ j)) + (2 / sA) * LG)) =
          200 * (n : ℝ) ^ 2 * sA +
          (40 * (n : ℝ) ^ 2 * (q : ℝ) * sA) * ((1 : ℝ) / ((2 : ℝ) ^ j)) +
          (100 * (n : ℝ) * LG) * ((2 : ℝ) ^ j) +
          20 * (n : ℝ) * (q : ℝ) * LG +
          (20 * (n : ℝ) ^ 2 * (q : ℝ)) * ((1 : ℝ) / ((2 : ℝ) ^ j)) +
          10 * (n : ℝ) * (1 / |γ|) * LG := by
        dsimp only [sA] at hsANe ⊢
        field_simp [hPowNe, hqPos.ne', hγPos.ne']; ring
      rw [hExp] at hMul
      have h1 : 200 * (n : ℝ) ^ 2 * sA ≤ 200 * (n : ℝ) ^ 2 * (Real.sqrt Q_arc / (L₁ : ℝ)) :=
        mul_le_mul_of_nonneg_left hqγLe (by positivity)
      have h2 : (40 * (n : ℝ) ^ 2 * (q : ℝ) * sA) * ((1 : ℝ) / ((2 : ℝ) ^ j)) ≤
          (40 * (n : ℝ) ^ 2 * Q_arc * (Real.sqrt Q_arc / (L₁ : ℝ))) * ((1 : ℝ) / ((2 : ℝ) ^ j)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc 40 * (n : ℝ) ^ 2 * (q : ℝ) * sA = (40 * (n : ℝ) ^ 2) * ((q : ℝ) * sA) := by ring
          _ ≤ (40 * (n : ℝ) ^ 2) * (Q_arc * (Real.sqrt Q_arc / (L₁ : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hqQ hqγLe (by dsimp [sA]; positivity) hQPos.le) (by positivity)
          _ = _ := by ring
      have h3 : (100 * (n : ℝ) * LG) * ((2 : ℝ) ^ j) ≤ (100 * (n : ℝ) * L_N) * ((2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogS (by positivity)) (by positivity)
      have h4 : 20 * (n : ℝ) * (q : ℝ) * LG ≤ 20 * (n : ℝ) * Q_arc * L_N := by
        calc 20 * (n : ℝ) * (q : ℝ) * LG = (20 * (n : ℝ)) * ((q : ℝ) * LG) := by ring
          _ ≤ (20 * (n : ℝ)) * (Q_arc * L_N) := mul_le_mul_of_nonneg_left (mul_le_mul hqQ hLogS hLogS0 hQPos.le) (by positivity)
          _ = _ := by ring
      have h5 : (20 * (n : ℝ) ^ 2 * (q : ℝ)) * ((1 : ℝ) / ((2 : ℝ) ^ j)) ≤
          (20 * (n : ℝ) ^ 2 * Q_arc) * ((1 : ℝ) / ((2 : ℝ) ^ j)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqQ (by positivity)) (by positivity)
      have h6 : 10 * (n : ℝ) * (1 / |γ|) * LG ≤ 10 * (n : ℝ) * (N : ℝ) * L_N / Q_arc := by
        calc 10 * (n : ℝ) * (1 / |γ|) * LG = (10 * (n : ℝ)) * ((1 / |γ|) * LG) := by ring
          _ ≤ (10 * (n : ℝ)) * (((N : ℝ) / Q_arc) * L_N) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hInvγ hLogS hLogS0 (by positivity)) (by positivity)
          _ = 10 * (n : ℝ) * (N : ℝ) * L_N / Q_arc := by ring
      linarith
    calc _ ≤ ∑ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi),
              (200 * (n : ℝ) ^ 2 * (Real.sqrt Q_arc / (L₁ : ℝ)) +
               (40 * (n : ℝ) ^ 2 * Q_arc * (Real.sqrt Q_arc / (L₁ : ℝ))) * ((1 : ℝ) / ((2 : ℝ) ^ j)) +
               (100 * (n : ℝ) * L_N) * ((2 : ℝ) ^ j) +
               20 * (n : ℝ) * Q_arc * L_N +
               (20 * (n : ℝ) ^ 2 * Q_arc) * ((1 : ℝ) / ((2 : ℝ) ^ j)) +
               10 * (n : ℝ) * (N : ℝ) * L_N / Q_arc) := Finset.sum_le_sum hPerJ
      _ = ((Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi)).card : ℝ) * (200 * (n : ℝ) ^ 2 * (Real.sqrt Q_arc / (L₁ : ℝ))) +
          (40 * (n : ℝ) ^ 2 * Q_arc * (Real.sqrt Q_arc / (L₁ : ℝ))) * (∑ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi), (1 : ℝ) / ((2 : ℝ) ^ j)) +
          (100 * (n : ℝ) * L_N) * (∑ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi), (2 : ℝ) ^ j) +
          ((Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi)).card : ℝ) * (20 * (n : ℝ) * Q_arc * L_N) +
          (20 * (n : ℝ) ^ 2 * Q_arc) * (∑ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi), (1 : ℝ) / ((2 : ℝ) ^ j)) +
          ((Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi)).card : ℝ) * (10 * (n : ℝ) * (N : ℝ) * L_N / Q_arc) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ L_log * (200 * (n : ℝ) ^ 2 * (Real.sqrt Q_arc / (L₁ : ℝ))) +
          (40 * (n : ℝ) ^ 2 * Q_arc * (Real.sqrt Q_arc / (L₁ : ℝ))) * (4 / (R_lo : ℝ)) +
          (100 * (n : ℝ) * L_N) * (2 * (R_hi : ℝ)) +
          L_log * (20 * (n : ℝ) * Q_arc * L_N) +
          (20 * (n : ℝ) ^ 2 * Q_arc) * (4 / (R_lo : ℝ)) +
          L_log * (10 * (n : ℝ) * (N : ℝ) * L_N / Q_arc) := by
          refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_
          · exact mul_le_mul_of_nonneg_right hDyad.1 (by positivity)
          · exact mul_le_mul_of_nonneg_left hDyad.2.2 (by positivity)
          · exact mul_le_mul_of_nonneg_left hDyad.2.1 (by positivity)
          · exact mul_le_mul_of_nonneg_right hDyad.1 (by positivity)
          · exact mul_le_mul_of_nonneg_left hDyad.2.2 (by positivity)
          · exact mul_le_mul_of_nonneg_right hDyad.1 (by positivity)
      _ = _ := by ring
  -- Symmetry of `raySumK` under swapping `(α₁, α₂)`:
  have hSwapRay : raySumK n R_lo R_hi α₁ α₂ = raySumK n R_lo R_hi α₂ α₁ := by
    unfold raySumK
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    let sw : ℤ × ℤ → ℤ × ℤ := fun e => (e.2, e.1)
    have hInv : ∀ e, sw (sw e) = e := fun e => by dsimp [sw]
    have hImg : ((intBox r).filter fun e => rInfVec e = r).image sw = (intBox r).filter fun e => rInfVec e = r := by
      ext e; simp only [Finset.mem_image, Finset.mem_filter, intBox, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨u, ⟨⟨h1, h2⟩, hr⟩, rfl⟩
        exact ⟨⟨h2, h1⟩, by dsimp [sw]; unfold rInfVec at hr ⊢; rw [max_comm]; exact hr⟩
      · rintro ⟨⟨h1, h2⟩, hr⟩
        exact ⟨sw e, ⟨⟨h2, h1⟩, by dsimp [sw]; unfold rInfVec at hr ⊢; rw [max_comm]; exact hr⟩, hInv e⟩
    conv_rhs => rw [← hImg]
    rw [Finset.sum_image (fun a _ b _ h => by have := congrArg sw h; rwa [hInv, hInv] at this)]
    exact Finset.sum_congr rfl fun e _ => by dsimp [sw]; rw [add_comm]
  -- Apply 1D Dirichlet approximation to `α₁` and `α₂` at cutoff `L₁`:
  obtain ⟨a₁, q₁, hq1_1, hq1_L, hCop1, hApp1⟩ := dirichlet_approx_1d α₁ L₁ hL1
  obtain ⟨a₂, q₂, hq2_1, hq2_L, hCop2, hApp2⟩ := dirichlet_approx_1d α₂ L₁ hL1
  by_cases hBig1 : Real.sqrt Q_arc < (q₁ : ℝ)
  · linarith [hCase1 α₁ α₂ a₁ q₁ hq1_1 hq1_L hCop1 hBig1 hApp1]
  · by_cases hBig2 : Real.sqrt Q_arc < (q₂ : ℝ)
    · rw [hSwapRay]; linarith [hCase1 α₂ α₁ a₂ q₂ hq2_1 hq2_L hCop2 hBig2 hApp2]
    · push Not at hBig1 hBig2
      set q : ℕ := Nat.lcm q₁ q₂
      have hq1_pos : 0 < q₁ := hq1_1
      have hq2_pos : 0 < q₂ := hq2_1
      have hq_1 : 1 ≤ q := Nat.lcm_pos hq1_pos hq2_pos
      have hqLeMul : (q : ℝ) ≤ (q₁ : ℝ) * (q₂ : ℝ) := by
        have hNat : q ≤ q₁ * q₂ := Nat.le_of_dvd (Nat.mul_pos hq1_pos hq2_pos) (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        exact_mod_cast hNat
      have hqQ : (q : ℝ) ≤ Q_arc := by
        calc (q : ℝ) ≤ (q₁ : ℝ) * (q₂ : ℝ) := hqLeMul
          _ ≤ Real.sqrt Q_arc * Real.sqrt Q_arc := mul_le_mul hBig1 hBig2 (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
          _ = Q_arc := Real.mul_self_sqrt (by linarith)
      set γ₁ : ℝ := α₁ - (a₁ : ℝ) / (q₁ : ℝ)
      set γ₂ : ℝ := α₂ - (a₂ : ℝ) / (q₂ : ℝ)
      have hNotBoth : ¬ ((N : ℝ) * |γ₁| ≤ Q_arc ∧ (N : ℝ) * |γ₂| ≤ Q_arc) := by
        rintro ⟨hb1, hb2⟩
        apply hMin; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        set d₁ : ℕ := q / q₁
        set d₂ : ℕ := q / q₂
        set a₁' : ℤ := a₁ * (d₁ : ℤ)
        set a₂' : ℤ := a₂ * (d₂ : ℤ)
        have hRat1 : (a₁' : ℝ) / (q : ℝ) = (a₁ : ℝ) / (q₁ : ℝ) := by
          have h1 : (q : ℝ) = (q₁ : ℝ) * (d₁ : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left q₁ q₂)).symm
          have hq1Ne : (q₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq1_pos).ne'
          have hDivNe : (d₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd hq_1 (Nat.dvd_lcm_left q₁ q₂)) hq1_pos)).ne'
          dsimp only [a₁']; push_cast; rw [h1]; field_simp [hq1Ne, hDivNe]
        have hRat2 : (a₂' : ℝ) / (q : ℝ) = (a₂ : ℝ) / (q₂ : ℝ) := by
          have h2 : (q : ℝ) = (q₂ : ℝ) * (d₂ : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right q₁ q₂)).symm
          have hq2Ne : (q₂ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq2_pos).ne'
          have hDivNe : (d₂ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd hq_1 (Nat.dvd_lcm_right q₁ q₂)) hq2_pos)).ne'
          dsimp only [a₂']; push_cast; rw [h2]; field_simp [hq2Ne, hDivNe]
        have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos N)).ne'
        refine isMajorArc2D_of_unreduced (a₁ := a₁') (a₂ := a₂') (q := q) (β₁ := (N : ℝ) * γ₁) (β₂ := (N : ℝ) * γ₂)
          hq_1 hqQ (by rw [abs_mul, Nat.abs_cast]; exact hb1) (by rw [abs_mul, Nat.abs_cast]; exact hb2) ?_ ?_
        · have hZero : (ξ.1.val : ℝ) / (N : ℝ) - ((a₁' : ℝ) / (q : ℝ) + (N : ℝ) * γ₁ / (N : ℝ)) = 0 := by
            rw [hRat1]; dsimp only [γ₁, α₁]; field_simp [hNne]; ring
          rw [hZero]; exact (distToInt_eq_zero_iff 0).mpr ⟨0, by simp⟩
        · have hZero : (ξ.2.val : ℝ) / (N : ℝ) - ((a₂' : ℝ) / (q : ℝ) + (N : ℝ) * γ₂ / (N : ℝ)) = 0 := by
            rw [hRat2]; dsimp only [γ₂, α₂]; field_simp [hNne]; ring
          rw [hZero]; exact (distToInt_eq_zero_iff 0).mpr ⟨0, by simp⟩
      have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
      by_cases hG1 : Q_arc / (N : ℝ) < |γ₁|
      · have hqγLe : (q : ℝ) * |γ₁| ≤ Real.sqrt Q_arc / (L₁ : ℝ) := by
          have hq1Pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq1_pos
          calc (q : ℝ) * |γ₁| ≤ ((q₁ : ℝ) * (q₂ : ℝ)) * (1 / ((q₁ : ℝ) * (L₁ : ℝ))) :=
                mul_le_mul hqLeMul hApp1 (abs_nonneg _) (by positivity)
            _ = (q₂ : ℝ) / (L₁ : ℝ) := by field_simp [hq1Pos.ne']
            _ ≤ Real.sqrt Q_arc / (L₁ : ℝ) := div_le_div_of_nonneg_right hBig2 (Nat.cast_nonneg _)
        have hB := hCase2 α₁ α₂ γ₁ a₁ q₁ q hq1_1 hq_1 (Nat.dvd_lcm_left q₁ q₂) hqQ (by dsimp [γ₁]; ring) hG1 hqγLe
        linarith
      · have hG2 : Q_arc / (N : ℝ) < |γ₂| := by
          have h1 : (N : ℝ) * |γ₁| ≤ Q_arc := by
            have := le_of_not_gt hG1; rwa [le_div_iff₀ hNPos, mul_comm] at this
          have h2 : Q_arc < (N : ℝ) * |γ₂| := lt_of_not_ge (fun hb2 => hNotBoth ⟨h1, hb2⟩)
          rwa [div_lt_iff₀ hNPos, mul_comm]
        have hqγLe : (q : ℝ) * |γ₂| ≤ Real.sqrt Q_arc / (L₁ : ℝ) := by
          have hq2Pos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq2_pos
          calc (q : ℝ) * |γ₂| ≤ ((q₁ : ℝ) * (q₂ : ℝ)) * (1 / ((q₂ : ℝ) * (L₁ : ℝ))) :=
                mul_le_mul hqLeMul hApp2 (abs_nonneg _) (by positivity)
            _ = (q₁ : ℝ) / (L₁ : ℝ) := by field_simp [hq2Pos.ne']
            _ ≤ Real.sqrt Q_arc / (L₁ : ℝ) := div_le_div_of_nonneg_right hBig1 (Nat.cast_nonneg _)
        rw [hSwapRay]
        have hB := hCase2 α₂ α₁ γ₂ a₂ q₂ q hq2_1 hq_1 (Nat.dvd_lcm_right q₁ q₂) hqQ (by dsimp [γ₂]; ring) hG2 hqγLe
        linarith

/-! #### Estimate (d): Major-Arc Decay Bound (`raySumK_majorArc_le`, `dft2D_K_leMod_majorArc_le`) -/

lemma card_congr_Icc_two_R_le {R d : ℕ} (_hR : 1 ≤ R) (hd : 1 ≤ d)
    (S : Finset ℤ) (hSub : S ⊆ Finset.Icc (-((2 * R : ℕ) : ℤ)) ((2 * R : ℕ) : ℤ))
    (hCong : ∀ x ∈ S, ∀ y ∈ S, (d : ℤ) ∣ y - x) :
    (S.card : ℝ) ≤ 4 * (R : ℝ) / (d : ℝ) + 1 := by
  by_cases hNE : S.Nonempty
  · have hSp := card_sub_one_mul_le_span_of_congr hNE d hCong
    have hMx := Finset.mem_Icc.mp (hSub (Finset.max'_mem S hNE))
    have hMn := Finset.mem_Icc.mp (hSub (Finset.min'_mem S hNE))
    have hNat : (S.card - 1) * d ≤ 4 * R := by omega
    have hdPos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hCard1 : 1 ≤ S.card := Finset.card_pos.mpr hNE
    have hMulR : ((S.card : ℝ) - 1) * (d : ℝ) ≤ 4 * (R : ℝ) := by
      have hC : ((S.card - 1 : ℕ) : ℝ) * (d : ℝ) ≤ 4 * (R : ℝ) := by exact_mod_cast hNat
      rwa [Nat.cast_sub hCard1, Nat.cast_one] at hC
    have hDiv := (le_div_iff₀ hdPos).mpr hMulR
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hNE, Finset.card_empty, Nat.cast_zero]; positivity

lemma card_congr_mod_intBox_le {R q : ℕ} (hR : 1 ≤ R) (hq : 1 ≤ q)
    {a₁ a₂ : ℤ} (hCop : Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) q = 1) (m : ℤ) :
    (((intBox (2 * R)).filter (fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2 - m)).card : ℝ) ≤
      16 * (R : ℝ) ^ 2 / (q : ℝ) + 9 * (R : ℝ) := by
  set g₁ : ℕ := Nat.gcd a₁.natAbs q
  set q₁ : ℕ := q / g₁
  have hg1Pos : 1 ≤ g₁ := Nat.gcd_pos_of_pos_right _ hq
  have hq1Pos : 1 ≤ q₁ := Nat.div_pos (Nat.gcd_le_right _ hq) hg1Pos
  have hMulQ : g₁ * q₁ = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hCopG1A2 : IsCoprime (g₁ : ℤ) a₂ := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hNat : Nat.gcd g₁ a₂.natAbs = 1 := by
      dsimp only [g₁]
      rw [Nat.gcd_assoc, Nat.gcd_comm q a₂.natAbs, ← Nat.gcd_assoc]; exact hCop
    simpa [Int.gcd] using hNat
  have hCopQ1A1 : IsCoprime (q₁ : ℤ) (a₁ / (g₁ : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have ha1Mul : (g₁ : ℤ) * (a₁ / (g₁ : ℤ)) = a₁ :=
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left a₁.natAbs q))
    have hAbs : (a₁ / (g₁ : ℤ)).natAbs = a₁.natAbs / g₁ := by
      have h1 : g₁ * (a₁ / (g₁ : ℤ)).natAbs = a₁.natAbs := by
        have := congrArg Int.natAbs ha1Mul; simpa [Int.natAbs_mul] using this
      have h2 : g₁ * (a₁.natAbs / g₁) = a₁.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      exact Nat.eq_of_mul_eq_mul_left hg1Pos (h1.trans h2.symm)
    have hNat : Nat.Coprime q₁ (a₁.natAbs / g₁) := (Nat.coprime_div_gcd_div_gcd hg1Pos).symm
    simpa [Int.gcd, hAbs] using hNat
  set I2R := Finset.Icc (-((2 * R : ℕ) : ℤ)) ((2 * R : ℕ) : ℤ)
  set S₂ := I2R.filter fun y => (g₁ : ℤ) ∣ a₂ * y - m
  have hCardS2 : (S₂.card : ℝ) ≤ 4 * (R : ℝ) / (g₁ : ℝ) + 1 := by
    refine card_congr_Icc_two_R_le hR hg1Pos S₂ (Finset.filter_subset _ _) fun y₁ hy₁ y₂ hy₂ => ?_
    have h1 := (Finset.mem_filter.mp hy₁).2; have h2 := (Finset.mem_filter.mp hy₂).2
    have hDiff : (g₁ : ℤ) ∣ a₂ * (y₂ - y₁) := by
      have : a₂ * (y₂ - y₁) = (a₂ * y₂ - m) - (a₂ * y₁ - m) := by ring
      rw [this]; exact dvd_sub h2 h1
    exact hCopG1A2.dvd_of_dvd_mul_left hDiff
  have hCardFiber : ∀ y ∈ S₂,
      ((I2R.filter fun x => (q : ℤ) ∣ a₁ * x + a₂ * y - m).card : ℝ) ≤ 4 * (R : ℝ) / (q₁ : ℝ) + 1 := fun y _ => by
    refine card_congr_Icc_two_R_le hR hq1Pos _ (Finset.filter_subset _ _) fun x₁ hx₁ x₂ hx₂ => ?_
    have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
    have hDiff : (q : ℤ) ∣ a₁ * (x₂ - x₁) := by
      have : a₁ * (x₂ - x₁) = (a₁ * x₂ + a₂ * y - m) - (a₁ * x₁ + a₂ * y - m) := by ring
      rw [this]; exact dvd_sub h2 h1
    have hq1Dvd : (q₁ : ℤ) ∣ (a₁ / (g₁ : ℤ)) * (x₂ - x₁) := by
      rcases hDiff with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have ha1Mul : (g₁ : ℤ) * (a₁ / (g₁ : ℤ)) = a₁ :=
        Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left a₁.natAbs q))
      have hqMulZ : (g₁ : ℤ) * (q₁ : ℤ) = (q : ℤ) := by exact_mod_cast hMulQ
      have hg1Z : (g₁ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
      apply mul_left_cancel₀ hg1Z
      calc (g₁ : ℤ) * ((a₁ / (g₁ : ℤ)) * (x₂ - x₁)) = a₁ * (x₂ - x₁) := by rw [← mul_assoc, ha1Mul]
        _ = (q : ℤ) * k := hk
        _ = (g₁ : ℤ) * ((q₁ : ℤ) * k) := by rw [← mul_assoc, hqMulZ]
    exact hCopQ1A1.dvd_of_dvd_mul_left hq1Dvd
  have hSubBi : (intBox (2 * R)).filter (fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2 - m) ⊆
      S₂.biUnion fun y => (I2R.filter fun x => (q : ℤ) ∣ a₁ * x + a₂ * y - m).image fun x => (x, y) := by
    intro e he
    have heF := Finset.mem_filter.mp he
    have heBox := Finset.mem_product.mp heF.1
    have hg1Dvd : (g₁ : ℤ) ∣ a₂ * e.2 - m := by
      have hdq : (g₁ : ℤ) ∣ a₁ * e.1 + a₂ * e.2 - m :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a₁.natAbs q)) heF.2
      have hda1 : (g₁ : ℤ) ∣ a₁ * e.1 :=
        dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_left a₁.natAbs q)) e.1
      have hEq : a₂ * e.2 - m = (a₁ * e.1 + a₂ * e.2 - m) - a₁ * e.1 := by ring
      rw [hEq]; exact dvd_sub hdq hda1
    exact Finset.mem_biUnion.mpr ⟨e.2, Finset.mem_filter.mpr ⟨heBox.2, hg1Dvd⟩,
      Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨heBox.1, heF.2⟩, rfl⟩⟩
  have hNatLe : ((intBox (2 * R)).filter (fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2 - m)).card ≤
      ∑ y ∈ S₂, (I2R.filter fun x => (q : ℤ) ∣ a₁ * x + a₂ * y - m).card := by
    calc _ ≤ (S₂.biUnion fun y => (I2R.filter fun x => (q : ℤ) ∣ a₁ * x + a₂ * y - m).image fun x => (x, y)).card :=
          Finset.card_le_card hSubBi
      _ ≤ ∑ y ∈ S₂, ((I2R.filter fun x => (q : ℤ) ∣ a₁ * x + a₂ * y - m).image fun x => (x, y)).card :=
          Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun _ _ => Finset.card_image_le
  have hCast : (((intBox (2 * R)).filter (fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2 - m)).card : ℝ) ≤
      ∑ y ∈ S₂, ((I2R.filter fun x => (q : ℤ) ∣ a₁ * x + a₂ * y - m).card : ℝ) := by exact_mod_cast hNatLe
  have hMulR : (g₁ : ℝ) * (q₁ : ℝ) = (q : ℝ) := by exact_mod_cast hMulQ
  have hg1Ge1 : (1 : ℝ) ≤ (g₁ : ℝ) := Nat.one_le_cast.mpr hg1Pos
  have hq1Ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := Nat.one_le_cast.mpr hq1Pos
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR
  calc _ ≤ ∑ _y ∈ S₂, (4 * (R : ℝ) / (q₁ : ℝ) + 1) := le_trans hCast (Finset.sum_le_sum hCardFiber)
    _ = (S₂.card : ℝ) * (4 * (R : ℝ) / (q₁ : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (R : ℝ) / (g₁ : ℝ) + 1) * (4 * (R : ℝ) / (q₁ : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hCardS2 (by positivity)
    _ = 16 * (R : ℝ) ^ 2 / ((g₁ : ℝ) * (q₁ : ℝ)) + 4 * (R : ℝ) / (g₁ : ℝ) + 4 * (R : ℝ) / (q₁ : ℝ) + 1 := by ring
    _ ≤ 16 * (R : ℝ) ^ 2 / (q : ℝ) + 4 * (R : ℝ) + 4 * (R : ℝ) + (R : ℝ) := by
        rw [hMulR]
        have h1 : 4 * (R : ℝ) / (g₁ : ℝ) ≤ 4 * (R : ℝ) := div_le_self (by positivity) hg1Ge1
        have h2 : 4 * (R : ℝ) / (q₁ : ℝ) ≤ 4 * (R : ℝ) := div_le_self (by positivity) hq1Ge1
        linarith
    _ = 16 * (R : ℝ) ^ 2 / (q : ℝ) + 9 * (R : ℝ) := by ring

/-- 1D arithmetic-progression tail sum for Estimate (d) (`|β₁| = B > 1`, `4 R B ≤ N / 2`). -/
lemma sum_dirKernCap_ap_tail_le {N n R q₁ : ℕ} (hn : 1 ≤ n) (hN : 4 * n ≤ N) (hR : 1 ≤ R) (hq1 : 1 ≤ q₁)
    {β₁ c₀ B : ℝ} (hB1 : 1 < B) (hβ1 : |β₁| = B) (hc0 : |c₀| ≤ 2 * (R : ℝ) * B)
    (hSmall : 4 * (R : ℝ) * B ≤ (N : ℝ) / 2)
    (S₁ : Finset ℤ) (hSub : S₁ ⊆ Finset.Icc (-((2 * R : ℕ) : ℤ)) ((2 * R : ℕ) : ℤ))
    (hCong : ∀ x ∈ S₁, ∀ y ∈ S₁, (q₁ : ℤ) ∣ y - x) :
    ∑ e₁ ∈ S₁, dirKernCap ((n : ℝ) / (R : ℝ)) ((β₁ * (e₁ : ℝ) + c₀) / (N : ℝ)) ≤
      2 * ((n : ℝ) / (R : ℝ)) + ((N : ℝ) / ((q₁ : ℝ) * B)) * (2 + Real.log (3 * B)) := by
  have hBPos : 0 < B := by linarith
  have hβ1Ne : β₁ ≠ 0 := by intro h0; rw [h0, abs_zero] at hβ1; linarith
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRPos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hq1Pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq1
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set x₀ : ℝ := -(c₀ / β₁)
  have hDistEq : ∀ e₁ ∈ S₁,
      distToInt ((β₁ * (e₁ : ℝ) + c₀) / (N : ℝ)) = B * |(e₁ : ℝ) - x₀| / (N : ℝ) := fun e₁ he₁ => by
    have heB := Finset.mem_Icc.mp (hSub he₁)
    have heAbs : |(e₁ : ℝ)| ≤ 2 * (R : ℝ) := abs_le.mpr ⟨by exact_mod_cast heB.1, by exact_mod_cast heB.2⟩
    have hVal : |(β₁ * (e₁ : ℝ) + c₀) / (N : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hNPos, div_le_iff₀ hNPos]
      have h1 : |β₁ * (e₁ : ℝ) + c₀| ≤ 4 * (R : ℝ) * B := by
        calc |β₁ * (e₁ : ℝ) + c₀| ≤ |β₁ * (e₁ : ℝ)| + |c₀| := abs_add_le _ _
          _ = B * |(e₁ : ℝ)| + |c₀| := by rw [abs_mul, hβ1]
          _ ≤ B * (2 * (R : ℝ)) + 2 * (R : ℝ) * B := add_le_add (mul_le_mul_of_nonneg_left heAbs hBPos.le) hc0
          _ = 4 * (R : ℝ) * B := by ring
      linarith
    have hEqAbs : |(β₁ * (e₁ : ℝ) + c₀) / (N : ℝ)| = B * |(e₁ : ℝ) - x₀| / (N : ℝ) := by
      rw [abs_div, abs_of_pos hNPos]
      congr 1
      have hFact : β₁ * (e₁ : ℝ) + c₀ = β₁ * ((e₁ : ℝ) - x₀) := by dsimp [x₀]; field_simp [hβ1Ne]; ring
      rw [hFact, abs_mul, hβ1]
    rw [← hEqAbs]
    apply le_antisymm (distToInt_le_abs _)
    obtain ⟨m, hm⟩ := distToInt_eq_abs_sub_round ((β₁ * (e₁ : ℝ) + c₀) / (N : ℝ))
    rw [hm]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        rcases lt_or_gt_of_ne hm0 with hlt | hgt
        · have hR : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
          rw [abs_of_neg (by linarith)]; linarith
        · have hR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
          rw [abs_of_pos (by linarith)]; exact hR
      have hTri : |(m : ℝ)| - |(β₁ * (e₁ : ℝ) + c₀) / (N : ℝ)| ≤ |(β₁ * (e₁ : ℝ) + c₀) / (N : ℝ) - (m : ℝ)| := by
        have := abs_sub_abs_le_abs_sub (m : ℝ) ((β₁ * (e₁ : ℝ) + c₀) / (N : ℝ))
        rwa [abs_sub_comm] at this
      linarith
  -- Common 1D tail sum bound for `∑ k ∈ Icc 1 K_max, min (n / R) (N / (2 k q₁ B))`:
  set K_max : ℕ := 4 * R / q₁
  have hTailSum : ∑ k ∈ Finset.Icc 1 K_max,
      min ((n : ℝ) / (R : ℝ)) ((N : ℝ) / (2 * (k : ℝ) * (q₁ : ℝ) * B)) ≤
      ((N : ℝ) / (2 * (q₁ : ℝ) * B)) * (2 + Real.log (3 * B)) := by
    set K₀ : ℕ := Nat.floor ((N : ℝ) * (R : ℝ) / (2 * (n : ℝ) * (q₁ : ℝ) * B))
    have hSplit : Finset.Icc 1 K_max = Finset.Icc 1 (min K₀ K_max) ∪ Finset.Icc (K₀ + 1) K_max := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hDisj : Disjoint (Finset.Icc 1 (min K₀ K_max)) (Finset.Icc (K₀ + 1) K_max) :=
      Finset.disjoint_left.mpr fun k h1 h2 => by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    rw [hSplit, Finset.sum_union hDisj]
    have hPart1 : ∑ k ∈ Finset.Icc 1 (min K₀ K_max),
        min ((n : ℝ) / (R : ℝ)) ((N : ℝ) / (2 * (k : ℝ) * (q₁ : ℝ) * B)) ≤ (N : ℝ) / (2 * (q₁ : ℝ) * B) := by
      calc _ ≤ ∑ _k ∈ Finset.Icc 1 (min K₀ K_max), ((n : ℝ) / (R : ℝ)) :=
            Finset.sum_le_sum fun _ _ => min_le_left _ _
        _ = ((min K₀ K_max : ℕ) : ℝ) * ((n : ℝ) / (R : ℝ)) := by simp
        _ ≤ (K₀ : ℝ) * ((n : ℝ) / (R : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.min_le_left K₀ K_max) (by positivity)
        _ ≤ ((N : ℝ) * (R : ℝ) / (2 * (n : ℝ) * (q₁ : ℝ) * B)) * ((n : ℝ) / (R : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
        _ = (N : ℝ) / (2 * (q₁ : ℝ) * B) := by field_simp [hnPos.ne', hRPos.ne', hq1Pos.ne', hBPos.ne']
    have hPart2 : ∑ k ∈ Finset.Icc (K₀ + 1) K_max,
        min ((n : ℝ) / (R : ℝ)) ((N : ℝ) / (2 * (k : ℝ) * (q₁ : ℝ) * B)) ≤
        ((N : ℝ) / (2 * (q₁ : ℝ) * B)) * (1 + Real.log (3 * B)) := by
      by_cases hLeK : K₀ + 1 ≤ K_max
      · have hK0Gt : 2 * (R : ℝ) / ((q₁ : ℝ) * B) < ((K₀ + 1 : ℕ) : ℝ) := by
          have h1 : (N : ℝ) * (R : ℝ) / (2 * (n : ℝ) * (q₁ : ℝ) * B) < (K₀ : ℝ) + 1 := Nat.lt_floor_add_one _
          have h4n : 4 * (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have h2 : 2 * (R : ℝ) / ((q₁ : ℝ) * B) ≤ (N : ℝ) * (R : ℝ) / (2 * (n : ℝ) * (q₁ : ℝ) * B) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_pos hRPos (mul_pos hq1Pos hBPos)]
          push_cast; linarith
        have hKmaxLe : (K_max : ℝ) ≤ 4 * (R : ℝ) / (q₁ : ℝ) := by
          simpa [Nat.cast_mul, Nat.cast_ofNat] using Nat.cast_div_le (m := 4 * R) (n := q₁) (α := ℝ)
        have hRatio : (K_max : ℝ) / ((K₀ + 1 : ℕ) : ℝ) ≤ 3 * B := by
          calc (K_max : ℝ) / ((K₀ + 1 : ℕ) : ℝ)
              ≤ (4 * (R : ℝ) / (q₁ : ℝ)) / (2 * (R : ℝ) / ((q₁ : ℝ) * B)) :=
                div_le_div₀ (by positivity) hKmaxLe (by positivity) hK0Gt.le
            _ = 2 * B := by field_simp [hRPos.ne', hq1Pos.ne', hBPos.ne']; ring
            _ ≤ 3 * B := by linarith
        have hHarm := harmonic_shell_sum_le (r_min := K₀ + 1) (r_max := K_max) (by omega) hLeK
        have h1Div : (1 : ℝ) / ((K₀ + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ K₀ + 1)) (by positivity)
        have hLogLe : Real.log ((K_max : ℝ) / ((K₀ + 1 : ℕ) : ℝ)) ≤ Real.log (3 * B) :=
          Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)) hRatio
        calc _ ≤ ∑ k ∈ Finset.Icc (K₀ + 1) K_max, (N : ℝ) / (2 * (k : ℝ) * (q₁ : ℝ) * B) :=
              Finset.sum_le_sum fun _ _ => min_le_right _ _
          _ = ((N : ℝ) / (2 * (q₁ : ℝ) * B)) * ∑ k ∈ Finset.Icc (K₀ + 1) K_max, (1 : ℝ) / (k : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ((N : ℝ) / (2 * (q₁ : ℝ) * B)) * (1 + Real.log (3 * B)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      · rw [Finset.Icc_eq_empty hLeK, Finset.sum_empty]
        have hLog3B : 0 ≤ Real.log (3 * B) := Real.log_nonneg (by linarith)
        positivity
    linarith [show (N : ℝ) / (2 * (q₁ : ℝ) * B) + ((N : ℝ) / (2 * (q₁ : ℝ) * B)) * (1 + Real.log (3 * B)) =
        ((N : ℝ) / (2 * (q₁ : ℝ) * B)) * (2 + Real.log (3 * B)) by ring]
  -- Split `S₁` into `S_L = {e₁ ≤ x₀}` and `S_R = {x₀ < e₁}`:
  set S_L : Finset ℤ := S₁.filter fun e₁ : ℤ => (e₁ : ℝ) ≤ x₀
  set S_R : Finset ℤ := S₁.filter fun e₁ : ℤ => ¬ ((e₁ : ℝ) ≤ x₀)
  have hPart : S₁ = S_L ∪ S_R := by ext x; simp only [S_L, S_R, Finset.mem_union, Finset.mem_filter]; tauto
  have hDisjLR : Disjoint S_L S_R := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hPart, Finset.sum_union hDisjLR]
  have hSideR : ∑ e₁ ∈ S_R, dirKernCap ((n : ℝ) / (R : ℝ)) ((β₁ * (e₁ : ℝ) + c₀) / (N : ℝ)) ≤
      ((n : ℝ) / (R : ℝ)) + ((N : ℝ) / (2 * (q₁ : ℝ) * B)) * (2 + Real.log (3 * B)) := by
    by_cases hNE : S_R.Nonempty
    · set a_R := S_R.min' hNE
      have haRMem : a_R ∈ S_R := Finset.min'_mem S_R hNE
      rw [← Finset.add_sum_erase _ _ haRMem]
      have hHead : dirKernCap ((n : ℝ) / (R : ℝ)) ((β₁ * (a_R : ℝ) + c₀) / (N : ℝ)) ≤ (n : ℝ) / (R : ℝ) := dirKernCap_le_H _
      let kMap : ℤ → ℕ := fun e₁ => ((e₁ - a_R) / (q₁ : ℤ)).toNat
      have hInj : Set.InjOn kMap (S_R.erase a_R) := fun x hx y hy hEq => by
        have hxR := Finset.mem_of_mem_erase hx; have hyR := Finset.mem_of_mem_erase hy
        have hxGe : a_R ≤ x := Finset.min'_le S_R x hxR; have hyGe : a_R ≤ y := Finset.min'_le S_R y hyR
        have hxD : (q₁ : ℤ) ∣ x - a_R := hCong a_R (Finset.mem_filter.mp haRMem).1 x (Finset.mem_filter.mp hxR).1
        have hyD : (q₁ : ℤ) ∣ y - a_R := hCong a_R (Finset.mem_filter.mp haRMem).1 y (Finset.mem_filter.mp hyR).1
        have hxNN : 0 ≤ (x - a_R) / (q₁ : ℤ) := Int.ediv_nonneg (by omega) (by omega)
        have hyNN : 0 ≤ (y - a_R) / (q₁ : ℤ) := Int.ediv_nonneg (by omega) (by omega)
        have hDivEq : (x - a_R) / (q₁ : ℤ) = (y - a_R) / (q₁ : ℤ) := by dsimp only [kMap] at hEq; omega
        have hMulEq : x - a_R = y - a_R := by
          rw [← Int.mul_ediv_cancel' hxD, ← Int.mul_ediv_cancel' hyD, hDivEq]
        omega
      have hSubK : (S_R.erase a_R).image kMap ⊆ Finset.Icc 1 K_max := fun k hk => by
        rcases Finset.mem_image.mp hk with ⟨e₁, he₁, rfl⟩
        have heR := Finset.mem_of_mem_erase he₁; have heNe := Finset.ne_of_mem_erase he₁
        have heGe : a_R ≤ e₁ := Finset.min'_le S_R e₁ heR
        have heGt : a_R < e₁ := lt_of_le_of_ne heGe (Ne.symm heNe)
        have hDvd : (q₁ : ℤ) ∣ e₁ - a_R := hCong a_R (Finset.mem_filter.mp haRMem).1 e₁ (Finset.mem_filter.mp heR).1
        have hMul : (q₁ : ℤ) * ((e₁ - a_R) / (q₁ : ℤ)) = e₁ - a_R := Int.mul_ediv_cancel' hDvd
        have hB1 := Finset.mem_Icc.mp (hSub (Finset.mem_filter.mp heR).1)
        have hB0 := Finset.mem_Icc.mp (hSub (Finset.mem_filter.mp haRMem).1)
        have hSpan : e₁ - a_R ≤ (4 * R : ℤ) := by omega
        have hNN : 0 ≤ (e₁ - a_R) / (q₁ : ℤ) := Int.ediv_nonneg (by omega) (by omega)
        have hkMul : kMap e₁ * q₁ ≤ 4 * R := by
          have : (kMap e₁ : ℤ) = (e₁ - a_R) / (q₁ : ℤ) := Int.toNat_of_nonneg hNN
          have hZ : (kMap e₁ : ℤ) * (q₁ : ℤ) ≤ (4 * R : ℤ) := by rw [this, mul_comm, hMul]; exact hSpan
          exact_mod_cast hZ
        refine Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hq1).mpr hkMul⟩
        by_contra h0
        have hEq0 : kMap e₁ = 0 := by omega
        have : (e₁ - a_R) / (q₁ : ℤ) = 0 := by dsimp only [kMap] at hEq0; omega
        rw [this, mul_zero] at hMul; omega
      have hTerm : ∀ e₁ ∈ S_R.erase a_R,
          dirKernCap ((n : ℝ) / (R : ℝ)) ((β₁ * (e₁ : ℝ) + c₀) / (N : ℝ)) ≤
            min ((n : ℝ) / (R : ℝ)) ((N : ℝ) / (2 * (kMap e₁ : ℝ) * (q₁ : ℝ) * B)) := fun e₁ he₁ => by
        have heR := Finset.mem_of_mem_erase he₁
        have heS1 := (Finset.mem_filter.mp heR).1
        have haS1 := (Finset.mem_filter.mp haRMem).1
        have haGt : x₀ < (a_R : ℝ) := not_le.mp (Finset.mem_filter.mp haRMem).2
        have hDvd : (q₁ : ℤ) ∣ e₁ - a_R := hCong a_R haS1 e₁ heS1
        have hGe : a_R ≤ e₁ := Finset.min'_le S_R e₁ heR
        have hkPos : 1 ≤ kMap e₁ := (Finset.mem_Icc.mp (hSubK (Finset.mem_image_of_mem kMap he₁))).1
        have hkEq : (kMap e₁ : ℝ) * (q₁ : ℝ) = (e₁ : ℝ) - (a_R : ℝ) := by
          have h1 : (kMap e₁ : ℤ) = (e₁ - a_R) / (q₁ : ℤ) := Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))
          have h2 : (kMap e₁ : ℤ) * (q₁ : ℤ) = e₁ - a_R := by rw [h1, mul_comm]; exact Int.mul_ediv_cancel' hDvd
          exact_mod_cast h2
        have hAbsGe : (kMap e₁ : ℝ) * (q₁ : ℝ) ≤ |(e₁ : ℝ) - x₀| := by
          have hGeR : (a_R : ℝ) ≤ (e₁ : ℝ) := Int.cast_le.mpr hGe
          have hPos : 0 < (e₁ : ℝ) - x₀ := by linarith
          rw [abs_of_pos hPos]; linarith
        have hDistGe : (kMap e₁ : ℝ) * (q₁ : ℝ) * B / (N : ℝ) ≤ distToInt ((β₁ * (e₁ : ℝ) + c₀) / (N : ℝ)) := by
          rw [hDistEq e₁ heS1]
          have := mul_le_mul_of_nonneg_left hAbsGe hBPos.le
          exact div_le_div_of_nonneg_right (by linarith) hNPos.le
        have hDistPos : 0 < distToInt ((β₁ * (e₁ : ℝ) + c₀) / (N : ℝ)) := lt_of_lt_of_le (by positivity) hDistGe
        unfold dirKernCap; simp only [hDistPos.ne', ↓reduceIte]
        refine min_le_min_left _ ?_
        calc 1 / (2 * distToInt ((β₁ * (e₁ : ℝ) + c₀) / (N : ℝ)))
            ≤ 1 / (2 * ((kMap e₁ : ℝ) * (q₁ : ℝ) * B / (N : ℝ))) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hDistGe zero_le_two)
          _ = (N : ℝ) / (2 * (kMap e₁ : ℝ) * (q₁ : ℝ) * B) := by field_simp [hNPos.ne', hq1Pos.ne', hBPos.ne']
      have hRest : ∑ e₁ ∈ S_R.erase a_R, dirKernCap ((n : ℝ) / (R : ℝ)) ((β₁ * (e₁ : ℝ) + c₀) / (N : ℝ)) ≤
          ((N : ℝ) / (2 * (q₁ : ℝ) * B)) * (2 + Real.log (3 * B)) := by
        calc _ ≤ ∑ e₁ ∈ S_R.erase a_R, min ((n : ℝ) / (R : ℝ)) ((N : ℝ) / (2 * (kMap e₁ : ℝ) * (q₁ : ℝ) * B)) :=
              Finset.sum_le_sum hTerm
          _ = ∑ k ∈ (S_R.erase a_R).image kMap, min ((n : ℝ) / (R : ℝ)) ((N : ℝ) / (2 * (k : ℝ) * (q₁ : ℝ) * B)) :=
              (Finset.sum_image (f := fun k : ℕ => min ((n : ℝ) / (R : ℝ)) ((N : ℝ) / (2 * (k : ℝ) * (q₁ : ℝ) * B)))
                (fun a ha b hb h => hInj ha hb h)).symm
          _ ≤ ∑ k ∈ Finset.Icc 1 K_max, min ((n : ℝ) / (R : ℝ)) ((N : ℝ) / (2 * (k : ℝ) * (q₁ : ℝ) * B)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hSubK fun _ _ _ => le_min (by positivity) (by positivity)
          _ ≤ _ := hTailSum
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hNE, Finset.sum_empty]
      have hLog3B : 0 ≤ Real.log (3 * B) := Real.log_nonneg (by linarith); positivity
  have hSideL : ∑ e₁ ∈ S_L, dirKernCap ((n : ℝ) / (R : ℝ)) ((β₁ * (e₁ : ℝ) + c₀) / (N : ℝ)) ≤
      ((n : ℝ) / (R : ℝ)) + ((N : ℝ) / (2 * (q₁ : ℝ) * B)) * (2 + Real.log (3 * B)) := by
    by_cases hNE : S_L.Nonempty
    · set a_L := S_L.max' hNE
      have haLMem : a_L ∈ S_L := Finset.max'_mem S_L hNE
      rw [← Finset.add_sum_erase _ _ haLMem]
      have hHead : dirKernCap ((n : ℝ) / (R : ℝ)) ((β₁ * (a_L : ℝ) + c₀) / (N : ℝ)) ≤ (n : ℝ) / (R : ℝ) := dirKernCap_le_H _
      let kMap : ℤ → ℕ := fun e₁ => ((a_L - e₁) / (q₁ : ℤ)).toNat
      have hInj : Set.InjOn kMap (S_L.erase a_L) := fun x hx y hy hEq => by
        have hxL := Finset.mem_of_mem_erase hx; have hyL := Finset.mem_of_mem_erase hy
        have hxLe : x ≤ a_L := Finset.le_max' S_L x hxL; have hyLe : y ≤ a_L := Finset.le_max' S_L y hyL
        have hxD : (q₁ : ℤ) ∣ a_L - x := hCong x (Finset.mem_filter.mp hxL).1 a_L (Finset.mem_filter.mp haLMem).1
        have hyD : (q₁ : ℤ) ∣ a_L - y := hCong y (Finset.mem_filter.mp hyL).1 a_L (Finset.mem_filter.mp haLMem).1
        have hxNN : 0 ≤ (a_L - x) / (q₁ : ℤ) := Int.ediv_nonneg (by omega) (by omega)
        have hyNN : 0 ≤ (a_L - y) / (q₁ : ℤ) := Int.ediv_nonneg (by omega) (by omega)
        have hDivEq : (a_L - x) / (q₁ : ℤ) = (a_L - y) / (q₁ : ℤ) := by dsimp only [kMap] at hEq; omega
        have hMulEq : a_L - x = a_L - y := by
          rw [← Int.mul_ediv_cancel' hxD, ← Int.mul_ediv_cancel' hyD, hDivEq]
        omega
      have hSubK : (S_L.erase a_L).image kMap ⊆ Finset.Icc 1 K_max := fun k hk => by
        rcases Finset.mem_image.mp hk with ⟨e₁, he₁, rfl⟩
        have heL := Finset.mem_of_mem_erase he₁; have heNe := Finset.ne_of_mem_erase he₁
        have heLe : e₁ ≤ a_L := Finset.le_max' S_L e₁ heL
        have heLt : e₁ < a_L := lt_of_le_of_ne heLe heNe
        have hDvd : (q₁ : ℤ) ∣ a_L - e₁ := hCong e₁ (Finset.mem_filter.mp heL).1 a_L (Finset.mem_filter.mp haLMem).1
        have hMul : (q₁ : ℤ) * ((a_L - e₁) / (q₁ : ℤ)) = a_L - e₁ := Int.mul_ediv_cancel' hDvd
        have hB1 := Finset.mem_Icc.mp (hSub (Finset.mem_filter.mp heL).1)
        have hB0 := Finset.mem_Icc.mp (hSub (Finset.mem_filter.mp haLMem).1)
        have hSpan : a_L - e₁ ≤ (4 * R : ℤ) := by omega
        have hNN : 0 ≤ (a_L - e₁) / (q₁ : ℤ) := Int.ediv_nonneg (by omega) (by omega)
        have hkMul : kMap e₁ * q₁ ≤ 4 * R := by
          have : (kMap e₁ : ℤ) = (a_L - e₁) / (q₁ : ℤ) := Int.toNat_of_nonneg hNN
          have hZ : (kMap e₁ : ℤ) * (q₁ : ℤ) ≤ (4 * R : ℤ) := by rw [this, mul_comm, hMul]; exact hSpan
          exact_mod_cast hZ
        refine Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hq1).mpr hkMul⟩
        by_contra h0
        have hEq0 : kMap e₁ = 0 := by omega
        have : (a_L - e₁) / (q₁ : ℤ) = 0 := by dsimp only [kMap] at hEq0; omega
        rw [this, mul_zero] at hMul; omega
      have hTerm : ∀ e₁ ∈ S_L.erase a_L,
          dirKernCap ((n : ℝ) / (R : ℝ)) ((β₁ * (e₁ : ℝ) + c₀) / (N : ℝ)) ≤
            min ((n : ℝ) / (R : ℝ)) ((N : ℝ) / (2 * (kMap e₁ : ℝ) * (q₁ : ℝ) * B)) := fun e₁ he₁ => by
        have heL := Finset.mem_of_mem_erase he₁
        have heS1 := (Finset.mem_filter.mp heL).1
        have haS1 := (Finset.mem_filter.mp haLMem).1
        have haLe : (a_L : ℝ) ≤ x₀ := (Finset.mem_filter.mp haLMem).2
        have hDvd : (q₁ : ℤ) ∣ a_L - e₁ := hCong e₁ heS1 a_L haS1
        have hLe : e₁ ≤ a_L := Finset.le_max' S_L e₁ heL
        have hkPos : 1 ≤ kMap e₁ := (Finset.mem_Icc.mp (hSubK (Finset.mem_image_of_mem kMap he₁))).1
        have hkEq : (kMap e₁ : ℝ) * (q₁ : ℝ) = (a_L : ℝ) - (e₁ : ℝ) := by
          have h1 : (kMap e₁ : ℤ) = (a_L - e₁) / (q₁ : ℤ) := Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))
          have h2 : (kMap e₁ : ℤ) * (q₁ : ℤ) = a_L - e₁ := by rw [h1, mul_comm]; exact Int.mul_ediv_cancel' hDvd
          exact_mod_cast h2
        have hAbsGe : (kMap e₁ : ℝ) * (q₁ : ℝ) ≤ |(e₁ : ℝ) - x₀| := by
          have hLeR : (e₁ : ℝ) ≤ (a_L : ℝ) := Int.cast_le.mpr hLe
          have hNonpos : (e₁ : ℝ) - x₀ ≤ 0 := by linarith
          rw [abs_of_nonpos hNonpos]; linarith
        have hDistGe : (kMap e₁ : ℝ) * (q₁ : ℝ) * B / (N : ℝ) ≤ distToInt ((β₁ * (e₁ : ℝ) + c₀) / (N : ℝ)) := by
          rw [hDistEq e₁ heS1]
          have := mul_le_mul_of_nonneg_left hAbsGe hBPos.le
          exact div_le_div_of_nonneg_right (by linarith) hNPos.le
        have hDistPos : 0 < distToInt ((β₁ * (e₁ : ℝ) + c₀) / (N : ℝ)) := lt_of_lt_of_le (by positivity) hDistGe
        unfold dirKernCap; simp only [hDistPos.ne', ↓reduceIte]
        refine min_le_min_left _ ?_
        calc 1 / (2 * distToInt ((β₁ * (e₁ : ℝ) + c₀) / (N : ℝ)))
            ≤ 1 / (2 * ((kMap e₁ : ℝ) * (q₁ : ℝ) * B / (N : ℝ))) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hDistGe zero_le_two)
          _ = (N : ℝ) / (2 * (kMap e₁ : ℝ) * (q₁ : ℝ) * B) := by field_simp [hNPos.ne', hq1Pos.ne', hBPos.ne']
      have hRest : ∑ e₁ ∈ S_L.erase a_L, dirKernCap ((n : ℝ) / (R : ℝ)) ((β₁ * (e₁ : ℝ) + c₀) / (N : ℝ)) ≤
          ((N : ℝ) / (2 * (q₁ : ℝ) * B)) * (2 + Real.log (3 * B)) := by
        calc _ ≤ ∑ e₁ ∈ S_L.erase a_L, min ((n : ℝ) / (R : ℝ)) ((N : ℝ) / (2 * (kMap e₁ : ℝ) * (q₁ : ℝ) * B)) :=
              Finset.sum_le_sum hTerm
          _ = ∑ k ∈ (S_L.erase a_L).image kMap, min ((n : ℝ) / (R : ℝ)) ((N : ℝ) / (2 * (k : ℝ) * (q₁ : ℝ) * B)) :=
              (Finset.sum_image (f := fun k : ℕ => min ((n : ℝ) / (R : ℝ)) ((N : ℝ) / (2 * (k : ℝ) * (q₁ : ℝ) * B)))
                (fun a ha b hb h => hInj ha hb h)).symm
          _ ≤ ∑ k ∈ Finset.Icc 1 K_max, min ((n : ℝ) / (R : ℝ)) ((N : ℝ) / (2 * (k : ℝ) * (q₁ : ℝ) * B)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hSubK fun _ _ _ => le_min (by positivity) (by positivity)
          _ ≤ _ := hTailSum
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hNE, Finset.sum_empty]
      have hLog3B : 0 ≤ Real.log (3 * B) := Real.log_nonneg (by linarith); positivity
  linarith [show 2 * (((N : ℝ) / (2 * (q₁ : ℝ) * B)) * (2 + Real.log (3 * B))) =
      ((N : ℝ) / ((q₁ : ℝ) * B)) * (2 + Real.log (3 * B)) by ring]

set_option maxHeartbeats 400000 in
/-- **Estimate (d) Master Major-Arc Bound (`raySumK_majorArc_le`)**:
    For any reduced major-arc tuple `(a₁, a₂, q, β₁, β₂)` with `B := max 1 (max |β₁| |β₂|)` and
    no wrap-around (`8 * q * R_hi * B ≤ N`), bounds `raySumK n R_lo R_hi α₁ α₂` with exact `1 / (q * B)` decay! -/
theorem raySumK_majorArc_le {N n R_lo R_hi q : ℕ} (hn : 1 ≤ n) (hN : 4 * n ≤ N)
    (hLo : 1 ≤ R_lo) (hLe : R_lo ≤ R_hi) (hq : 1 ≤ q)
    {a₁ a₂ : ℤ} (hCop : Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) q = 1)
    {α₁ α₂ β₁ β₂ : ℝ}
    (hd1 : distToInt (α₁ - ((a₁ : ℝ) / (q : ℝ) + β₁ / (N : ℝ))) = 0)
    (hd2 : distToInt (α₂ - ((a₂ : ℝ) / (q : ℝ) + β₂ / (N : ℝ))) = 0)
    (hNoWrap : 8 * (q : ℝ) * (R_hi : ℝ) * max 1 (max |β₁| |β₂|) ≤ (N : ℝ)) :
    let B := max 1 (max |β₁| |β₂|)
    let L_log := 1 + 2 * Real.log (2 * (R_hi : ℝ))
    raySumK n R_lo R_hi α₁ α₂ ≤
      4 * (n : ℝ) * (N : ℝ) * L_log * (2 + Real.log (3 * B)) / ((q : ℝ) * B) +
      40 * (n : ℝ) ^ 2 / (R_lo : ℝ) +
      4 * (n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / ((R_lo : ℝ) * B) +
      (64 * (n : ℝ) * (R_hi : ℝ) + 18 * (q : ℝ) * (n : ℝ) * L_log) * (1 + Real.log (q : ℝ)) := by
  intro B L_log
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBPos : 0 < B := by linarith
  have hβ1Le : |β₁| ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hβ2Le : |β₂| ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLog3B0 : 0 ≤ Real.log (3 * B) := Real.log_nonneg (by linarith)
  have hLogQ0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hq)
  have hDyad := dyadic_shell_helpers hLo hLe
  obtain ⟨k₁, hk₁⟩ := (distToInt_eq_zero_iff _).mp hd1
  obtain ⟨k₂, hk₂⟩ := (distToInt_eq_zero_iff _).mp hd2
  have hArgEq : ∀ (H : ℝ) (e : ℤ × ℤ),
      dirKernCap H (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) =
        dirKernCap H ((((a₁ * e.1 + a₂ * e.2 : ℤ) : ℝ) / (q : ℝ)) + (β₁ * (e.1 : ℝ) + β₂ * (e.2 : ℝ)) / (N : ℝ)) := fun H e => by
    have hEq : α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ) =
        ((((a₁ * e.1 + a₂ * e.2 : ℤ) : ℝ) / (q : ℝ)) + (β₁ * (e.1 : ℝ) + β₂ * (e.2 : ℝ)) / (N : ℝ)) +
        ((k₁ * e.1 + k₂ * e.2 : ℤ) : ℝ) := by
      have h1 : α₁ = (a₁ : ℝ) / (q : ℝ) + β₁ / (N : ℝ) + (k₁ : ℝ) := by linarith
      have h2 : α₂ = (a₂ : ℝ) / (q : ℝ) + β₂ / (N : ℝ) + (k₂ : ℝ) := by linarith
      rw [h1, h2]; push_cast; ring
    rw [hEq, dirKernCap_add_int]
  -- Non-resonant shell bound (uniform in `R ≤ R_hi`, `1 ≤ R`):
  have hNonResShell : ∀ (R : ℕ), 1 ≤ R → R ≤ R_hi →
      ∑ e ∈ (intBox (2 * R)).filter (fun e => ¬ ((q : ℤ) ∣ a₁ * e.1 + a₂ * e.2)),
        dirKernCap ((n : ℝ) / (R : ℝ)) (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) ≤
      (32 * (R : ℝ) ^ 2 + 18 * (q : ℝ) * (R : ℝ)) * (1 + Real.log (q : ℝ)) := by
    intro R hR1 hRLe
    set NR := (intBox (2 * R)).filter (fun e => ¬ ((q : ℤ) ∣ a₁ * e.1 + a₂ * e.2))
    have hPartNR : NR = (Finset.Icc 1 (q - 1)).biUnion fun m =>
        (intBox (2 * R)).filter fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2 - (m : ℤ) := by
      ext e; simp only [NR, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · rintro ⟨heB, hNdvd⟩
        set m := ((a₁ * e.1 + a₂ * e.2) % (q : ℤ)).toNat
        have hModNN : 0 ≤ (a₁ * e.1 + a₂ * e.2) % (q : ℤ) := Int.emod_nonneg _ (by omega)
        have hModLt : (a₁ * e.1 + a₂ * e.2) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by omega)
        have hModNe : (a₁ * e.1 + a₂ * e.2) % (q : ℤ) ≠ 0 := fun h0 => hNdvd (Int.dvd_of_emod_eq_zero h0)
        have hmZ : (m : ℤ) = (a₁ * e.1 + a₂ * e.2) % (q : ℤ) := Int.toNat_of_nonneg hModNN
        refine ⟨m, ⟨by omega, by omega⟩, heB, ?_⟩
        refine ⟨(a₁ * e.1 + a₂ * e.2) / (q : ℤ), ?_⟩
        have := Int.mul_ediv_add_emod (a₁ * e.1 + a₂ * e.2) (q : ℤ); linarith
      · rintro ⟨m, ⟨hm1, hmLe⟩, heB, ⟨k, hk⟩⟩
        refine ⟨heB, ?_⟩
        intro ⟨k', hk'⟩
        have hEq : (m : ℤ) = (q : ℤ) * (k' - k) := by linarith
        have hMod : (m : ℤ) % (q : ℤ) = 0 := by rw [hEq]; exact Int.mul_emod_right _ _
        have hModSelf : (m : ℤ) % (q : ℤ) = (m : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
        omega
    have hPerM : ∀ m ∈ Finset.Icc 1 (q - 1),
        ∑ e ∈ (intBox (2 * R)).filter (fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2 - (m : ℤ)),
          dirKernCap ((n : ℝ) / (R : ℝ)) (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) ≤
        (16 * (R : ℝ) ^ 2 + 9 * (q : ℝ) * (R : ℝ)) * ((1 : ℝ) / ((min m (q - m) : ℕ) : ℝ)) := fun m hm => by
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmLt⟩
      have hd1Pos : 1 ≤ min m (q - m) := le_min hm1 (by omega)
      have hd1R : (0 : ℝ) < ((min m (q - m) : ℕ) : ℝ) := Nat.cast_pos.mpr hd1Pos
      have hEachE : ∀ e ∈ (intBox (2 * R)).filter (fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2 - (m : ℤ)),
          dirKernCap ((n : ℝ) / (R : ℝ)) (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) ≤ (q : ℝ) / ((min m (q - m) : ℕ) : ℝ) := fun e he => by
        rw [hArgEq]
        have heB := Finset.mem_product.mp (Finset.mem_filter.mp he).1
        rcases (Finset.mem_filter.mp he).2 with ⟨k, hk⟩
        have hMainEq : (((a₁ * e.1 + a₂ * e.2 : ℤ) : ℝ) / (q : ℝ)) = (m : ℝ) / (q : ℝ) + (k : ℝ) := by
          have hC : ((a₁ * e.1 + a₂ * e.2 : ℤ) : ℝ) = (m : ℝ) + (q : ℝ) * (k : ℝ) := by
            have : a₁ * e.1 + a₂ * e.2 = (m : ℤ) + (q : ℤ) * k := by linarith
            exact_mod_cast this
          rw [hC]; field_simp [hqPos.ne']
        have hDistMain : distToInt ((m : ℝ) / (q : ℝ)) = ((min m (q - m) : ℕ) : ℝ) / (q : ℝ) := by
          have h0 : 0 ≤ (m : ℝ) / (q : ℝ) := by positivity
          have h1 : (m : ℝ) / (q : ℝ) < 1 := (div_lt_one hqPos).mpr (by exact_mod_cast (by omega : m < q))
          unfold distToInt; rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]
          have hSub : 1 - (m : ℝ) / (q : ℝ) = ((q - m : ℕ) : ℝ) / (q : ℝ) := by
            rw [Nat.cast_sub (by omega : m ≤ q)]; field_simp [hqPos.ne']
          rw [hSub]
          rcases le_total m (q - m) with hle | hle
          · rw [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hle) hqPos.le)]
          · rw [min_eq_right hle, min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast hle) hqPos.le)]
        have hPert : distToInt ((β₁ * (e.1 : ℝ) + β₂ * (e.2 : ℝ)) / (N : ℝ)) ≤ 1 / (2 * (q : ℝ)) := by
          have he1 : |(e.1 : ℝ)| ≤ 2 * (R : ℝ) := abs_le.mpr ⟨by exact_mod_cast (Finset.mem_Icc.mp heB.1).1, by exact_mod_cast (Finset.mem_Icc.mp heB.1).2⟩
          have he2 : |(e.2 : ℝ)| ≤ 2 * (R : ℝ) := abs_le.mpr ⟨by exact_mod_cast (Finset.mem_Icc.mp heB.2).1, by exact_mod_cast (Finset.mem_Icc.mp heB.2).2⟩
          have hNum : |β₁ * (e.1 : ℝ) + β₂ * (e.2 : ℝ)| ≤ 4 * (R : ℝ) * B := by
            calc |β₁ * (e.1 : ℝ) + β₂ * (e.2 : ℝ)| ≤ |β₁| * |(e.1 : ℝ)| + |β₂| * |(e.2 : ℝ)| := by
                  rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
              _ ≤ B * (2 * (R : ℝ)) + B * (2 * (R : ℝ)) :=
                  add_le_add (mul_le_mul hβ1Le he1 (abs_nonneg _) hBPos.le) (mul_le_mul hβ2Le he2 (abs_nonneg _) hBPos.le)
              _ = 4 * (R : ℝ) * B := by ring
          have hRLeR : (R : ℝ) ≤ (R_hi : ℝ) := by exact_mod_cast hRLe
          have h4q : 8 * (q : ℝ) * (R : ℝ) * B ≤ (N : ℝ) := le_trans (by nlinarith [mul_pos hqPos hBPos]) hNoWrap
          calc distToInt ((β₁ * (e.1 : ℝ) + β₂ * (e.2 : ℝ)) / (N : ℝ))
              ≤ |(β₁ * (e.1 : ℝ) + β₂ * (e.2 : ℝ)) / (N : ℝ)| := distToInt_le_abs _
            _ = |β₁ * (e.1 : ℝ) + β₂ * (e.2 : ℝ)| / (N : ℝ) := by rw [abs_div, abs_of_pos hNPos]
            _ ≤ 4 * (R : ℝ) * B / (N : ℝ) := div_le_div_of_nonneg_right hNum hNPos.le
            _ ≤ 1 / (2 * (q : ℝ)) := by rw [div_le_div_iff₀ hNPos (by positivity)]; linarith
        have hDistGe : ((min m (q - m) : ℕ) : ℝ) / (2 * (q : ℝ)) ≤
            distToInt ((((a₁ * e.1 + a₂ * e.2 : ℤ) : ℝ) / (q : ℝ)) + (β₁ * (e.1 : ℝ) + β₂ * (e.2 : ℝ)) / (N : ℝ)) := by
          rw [hMainEq, add_right_comm, distToInt_add_int]
          have hTri := distToInt_sub_ge ((m : ℝ) / (q : ℝ)) ((β₁ * (e.1 : ℝ) + β₂ * (e.2 : ℝ)) / (N : ℝ))
          rw [hDistMain] at hTri
          have hd1Ge : (1 : ℝ) ≤ ((min m (q - m) : ℕ) : ℝ) := Nat.one_le_cast.mpr hd1Pos
          have hHalf : 1 / (2 * (q : ℝ)) ≤ ((min m (q - m) : ℕ) : ℝ) / (2 * (q : ℝ)) :=
            div_le_div_of_nonneg_right hd1Ge (by positivity)
          have hEq2 : ((min m (q - m) : ℕ) : ℝ) / (q : ℝ) - ((min m (q - m) : ℕ) : ℝ) / (2 * (q : ℝ)) =
              ((min m (q - m) : ℕ) : ℝ) / (2 * (q : ℝ)) := by ring
          linarith
        have hDistPos : 0 < distToInt ((((a₁ * e.1 + a₂ * e.2 : ℤ) : ℝ) / (q : ℝ)) + (β₁ * (e.1 : ℝ) + β₂ * (e.2 : ℝ)) / (N : ℝ)) :=
          lt_of_lt_of_le (by positivity) hDistGe
        unfold dirKernCap; simp only [hDistPos.ne', ↓reduceIte]
        refine le_trans (min_le_right _ _) ?_
        calc 1 / (2 * distToInt _) ≤ 1 / (2 * (((min m (q - m) : ℕ) : ℝ) / (2 * (q : ℝ)))) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hDistGe zero_le_two)
          _ = (q : ℝ) / ((min m (q - m) : ℕ) : ℝ) := by field_simp [hqPos.ne', hd1R.ne']
      calc _ ≤ ∑ _e ∈ (intBox (2 * R)).filter (fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2 - (m : ℤ)),
                ((q : ℝ) / ((min m (q - m) : ℕ) : ℝ)) := Finset.sum_le_sum hEachE
        _ = (((intBox (2 * R)).filter (fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2 - (m : ℤ))).card : ℝ) *
              ((q : ℝ) / ((min m (q - m) : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (16 * (R : ℝ) ^ 2 / (q : ℝ) + 9 * (R : ℝ)) * ((q : ℝ) / ((min m (q - m) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (card_congr_mod_intBox_le hR1 hq hCop (m : ℤ)) (by positivity)
        _ = (16 * (R : ℝ) ^ 2 + 9 * (q : ℝ) * (R : ℝ)) * ((1 : ℝ) / ((min m (q - m) : ℕ) : ℝ)) := by
            field_simp [hqPos.ne', hd1R.ne']
    have hHarmMin : ∑ m ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / ((min m (q - m) : ℕ) : ℝ) ≤ 2 * (1 + Real.log (q : ℝ)) := by
      have hPt : ∀ m ∈ Finset.Icc 1 (q - 1),
          (1 : ℝ) / ((min m (q - m) : ℕ) : ℝ) ≤ (1 : ℝ) / (m : ℝ) + (1 : ℝ) / ((q - m : ℕ) : ℝ) := fun m _ => by
        rcases le_total m (q - m) with hle | hle
        · rw [min_eq_left hle]; linarith [show (0 : ℝ) ≤ 1 / ((q - m : ℕ) : ℝ) by positivity]
        · rw [min_eq_right hle]; linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]
      have hS1 : ∑ m ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (q : ℝ) :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le q 1))
          fun _ _ _ => by positivity) (harmonic_sum_le hq)
      have hS2 : ∑ m ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / ((q - m : ℕ) : ℝ) ≤ 1 + Real.log (q : ℝ) := by
        have hInj : Set.InjOn (fun m : ℕ => q - m) (Finset.Icc 1 (q - 1)) := fun a ha b hb h => by
          dsimp only at h
          have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2; omega
        have hSub : (Finset.Icc 1 (q - 1)).image (fun m => q - m) ⊆ Finset.Icc 1 q := fun k hk => by
          rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
          have := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) (fun a ha b hb h => hInj ha hb h)]
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity) (harmonic_sum_le hq)
      calc _ ≤ (∑ m ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / (m : ℝ)) + ∑ m ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / ((q - m : ℕ) : ℝ) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hPt
        _ ≤ 2 * (1 + Real.log (q : ℝ)) := by linarith
    calc _ ≤ ∑ m ∈ Finset.Icc 1 (q - 1),
              ∑ e ∈ (intBox (2 * R)).filter (fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2 - (m : ℤ)),
                dirKernCap ((n : ℝ) / (R : ℝ)) (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) := by
            rw [hPartNR]; exact Geometry.sum_biUnion_le_sum _ _ _ fun _ => dirKernCap_nonneg (by positivity) _
      _ ≤ ∑ m ∈ Finset.Icc 1 (q - 1), (16 * (R : ℝ) ^ 2 + 9 * (q : ℝ) * (R : ℝ)) * ((1 : ℝ) / ((min m (q - m) : ℕ) : ℝ)) :=
            Finset.sum_le_sum hPerM
      _ = (16 * (R : ℝ) ^ 2 + 9 * (q : ℝ) * (R : ℝ)) * ∑ m ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / ((min m (q - m) : ℕ) : ℝ) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (16 * (R : ℝ) ^ 2 + 9 * (q : ℝ) * (R : ℝ)) * (2 * (1 + Real.log (q : ℝ))) :=
            mul_le_mul_of_nonneg_left hHarmMin (by positivity)
      _ = (32 * (R : ℝ) ^ 2 + 18 * (q : ℝ) * (R : ℝ)) * (1 + Real.log (q : ℝ)) := by ring
  -- Resonant shell bound (for BOTH `B = 1` and `1 < B`):
  have hResShell : ∀ (R : ℕ), 1 ≤ R → R ≤ R_hi →
      ((n : ℝ) / (R : ℝ)) *
        ∑ e ∈ (intBox (2 * R)).filter (fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2),
          dirKernCap ((n : ℝ) / (R : ℝ)) (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) ≤
      4 * (n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / ((q : ℝ) * B) +
      (10 * (n : ℝ) ^ 2) * ((1 : ℝ) / (R : ℝ)) +
      ((n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / B) * ((1 : ℝ) / (R : ℝ)) := by
    intro R hR1 hRLe
    have hRPos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
    have hEachRes : ∀ e ∈ (intBox (2 * R)).filter (fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2),
        dirKernCap ((n : ℝ) / (R : ℝ)) (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) =
        dirKernCap ((n : ℝ) / (R : ℝ)) ((β₁ * (e.1 : ℝ) + β₂ * (e.2 : ℝ)) / (N : ℝ)) := fun e he => by
      rw [hArgEq]
      rcases (Finset.mem_filter.mp he).2 with ⟨k, hk⟩
      have hEq : (((a₁ * e.1 + a₂ * e.2 : ℤ) : ℝ) / (q : ℝ)) = (k : ℝ) := by
        have hC : ((a₁ * e.1 + a₂ * e.2 : ℤ) : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
        rw [hC]; field_simp [hqPos.ne']
      rw [hEq, add_comm, dirKernCap_add_int]
    rw [Finset.sum_congr rfl hEachRes]
    by_cases hBgt1 : 1 < B
    · -- Helper when the FIRST coordinate has `|γ₁| = B`:
      have hFirst : ∀ (c₁ c₂ : ℤ) (γ₁ γ₂ : ℝ),
          Nat.gcd (Nat.gcd c₁.natAbs c₂.natAbs) q = 1 → |γ₁| = B → |γ₂| ≤ B →
          ((n : ℝ) / (R : ℝ)) *
            ∑ e ∈ (intBox (2 * R)).filter (fun e => (q : ℤ) ∣ c₁ * e.1 + c₂ * e.2),
              dirKernCap ((n : ℝ) / (R : ℝ)) ((γ₁ * (e.1 : ℝ) + γ₂ * (e.2 : ℝ)) / (N : ℝ)) ≤
          4 * (n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / ((q : ℝ) * B) +
          (10 * (n : ℝ) ^ 2) * ((1 : ℝ) / (R : ℝ)) +
          ((n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / B) * ((1 : ℝ) / (R : ℝ)) := by
        intro c₁ c₂ γ₁ γ₂ hCop' hγ1Eq hγ2Le
        set g₁ : ℕ := Nat.gcd c₁.natAbs q
        set q₁ : ℕ := q / g₁
        have hg1Pos : 1 ≤ g₁ := Nat.gcd_pos_of_pos_right _ hq
        have hq1Pos : 1 ≤ q₁ := Nat.div_pos (Nat.gcd_le_right _ hq) hg1Pos
        have hMulQ : g₁ * q₁ = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
        have hCopG1C2 : IsCoprime (g₁ : ℤ) c₂ := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          have hNat : Nat.gcd g₁ c₂.natAbs = 1 := by
            dsimp only [g₁]; rw [Nat.gcd_assoc, Nat.gcd_comm q c₂.natAbs, ← Nat.gcd_assoc]; exact hCop'
          simpa [Int.gcd] using hNat
        have hCopQ1C1 : IsCoprime (q₁ : ℤ) (c₁ / (g₁ : ℤ)) := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          have hc1Mul : (g₁ : ℤ) * (c₁ / (g₁ : ℤ)) = c₁ :=
            Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left c₁.natAbs q))
          have hAbs : (c₁ / (g₁ : ℤ)).natAbs = c₁.natAbs / g₁ := by
            have h1 : g₁ * (c₁ / (g₁ : ℤ)).natAbs = c₁.natAbs := by
              have := congrArg Int.natAbs hc1Mul; simpa [Int.natAbs_mul] using this
            have h2 : g₁ * (c₁.natAbs / g₁) = c₁.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
            exact Nat.eq_of_mul_eq_mul_left hg1Pos (h1.trans h2.symm)
          have hNat : Nat.Coprime q₁ (c₁.natAbs / g₁) := (Nat.coprime_div_gcd_div_gcd hg1Pos).symm
          simpa [Int.gcd, hAbs] using hNat
        set I2R := Finset.Icc (-((2 * R : ℕ) : ℤ)) ((2 * R : ℕ) : ℤ)
        set S₂ := I2R.filter fun y => (g₁ : ℤ) ∣ c₂ * y
        have hCardS2 : (S₂.card : ℝ) ≤ 4 * (R : ℝ) / (g₁ : ℝ) + 1 := by
          refine card_congr_Icc_two_R_le hR1 hg1Pos S₂ (Finset.filter_subset _ _) fun y₁ hy₁ y₂ hy₂ => ?_
          have hDiff : (g₁ : ℤ) ∣ c₂ * (y₂ - y₁) := by
            rw [mul_sub]; exact dvd_sub (Finset.mem_filter.mp hy₂).2 (Finset.mem_filter.mp hy₁).2
          exact hCopG1C2.dvd_of_dvd_mul_left hDiff
        have hSubBi : (intBox (2 * R)).filter (fun e => (q : ℤ) ∣ c₁ * e.1 + c₂ * e.2) ⊆
            S₂.biUnion fun y => (I2R.filter fun x => (q : ℤ) ∣ c₁ * x + c₂ * y).image fun x => (x, y) := by
          intro e he
          have heF := Finset.mem_filter.mp he; have heB := Finset.mem_product.mp heF.1
          have hg1Dvd : (g₁ : ℤ) ∣ c₂ * e.2 := by
            have h1 : (g₁ : ℤ) ∣ c₁ * e.1 + c₂ * e.2 := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) heF.2
            have h2 : (g₁ : ℤ) ∣ c₁ * e.1 := dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)) _
            have hEq : c₂ * e.2 = (c₁ * e.1 + c₂ * e.2) - c₁ * e.1 := by ring
            rw [hEq]; exact dvd_sub h1 h2
          exact Finset.mem_biUnion.mpr ⟨e.2, Finset.mem_filter.mpr ⟨heB.2, hg1Dvd⟩,
            Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨heB.1, heF.2⟩, rfl⟩⟩
        have hSmall : 4 * (R : ℝ) * B ≤ (N : ℝ) / 2 := by
          have h1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
          have h2 : (R : ℝ) ≤ (R_hi : ℝ) := by exact_mod_cast hRLe
          nlinarith [mul_pos hqPos hBPos]
        have hPerY : ∀ y ∈ S₂,
            ∑ x ∈ I2R.filter (fun x => (q : ℤ) ∣ c₁ * x + c₂ * y),
              dirKernCap ((n : ℝ) / (R : ℝ)) ((γ₁ * (x : ℝ) + γ₂ * (y : ℝ)) / (N : ℝ)) ≤
            2 * ((n : ℝ) / (R : ℝ)) + ((N : ℝ) / ((q₁ : ℝ) * B)) * (2 + Real.log (3 * B)) := fun y hy => by
          have hyB := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
          have hyAbs : |(y : ℝ)| ≤ 2 * (R : ℝ) := abs_le.mpr ⟨by exact_mod_cast hyB.1, by exact_mod_cast hyB.2⟩
          have hc0 : |γ₂ * (y : ℝ)| ≤ 2 * (R : ℝ) * B := by
            rw [abs_mul]
            calc |γ₂| * |(y : ℝ)| ≤ B * (2 * (R : ℝ)) := mul_le_mul hγ2Le hyAbs (abs_nonneg _) hBPos.le
              _ = 2 * (R : ℝ) * B := by ring
          refine sum_dirKernCap_ap_tail_le hn hN hR1 hq1Pos hBgt1 hγ1Eq hc0 hSmall _ (Finset.filter_subset _ _) fun x₁ hx₁ x₂ hx₂ => ?_
          have hDiff : (q : ℤ) ∣ c₁ * (x₂ - x₁) := by
            have : c₁ * (x₂ - x₁) = (c₁ * x₂ + c₂ * y) - (c₁ * x₁ + c₂ * y) := by ring
            rw [this]; exact dvd_sub (Finset.mem_filter.mp hx₂).2 (Finset.mem_filter.mp hx₁).2
          have hq1Dvd : (q₁ : ℤ) ∣ (c₁ / (g₁ : ℤ)) * (x₂ - x₁) := by
            rcases hDiff with ⟨k, hk⟩; refine ⟨k, ?_⟩
            have hc1Mul : (g₁ : ℤ) * (c₁ / (g₁ : ℤ)) = c₁ :=
              Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left c₁.natAbs q))
            have hqMulZ : (g₁ : ℤ) * (q₁ : ℤ) = (q : ℤ) := by exact_mod_cast hMulQ
            apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (by omega : g₁ ≠ 0))
            calc (g₁ : ℤ) * ((c₁ / (g₁ : ℤ)) * (x₂ - x₁)) = c₁ * (x₂ - x₁) := by rw [← mul_assoc, hc1Mul]
              _ = (q : ℤ) * k := hk
              _ = (g₁ : ℤ) * ((q₁ : ℤ) * k) := by rw [← mul_assoc, hqMulZ]
          exact hCopQ1C1.dvd_of_dvd_mul_left hq1Dvd
        have hSumLe : ∑ e ∈ (intBox (2 * R)).filter (fun e => (q : ℤ) ∣ c₁ * e.1 + c₂ * e.2),
              dirKernCap ((n : ℝ) / (R : ℝ)) ((γ₁ * (e.1 : ℝ) + γ₂ * (e.2 : ℝ)) / (N : ℝ)) ≤
            (4 * (R : ℝ) / (g₁ : ℝ) + 1) * (2 * ((n : ℝ) / (R : ℝ)) + ((N : ℝ) / ((q₁ : ℝ) * B)) * (2 + Real.log (3 * B))) := by
          calc _ ≤ ∑ y ∈ S₂, ∑ e ∈ (I2R.filter fun x => (q : ℤ) ∣ c₁ * x + c₂ * y).image (fun x => (x, y)),
                    dirKernCap ((n : ℝ) / (R : ℝ)) ((γ₁ * (e.1 : ℝ) + γ₂ * (e.2 : ℝ)) / (N : ℝ)) :=
                le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSubBi fun _ _ _ => dirKernCap_nonneg (by positivity) _)
                  (Geometry.sum_biUnion_le_sum _ _ _ fun _ => dirKernCap_nonneg (by positivity) _)
            _ ≤ ∑ y ∈ S₂, ∑ x ∈ I2R.filter (fun x => (q : ℤ) ∣ c₁ * x + c₂ * y),
                  dirKernCap ((n : ℝ) / (R : ℝ)) ((γ₁ * (x : ℝ) + γ₂ * (y : ℝ)) / (N : ℝ)) :=
                Finset.sum_le_sum fun _ _ => Finset.sum_image_le_of_nonneg fun _ _ => dirKernCap_nonneg (by positivity) _
            _ ≤ ∑ _y ∈ S₂, (2 * ((n : ℝ) / (R : ℝ)) + ((N : ℝ) / ((q₁ : ℝ) * B)) * (2 + Real.log (3 * B))) :=
                Finset.sum_le_sum hPerY
            _ = (S₂.card : ℝ) * (2 * ((n : ℝ) / (R : ℝ)) + ((N : ℝ) / ((q₁ : ℝ) * B)) * (2 + Real.log (3 * B))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right hCardS2 (by positivity)
        have hMulR : (g₁ : ℝ) * (q₁ : ℝ) = (q : ℝ) := by exact_mod_cast hMulQ
        have hg1Ge1 : (1 : ℝ) ≤ (g₁ : ℝ) := Nat.one_le_cast.mpr hg1Pos
        have hq1Ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := Nat.one_le_cast.mpr hq1Pos
        have hRGe1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR1
        calc _ ≤ ((n : ℝ) / (R : ℝ)) * ((4 * (R : ℝ) / (g₁ : ℝ) + 1) *
                  (2 * ((n : ℝ) / (R : ℝ)) + ((N : ℝ) / ((q₁ : ℝ) * B)) * (2 + Real.log (3 * B)))) :=
                mul_le_mul_of_nonneg_left hSumLe (by positivity)
          _ = 4 * (n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / (((g₁ : ℝ) * (q₁ : ℝ)) * B) +
              (8 * (n : ℝ) ^ 2 / (g₁ : ℝ)) * ((1 : ℝ) / (R : ℝ)) +
              (2 * (n : ℝ) ^ 2 / (R : ℝ)) * ((1 : ℝ) / (R : ℝ)) +
              ((n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / ((q₁ : ℝ) * B)) * ((1 : ℝ) / (R : ℝ)) := by
              field_simp [hRPos.ne', (Nat.cast_pos.mpr hg1Pos).ne', (Nat.cast_pos.mpr hq1Pos).ne', hBPos.ne']; ring
          _ ≤ 4 * (n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / ((q : ℝ) * B) +
              (8 * (n : ℝ) ^ 2) * ((1 : ℝ) / (R : ℝ)) +
              (2 * (n : ℝ) ^ 2) * ((1 : ℝ) / (R : ℝ)) +
              ((n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / B) * ((1 : ℝ) / (R : ℝ)) := by
              rw [hMulR]
              refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_
              · exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hg1Ge1) (by positivity)
              · exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hRGe1) (by positivity)
              · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact div_le_div_of_nonneg_left (by positivity) hBPos (by nlinarith)
          _ = _ := by ring
      have hMaxGt : 1 < max |β₁| |β₂| := by
        dsimp only [B] at hBgt1
        rcases max_cases (1 : ℝ) (max |β₁| |β₂|) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      rcases le_total |β₂| |β₁| with hle | hle
      · have hEq : |β₁| = B := by
          dsimp only [B]; rw [max_eq_left hle] at hMaxGt ⊢; rw [max_eq_right hMaxGt.le]
        exact hFirst a₁ a₂ β₁ β₂ hCop hEq hβ2Le
      · have hEq : |β₂| = B := by
          dsimp only [B]; rw [max_eq_right hle] at hMaxGt ⊢; rw [max_eq_right hMaxGt.le]
        have hCopSwap : Nat.gcd (Nat.gcd a₂.natAbs a₁.natAbs) q = 1 := by rw [Nat.gcd_comm a₂.natAbs]; exact hCop
        let sw : ℤ × ℤ → ℤ × ℤ := fun e => (e.2, e.1)
        have hInv : ∀ e, sw (sw e) = e := fun _ => rfl
        have hImg : ((intBox (2 * R)).filter fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2).image sw =
            (intBox (2 * R)).filter fun e => (q : ℤ) ∣ a₂ * e.1 + a₁ * e.2 := by
          ext e; simp only [Finset.mem_image, Finset.mem_filter, intBox, Finset.mem_product, Finset.mem_Icc]
          constructor
          · rintro ⟨u, ⟨⟨h1, h2⟩, hd⟩, rfl⟩; exact ⟨⟨h2, h1⟩, by dsimp [sw]; rwa [add_comm]⟩
          · rintro ⟨⟨h1, h2⟩, hd⟩; exact ⟨sw e, ⟨⟨h2, h1⟩, by dsimp [sw]; rwa [add_comm]⟩, hInv e⟩
        have hSwapEq : ∑ e ∈ (intBox (2 * R)).filter (fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2),
              dirKernCap ((n : ℝ) / (R : ℝ)) ((β₁ * (e.1 : ℝ) + β₂ * (e.2 : ℝ)) / (N : ℝ)) =
            ∑ e ∈ (intBox (2 * R)).filter (fun e => (q : ℤ) ∣ a₂ * e.1 + a₁ * e.2),
              dirKernCap ((n : ℝ) / (R : ℝ)) ((β₂ * (e.1 : ℝ) + β₁ * (e.2 : ℝ)) / (N : ℝ)) := by
          rw [← hImg, Finset.sum_image (fun a _ b _ h => by have := congrArg sw h; rwa [hInv, hInv] at this)]
          exact Finset.sum_congr rfl fun e _ => by dsimp [sw]; congr 1; ring
        rw [hSwapEq]; exact hFirst a₂ a₁ β₂ β₁ hCopSwap hEq hβ1Le
    · -- `B = 1` case: trivial cap `dirKernCap ≤ n / R` + `card_congr_mod_intBox_le`!
      have hBEq1 : B = 1 := le_antisymm (not_lt.mp hBgt1) hB1
      have hSub0 : (intBox (2 * R)).filter (fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2) =
          (intBox (2 * R)).filter (fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2 - 0) := by simp
      have hCard := card_congr_mod_intBox_le hR1 hq hCop 0
      rw [← hSub0] at hCard
      have h4n : 4 * (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      calc _ ≤ ((n : ℝ) / (R : ℝ)) * (∑ _e ∈ (intBox (2 * R)).filter (fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2), ((n : ℝ) / (R : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => dirKernCap_le_H _) (by positivity)
        _ = ((n : ℝ) / (R : ℝ)) ^ 2 * (((intBox (2 * R)).filter (fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((n : ℝ) / (R : ℝ)) ^ 2 * (16 * (R : ℝ) ^ 2 / (q : ℝ) + 9 * (R : ℝ)) :=
            mul_le_mul_of_nonneg_left hCard (by positivity)
        _ = 16 * (n : ℝ) ^ 2 / (q : ℝ) + (9 * (n : ℝ) ^ 2) * ((1 : ℝ) / (R : ℝ)) := by field_simp [hRPos.ne', hqPos.ne']
        _ ≤ 4 * (n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / ((q : ℝ) * B) +
            (10 * (n : ℝ) ^ 2) * ((1 : ℝ) / (R : ℝ)) +
            ((n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / B) * ((1 : ℝ) / (R : ℝ)) := by
            rw [hBEq1, mul_one, mul_one, div_one]
            have hMain : 16 * (n : ℝ) ^ 2 / (q : ℝ) ≤ 4 * (n : ℝ) * (N : ℝ) * (2 + Real.log 3) / (q : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hqPos.le
              have hLog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
              calc 16 * (n : ℝ) ^ 2 = (4 * (n : ℝ)) * (4 * (n : ℝ)) := by ring
                _ ≤ (4 * (n : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_left h4n (by positivity)
                _ ≤ (4 * (n : ℝ) * (N : ℝ)) * (2 + Real.log 3) := by
                    nlinarith [show (0 : ℝ) ≤ 4 * (n : ℝ) * (N : ℝ) by positivity]
            have hExtra1 : (9 * (n : ℝ) ^ 2) * ((1 : ℝ) / (R : ℝ)) ≤ (10 * (n : ℝ) ^ 2) * ((1 : ℝ) / (R : ℝ)) := by
              have : 0 ≤ (n : ℝ) ^ 2 * ((1 : ℝ) / (R : ℝ)) := by positivity
              linarith
            have hExtra2 : 0 ≤ ((n : ℝ) * (N : ℝ) * (2 + Real.log 3)) * ((1 : ℝ) / (R : ℝ)) := by
              have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num); positivity
            linarith
  -- Sum Resonant + Non-Resonant over dyadic shells `j ∈ Icc (log 2 R_lo) (log 2 R_hi)`:
  refine le_trans (raySumK_le_dyadic_shells n hLo hLe α₁ α₂) ?_
  have hPerJ : ∀ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi),
      ((n : ℝ) / ((2 : ℝ) ^ j)) *
        ∑ e ∈ intBox (2 * 2 ^ j), dirKernCap ((n : ℝ) / ((2 : ℝ) ^ j)) (α₁ * (e.1 : ℝ) + α₂ * (e.2 : ℝ)) ≤
      4 * (n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / ((q : ℝ) * B) +
      (10 * (n : ℝ) ^ 2) * ((1 : ℝ) / ((2 : ℝ) ^ j)) +
      ((n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / B) * ((1 : ℝ) / ((2 : ℝ) ^ j)) +
      (32 * (n : ℝ) * (1 + Real.log (q : ℝ))) * ((2 : ℝ) ^ j) +
      18 * (q : ℝ) * (n : ℝ) * (1 + Real.log (q : ℝ)) := fun j hj => by
    have hR1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    have hRLe : 2 ^ j ≤ R_hi := le_trans (Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hj).2)
      (Nat.pow_log_le_self 2 (by omega))
    have hCast2 : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
    have hSplitBox : intBox (2 * 2 ^ j) =
        (intBox (2 * 2 ^ j)).filter (fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2) ∪
        (intBox (2 * 2 ^ j)).filter (fun e => ¬ ((q : ℤ) ∣ a₁ * e.1 + a₂ * e.2)) := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hDisjBox : Disjoint ((intBox (2 * 2 ^ j)).filter (fun e => (q : ℤ) ∣ a₁ * e.1 + a₂ * e.2))
        ((intBox (2 * 2 ^ j)).filter (fun e => ¬ ((q : ℤ) ∣ a₁ * e.1 + a₂ * e.2))) :=
      Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hSplitBox, Finset.sum_union hDisjBox, mul_add]
    have h1 := hResShell (2 ^ j) hR1 hRLe; rw [hCast2] at h1
    have h2 := mul_le_mul_of_nonneg_left (hNonResShell (2 ^ j) hR1 hRLe) (show 0 ≤ (n : ℝ) / ((2 : ℝ) ^ j) by positivity)
    rw [hCast2] at h2
    have h2Eq : ((n : ℝ) / ((2 : ℝ) ^ j)) * ((32 * ((2 : ℝ) ^ j) ^ 2 + 18 * (q : ℝ) * ((2 : ℝ) ^ j)) * (1 + Real.log (q : ℝ))) =
        (32 * (n : ℝ) * (1 + Real.log (q : ℝ))) * ((2 : ℝ) ^ j) + 18 * (q : ℝ) * (n : ℝ) * (1 + Real.log (q : ℝ)) := by
      have hPowNe : ((2 : ℝ) ^ j) ≠ 0 := by positivity
      field_simp [hPowNe]
    rw [h2Eq] at h2; linarith
  calc _ ≤ ∑ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi),
            (4 * (n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / ((q : ℝ) * B) +
             (10 * (n : ℝ) ^ 2) * ((1 : ℝ) / ((2 : ℝ) ^ j)) +
             ((n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / B) * ((1 : ℝ) / ((2 : ℝ) ^ j)) +
             (32 * (n : ℝ) * (1 + Real.log (q : ℝ))) * ((2 : ℝ) ^ j) +
             18 * (q : ℝ) * (n : ℝ) * (1 + Real.log (q : ℝ))) := Finset.sum_le_sum hPerJ
    _ = ((Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi)).card : ℝ) * (4 * (n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / ((q : ℝ) * B)) +
        (10 * (n : ℝ) ^ 2) * (∑ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi), (1 : ℝ) / ((2 : ℝ) ^ j)) +
        ((n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / B) * (∑ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi), (1 : ℝ) / ((2 : ℝ) ^ j)) +
        (32 * (n : ℝ) * (1 + Real.log (q : ℝ))) * (∑ j ∈ Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi), (2 : ℝ) ^ j) +
        ((Finset.Icc (Nat.log 2 R_lo) (Nat.log 2 R_hi)).card : ℝ) * (18 * (q : ℝ) * (n : ℝ) * (1 + Real.log (q : ℝ))) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ L_log * (4 * (n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / ((q : ℝ) * B)) +
        (10 * (n : ℝ) ^ 2) * (4 / (R_lo : ℝ)) +
        ((n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / B) * (4 / (R_lo : ℝ)) +
        (32 * (n : ℝ) * (1 + Real.log (q : ℝ))) * (2 * (R_hi : ℝ)) +
        L_log * (18 * (q : ℝ) * (n : ℝ) * (1 + Real.log (q : ℝ))) := by
        refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
        · exact mul_le_mul_of_nonneg_right hDyad.1 (by positivity)
        · exact mul_le_mul_of_nonneg_left hDyad.2.2 (by positivity)
        · exact mul_le_mul_of_nonneg_left hDyad.2.2 (by positivity)
        · exact mul_le_mul_of_nonneg_left hDyad.2.1 (by positivity)
        · exact mul_le_mul_of_nonneg_right hDyad.1 (by positivity)
    _ = _ := by ring

/-- **Estimate (d) Modulated Kernel Major-Arc Corollary (`dft2D_K_leMod_majorArc_le`)**. -/
theorem dft2D_K_leMod_majorArc_le {N n : ℕ} [NeZero N] (hn : 1 ≤ n) (hN : 4 * n ≤ N)
    {E_lo E_max : ℝ} (hElo : 1 ≤ E_lo) (hEloMax : E_lo + 1 ≤ E_max) (hEmaxN : E_max ≤ (n : ℝ))
    {φ : ℤ × ℤ → ℂ} (hφ : ∀ e, ‖φ e‖ ≤ 1)
    {ξ : ZMod N × ZMod N} {a₁ a₂ : ℤ} {q : ℕ} {β₁ β₂ : ℝ}
    (hq : 1 ≤ q) (hCop : Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) q = 1)
    (hd1 : distToInt ((ξ.1.val : ℝ) / (N : ℝ) - ((a₁ : ℝ) / (q : ℝ) + β₁ / (N : ℝ))) = 0)
    (hd2 : distToInt ((ξ.2.val : ℝ) / (N : ℝ) - ((a₂ : ℝ) / (q : ℝ) + β₂ / (N : ℝ))) = 0)
    (hNoWrap : 8 * (q : ℝ) * E_max * max 1 (max |β₁| |β₂|) ≤ (N : ℝ)) :
    let B := max 1 (max |β₁| |β₂|)
    let L_log := 1 + 2 * Real.log (2 * (n : ℝ))
    ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) ξ‖ ≤
      4 * (n : ℝ) * (N : ℝ) * L_log * (2 + Real.log (3 * B)) / ((q : ℝ) * B) +
      40 * (n : ℝ) ^ 2 / E_lo +
      4 * (n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / (E_lo * B) +
      (64 * (n : ℝ) * E_max + 18 * (q : ℝ) * (n : ℝ) * L_log) * (1 + Real.log (q : ℝ)) := by
  intro B L_log
  set R_lo : ℕ := max 1 (Nat.floor E_lo + 1)
  set R_hi : ℕ := min n (Nat.floor E_max)
  have hRlo1 : 1 ≤ R_lo := le_max_left _ _
  have hRloGe : E_lo ≤ (R_lo : ℝ) := by
    have h1 : E_lo < (Nat.floor E_lo : ℝ) + 1 := Nat.lt_floor_add_one E_lo
    have h2 : (Nat.floor E_lo + 1 : ℕ) ≤ R_lo := le_max_right _ _
    have h3 : (Nat.floor E_lo : ℝ) + 1 ≤ (R_lo : ℝ) := by exact_mod_cast h2
    linarith
  have hRhiLeE : (R_hi : ℝ) ≤ E_max :=
    le_trans (by exact_mod_cast Nat.min_le_right n (Nat.floor E_max)) (Nat.floor_le (by linarith))
  have hRhiLeN : (R_hi : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.min_le_left n (Nat.floor E_max)
  have hLoLeHi : R_lo ≤ R_hi := by
    have hFl1 : Nat.floor E_lo + 1 ≤ Nat.floor E_max := by
      have : (Nat.floor E_lo + 1 : ℝ) ≤ E_max := by linarith [Nat.floor_le (by linarith : 0 ≤ E_lo)]
      exact (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast this)
    have hFl2 : Nat.floor E_lo + 1 ≤ n := by
      have : (Nat.floor E_lo + 1 : ℝ) ≤ (n : ℝ) := by linarith [Nat.floor_le (by linarith : 0 ≤ E_lo)]
      exact_mod_cast this
    dsimp only [R_lo, R_hi]; omega
  have hNoWrapR : 8 * (q : ℝ) * (R_hi : ℝ) * B ≤ (N : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRhiLeE (by positivity)) (by dsimp [B]; positivity)) hNoWrap
  have hStep := le_trans (norm_dft2D_K_leMod_le_raySum hn hN (by linarith) hφ ξ)
    (raySumK_majorArc_le hn hN hRlo1 hLoLeHi hq hCop hd1 hd2 hNoWrapR)
  have hLogLe : 1 + 2 * Real.log (2 * (R_hi : ℝ)) ≤ L_log := by
    dsimp only [L_log]
    have hRhiPos : (0 : ℝ) < 2 * (R_hi : ℝ) := by have : 1 ≤ R_hi := le_trans hRlo1 hLoLeHi; positivity
    linarith [Real.log_le_log hRhiPos (by linarith : 2 * (R_hi : ℝ) ≤ 2 * (n : ℝ))]
  have hBPos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hLog3B0 : 0 ≤ Real.log (3 * B) := Real.log_nonneg (by linarith [le_max_left (1 : ℝ) (max |β₁| |β₂|)])
  have hLogQ0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hq)
  refine le_trans hStep (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogLe (by positivity)) (by positivity)) (by positivity)
  · exact div_le_div_of_nonneg_left (by positivity) (by linarith) hRloGe
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hRloGe hBPos.le)
  · exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hRhiLeE (by positivity))
      (mul_le_mul_of_nonneg_left hLogLe (by positivity))) (by positivity)

/-- **Estimate (e) Modulated Kernel Minor-Arc Corollary (`dft2D_K_leMod_minorArc_le`)**. -/
theorem dft2D_K_leMod_minorArc_le {N n L₁ : ℕ} [NeZero N] (hn : 1 ≤ n) (hN : 4 * n ≤ N) (hL1 : 1 ≤ L₁)
    {E_lo E_max Q_arc : ℝ} (hElo : 1 ≤ E_lo) (hEloMax : E_lo + 1 ≤ E_max) (hEmaxN : E_max ≤ (n : ℝ))
    (hQ1 : 1 ≤ Q_arc) (hQN : Q_arc ≤ (N : ℝ)) (h4Q : 4 * Real.sqrt Q_arc ≤ (L₁ : ℝ))
    {φ : ℤ × ℤ → ℂ} (hφ : ∀ e, ‖φ e‖ ≤ 1)
    {ξ : ZMod N × ZMod N} (hMin : ξ ∉ majorArcs2D N Q_arc) :
    let L_log := 1 + 2 * Real.log (2 * (n : ℝ))
    let L_N := 1 + Real.log (2 * (N : ℝ) / Q_arc)
    ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) ξ‖ ≤
      (125 * (n : ℝ) ^ 2 * L_log / Real.sqrt Q_arc +
       100 * (n : ℝ) ^ 2 / E_lo +
       50 * (n : ℝ) * E_max * (1 + Real.log (L₁ : ℝ)) +
       5 * (n : ℝ) * (L₁ : ℝ) * (1 + Real.log (L₁ : ℝ)) * L_log) +
      (200 * (n : ℝ) ^ 2 * L_log * (Real.sqrt Q_arc / (L₁ : ℝ)) +
       160 * (n : ℝ) ^ 2 * Q_arc * (Real.sqrt Q_arc / (L₁ : ℝ)) / E_lo +
       200 * (n : ℝ) * E_max * L_N +
       20 * (n : ℝ) * Q_arc * L_log * L_N +
       80 * (n : ℝ) ^ 2 * Q_arc / E_lo +
       10 * (n : ℝ) * (N : ℝ) * L_log * L_N / Q_arc) := by
  intro L_log L_N
  set R_lo : ℕ := max 1 (Nat.floor E_lo + 1)
  set R_hi : ℕ := min n (Nat.floor E_max)
  have hRlo1 : 1 ≤ R_lo := le_max_left _ _
  have hRloGe : E_lo ≤ (R_lo : ℝ) := by
    have h1 : E_lo < (Nat.floor E_lo : ℝ) + 1 := Nat.lt_floor_add_one E_lo
    have h2 : (Nat.floor E_lo : ℝ) + 1 ≤ (R_lo : ℝ) := by exact_mod_cast le_max_right 1 (Nat.floor E_lo + 1)
    linarith
  have hRhiLeE : (R_hi : ℝ) ≤ E_max :=
    le_trans (by exact_mod_cast Nat.min_le_right n (Nat.floor E_max)) (Nat.floor_le (by linarith))
  have hRhiLeN : (R_hi : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.min_le_left n (Nat.floor E_max)
  have hLoLeHi : R_lo ≤ R_hi := by
    have hFl1 : Nat.floor E_lo + 1 ≤ Nat.floor E_max := by
      have : (Nat.floor E_lo + 1 : ℝ) ≤ E_max := by linarith [Nat.floor_le (by linarith : 0 ≤ E_lo)]
      exact (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast this)
    have hFl2 : Nat.floor E_lo + 1 ≤ n := by
      have : (Nat.floor E_lo + 1 : ℝ) ≤ (n : ℝ) := by linarith [Nat.floor_le (by linarith : 0 ≤ E_lo)]
      exact_mod_cast this
    dsimp only [R_lo, R_hi]; omega
  have hStep := le_trans (norm_dft2D_K_leMod_le_raySum hn hN (by linarith) hφ ξ)
    (raySumK_minorArc_le hn hRlo1 hLoLeHi hL1 hQ1 hQN h4Q hMin)
  have hLogLe : 1 + 2 * Real.log (2 * (R_hi : ℝ)) ≤ L_log := by
    dsimp only [L_log]
    have hRhiPos : (0 : ℝ) < 2 * (R_hi : ℝ) := by have : 1 ≤ R_hi := le_trans hRlo1 hLoLeHi; positivity
    linarith [Real.log_le_log hRhiPos (by linarith : 2 * (R_hi : ℝ) ≤ 2 * (n : ℝ))]
  have hLogL0 : 0 ≤ Real.log (L₁ : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hL1)
  have hLogN0 : 0 ≤ Real.log (2 * (N : ℝ) / Q_arc) := Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
  have hLNNN : 0 ≤ L_N := by dsimp [L_N]; linarith
  refine le_trans hStep (add_le_add ?_ ?_)
  · refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLogLe (by positivity)) (Real.sqrt_nonneg _)
    · exact div_le_div_of_nonneg_left (by positivity) (by linarith) hRloGe
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRhiLeE (by positivity)) (by positivity)
    · exact mul_le_mul_of_nonneg_left hLogLe (by positivity)
  · refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogLe (by positivity)) (by positivity)
    · exact div_le_div_of_nonneg_left (by positivity) (by linarith) hRloGe
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRhiLeE (by positivity)) hLNNN
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogLe (by positivity)) hLNNN
    · exact div_le_div_of_nonneg_left (by positivity) (by linarith) hRloGe
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogLe (by positivity)) hLNNN) (by linarith)

/-! ### 3. Master Closure for Lemma 3.8(i) (`k ≥ 4`) and Lemma 3.8(ii) (`9`-Block Mod-`D₀` Smoothness) -/

private lemma exists_N_log_pow_le_rpow {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (p : ℕ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ n ≥ N₀, C * (1 + Real.log (n : ℝ)) ^ p ≤ (n : ℝ) ^ α := by
  set m : ℕ := max 1 p
  have hm1 : 1 ≤ m := le_max_left 1 p
  set β : ℝ := α / (2 * (m : ℝ))
  have hβPos : 0 < β := div_pos hα (by positivity)
  set A : ℝ := C * (1 + 1 / β) ^ p + 1
  have hA1 : 1 ≤ A := by dsimp [A]; linarith [show 0 ≤ C * (1 + 1 / β) ^ p by positivity]
  set N₀ : ℕ := max 3 (Nat.ceil (A ^ (2 / α)) + 1)
  refine ⟨N₀, le_max_left _ _, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hLogLe : Real.log (n : ℝ) ≤ (1 / β) * (n : ℝ) ^ β := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnPos β)
    rw [Real.log_rpow hnPos] at h1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hβPos]; linarith
  have h1Log : 1 + Real.log (n : ℝ) ≤ (1 + 1 / β) * (n : ℝ) ^ β := by
    have hGe1 : (1 : ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1 hβPos.le
    linarith
  have hPow : (1 + Real.log (n : ℝ)) ^ p ≤ (1 + 1 / β) ^ p * (n : ℝ) ^ (α / 2) := by
    have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    calc (1 + Real.log (n : ℝ)) ^ p
        ≤ ((1 + 1 / β) * (n : ℝ) ^ β) ^ p := pow_le_pow_left₀ (by linarith) h1Log p
      _ = (1 + 1 / β) ^ p * (n : ℝ) ^ (β * (p : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ β) p, ← Real.rpow_mul hnPos.le]
      _ ≤ (1 + 1 / β) ^ p * (n : ℝ) ^ (α / 2) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 ?_) (by positivity)
          have hpLe : (p : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 p
          have h1 : β * (p : ℝ) ≤ β * (m : ℝ) := mul_le_mul_of_nonneg_left hpLe hβPos.le
          have h2 : β * (m : ℝ) = α / 2 := by dsimp [β]; field_simp [(Nat.cast_pos.mpr hm1).ne']
          linarith
  have hALe : A ≤ (n : ℝ) ^ (α / 2) := by
    have hCeil : A ^ (2 / α) ≤ (n : ℝ) := by
      have h1 : Nat.ceil (A ^ (2 / α)) ≤ n := by have := le_trans (le_max_right 3 _) hn; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    calc A = (A ^ (2 / α)) ^ (α / 2) := by
          rw [← Real.rpow_mul (by linarith), show (2 / α) * (α / 2) = 1 by field_simp [hα.ne'], Real.rpow_one]
      _ ≤ (n : ℝ) ^ (α / 2) := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hCeil (by positivity)
  calc C * (1 + Real.log (n : ℝ)) ^ p
      ≤ C * ((1 + 1 / β) ^ p * (n : ℝ) ^ (α / 2)) := mul_le_mul_of_nonneg_left hPow hC
    _ = (C * (1 + 1 / β) ^ p) * (n : ℝ) ^ (α / 2) := by ring
    _ ≤ A * (n : ℝ) ^ (α / 2) := mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (Real.rpow_nonneg hnPos.le _)
    _ ≤ (n : ℝ) ^ (α / 2) * (n : ℝ) ^ (α / 2) := mul_le_mul_of_nonneg_right hALe (Real.rpow_nonneg hnPos.le _)
    _ = (n : ℝ) ^ α := by rw [← Real.rpow_add hnPos, add_halves]

private lemma divisors_mul_card_le_loc (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hSub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro d hd
    have hdDvd : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    let g := Nat.gcd d a
    have hgPos : 0 < g := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
    have hCop : Nat.Coprime (d / g) (a / g) := Nat.coprime_div_gcd_div_gcd hgPos
    have hDvdMul : d / g ∣ (a / g) * b := by
      rcases hdDvd with ⟨q, hq⟩; refine ⟨q, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hgPos
      calc g * ((a / g) * b) = (g * (a / g)) * b := by ring
        _ = a * b := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)]
        _ = d * q := hq
        _ = (g * (d / g)) * q := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)]
        _ = g * ((d / g) * q) := by ring
    exact Finset.mem_image.mpr ⟨(g, d / g), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha⟩, Nat.mem_divisors.mpr ⟨hCop.dvd_of_dvd_mul_left hDvdMul, hb⟩⟩,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)⟩
  calc (a * b).divisors.card ≤ ((a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2)).card := Finset.card_le_card hSub
    _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _

private lemma exists_N_tauMax_le_rpow_loc {δ : ℝ} (hδ : 0 < δ) :
    ∃ N_tau : ℕ, 1 ≤ N_tau ∧ ∀ N ≥ N_tau, (tauMax N : ℝ) ≤ (N : ℝ) ^ δ := by
  have hConst : ∀ {η : ℝ}, 0 < η → ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ η := by
    intro η hη
    let B : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / η)) + 2
    let c : ℝ := min 1 (η * Real.log 2)
    have hcPos : 0 < c := lt_min zero_lt_one (mul_pos hη (Real.log_pos (by norm_num)))
    let A : ℝ := 1 / c
    have hA1 : 1 ≤ A := (one_le_div hcPos).mpr (min_le_left _ _)
    have hStrong : ∀ m : ℕ, 1 ≤ m →
        (m.divisors.card : ℝ) ≤ (∏ _q ∈ (Finset.range B).filter (fun q => q.Prime ∧ q ∣ m), A) * (m : ℝ) ^ η := by
      intro m; induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm1
        by_cases hmEq1 : m = 1
        · subst hmEq1; simp; exact one_le_pow₀ hA1
        · have hmGt1 : 1 < m := by omega
          let p := m.minFac
          have hp : p.Prime := Nat.minFac_prime (by omega)
          let e := m.factorization p
          have he1 : 1 ≤ e := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd m)
          have hpeDvd : p ^ e ∣ m := Nat.ordProj_dvd m p
          let r := m / p ^ e
          have hEq : m = p ^ e * r := (Nat.mul_div_cancel' hpeDvd).symm
          have hr1 : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd (by omega) hpeDvd) (pow_pos hp.pos e)
          have hrLt : r < m := by have : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega); nlinarith
          have hNotDvd : ¬ p ∣ r := fun ⟨q, hq⟩ => by
            have hD1 : p ^ (e + 1) ∣ m := ⟨q, by rw [hEq, hq, pow_succ]; ring⟩
            have hLe := (hp.pow_dvd_iff_le_factorization (by omega)).mp hD1; omega
          have hPP : (p ^ e).divisors.card ≤ e + 1 := by
            have hSub : (p ^ e).divisors ⊆ (Finset.range (e + 1)).image (fun k => p ^ k) := fun d hd => by
              rcases (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hd).1 with ⟨k, hke, rfl⟩
              exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hke), rfl⟩
            exact le_trans (Finset.card_le_card hSub) (le_trans Finset.card_image_le (by rw [Finset.card_range]))
          have hMulCard : (m.divisors.card : ℝ) ≤ ((e + 1 : ℕ) : ℝ) * (r.divisors.card : ℝ) := by
            rw [hEq]; exact_mod_cast le_trans (divisors_mul_card_le_loc (p ^ e) r) (Nat.mul_le_mul_right _ hPP)
          have hRpowMul : (m : ℝ) ^ η = ((p ^ e : ℕ) : ℝ) ^ η * (r : ℝ) ^ η := by
            rw [hEq, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          have hPowEq : ((p ^ e : ℕ) : ℝ) ^ η = ((p : ℝ) ^ η) ^ e := by
            rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (Nat.cast_nonneg p),
                mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
          let S_r := (Finset.range B).filter (fun q => q.Prime ∧ q ∣ r)
          let S_m := (Finset.range B).filter (fun q => q.Prime ∧ q ∣ m)
          have hSubS : S_r ⊆ S_m := fun q hq => by
            rcases Finset.mem_filter.mp hq with ⟨hR, hqP, hqDvd⟩
            exact Finset.mem_filter.mpr ⟨hR, hqP, hEq ▸ dvd_mul_of_dvd_right hqDvd _⟩
          have hIH := ih r hrLt hr1
          by_cases hpB : p < B
          · have hSmall : ((e + 1 : ℕ) : ℝ) ≤ A * ((p ^ e : ℕ) : ℝ) ^ η := by
              rw [hPowEq]
              have hBase : Real.exp c ≤ (p : ℝ) ^ η :=
                le_trans (Real.exp_le_exp.mpr (min_le_right _ _))
                  (by rw [show Real.exp (η * Real.log 2) = (2 : ℝ) ^ η by rw [Real.rpow_def_of_pos (by norm_num), mul_comm]]
                      exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) hη.le)
              have h2P : Real.exp ((e : ℝ) * c) ≤ ((p : ℝ) ^ η) ^ e := by
                rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le hBase e
              have hLin : c * ((e + 1 : ℕ) : ℝ) ≤ Real.exp ((e : ℝ) * c) := by
                have := Real.add_one_le_exp ((e : ℝ) * c); have := min_le_left (1 : ℝ) (η * Real.log 2)
                push_cast; nlinarith
              have hDiv : ((e + 1 : ℕ) : ℝ) ≤ A * Real.exp ((e : ℝ) * c) := by
                dsimp [A]; rw [one_div, inv_mul_eq_div, le_div_iff₀ hcPos]; linarith
              exact le_trans hDiv (mul_le_mul_of_nonneg_left h2P (by positivity))
            have hpInM : p ∈ S_m := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpB, hp, hEq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _⟩
            have hpNotR : p ∉ S_r := fun h => hNotDvd (Finset.mem_filter.mp h).2.2
            have hProdLe : A * (∏ _q ∈ S_r, A) ≤ ∏ _q ∈ S_m, A := by
              rw [Finset.prod_const, Finset.prod_const, ← pow_succ']
              have h1 := Finset.card_le_card (Finset.insert_subset hpInM hSubS)
              rw [Finset.card_insert_of_notMem hpNotR] at h1
              exact pow_le_pow_right₀ hA1 h1
            calc (m.divisors.card : ℝ) ≤ ((e + 1 : ℕ) : ℝ) * (r.divisors.card : ℝ) := hMulCard
              _ ≤ (A * ((p ^ e : ℕ) : ℝ) ^ η) * ((∏ _q ∈ S_r, A) * (r : ℝ) ^ η) := mul_le_mul hSmall hIH (Nat.cast_nonneg _) (by positivity)
              _ = (A * (∏ _q ∈ S_r, A)) * (((p ^ e : ℕ) : ℝ) ^ η * (r : ℝ) ^ η) := by ring
              _ ≤ (∏ _q ∈ S_m, A) * (m : ℝ) ^ η := by rw [← hRpowMul]; exact mul_le_mul_of_nonneg_right hProdLe (by positivity)
          · have hBp : B ≤ p := Nat.le_of_not_lt hpB
            have hLarge : ((e + 1 : ℕ) : ℝ) ≤ ((p ^ e : ℕ) : ℝ) ^ η := by
              rw [hPowEq]
              have h2Le : (2 : ℝ) ≤ (p : ℝ) ^ η := by
                have hBase : (2 : ℝ) ^ (1 / η) ≤ (p : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (by dsimp [B] at hBp; omega : Nat.ceil ((2 : ℝ) ^ (1 / η)) ≤ p))
                calc (2 : ℝ) = ((2 : ℝ) ^ (1 / η)) ^ η := by rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη.ne', Real.rpow_one]
                  _ ≤ (p : ℝ) ^ η := Real.rpow_le_rpow (by positivity) hBase hη.le
              have hSucc : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by
                induction e with
                | zero => norm_num
                | succ k ihk => rw [pow_succ]; push_cast at ihk ⊢; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
              exact le_trans hSucc (pow_le_pow_left₀ (by norm_num) h2Le e)
            have hProdLe : (∏ _q ∈ S_r, A) ≤ ∏ _q ∈ S_m, A := by
              rw [Finset.prod_const, Finset.prod_const]; exact pow_le_pow_right₀ hA1 (Finset.card_le_card hSubS)
            calc (m.divisors.card : ℝ) ≤ ((e + 1 : ℕ) : ℝ) * (r.divisors.card : ℝ) := hMulCard
              _ ≤ (((p ^ e : ℕ) : ℝ) ^ η) * ((∏ _q ∈ S_r, A) * (r : ℝ) ^ η) := mul_le_mul hLarge hIH (Nat.cast_nonneg _) (by positivity)
              _ = (∏ _q ∈ S_r, A) * (((p ^ e : ℕ) : ℝ) ^ η * (r : ℝ) ^ η) := by ring
              _ ≤ (∏ _q ∈ S_m, A) * (m : ℝ) ^ η := by rw [← hRpowMul]; exact mul_le_mul_of_nonneg_right hProdLe (by positivity)
    refine ⟨A ^ B, one_le_pow₀ hA1, fun m hm1 => le_trans (hStrong m hm1) (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hA1 (le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range]))
  obtain ⟨C, hC1, hC⟩ := hConst (half_pos hδ)
  let N_tau : ℕ := max 1 (Nat.ceil (C ^ (2 / δ)) + 1)
  refine ⟨N_tau, le_max_left _ _, fun N hNGe => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hNGe
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hCLe : C ≤ (N : ℝ) ^ (δ / 2) := by
    have hBase : C ^ (2 / δ) ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (by have := le_trans (le_max_right 1 _) hNGe; omega : Nat.ceil (C ^ (2 / δ)) ≤ N))
    calc C = (C ^ (2 / δ)) ^ (δ / 2) := by rw [← Real.rpow_mul (by linarith), show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'], Real.rpow_one]
      _ ≤ (N : ℝ) ^ (δ / 2) := Real.rpow_le_rpow (by positivity) hBase (by positivity)
  unfold tauMax
  obtain ⟨m, hmMem, hmEq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 N) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩⟩ (fun k => k.divisors.card)
  rw [hmEq]; rcases Finset.mem_Icc.mp hmMem with ⟨hm1, hmN⟩
  calc (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ (δ / 2) := hC m hm1
    _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2) :=
        mul_le_mul hCLe (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmN) (by positivity)) (by positivity) (by positivity)
    _ = (N : ℝ) ^ δ := by rw [← Real.rpow_add hNPos, add_halves]

private lemma sum_inv_sq_tail_le (P M : ℕ) (hP : 2 ≤ P) :
    ∑ r ∈ Finset.Icc P M, (1 : ℝ) / ((r : ℝ) ^ 2) ≤ 2 / (P : ℝ) := by
  have hStrong : ∀ k : ℕ, ∑ r ∈ Finset.Icc P (P + k), (1 : ℝ) / ((r : ℝ) ^ 2) ≤
      1 / ((P - 1 : ℕ) : ℝ) - 1 / ((P + k : ℕ) : ℝ) := by
    intro k; induction k with
    | zero =>
      simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
      have hP1 : (0 : ℝ) < ((P - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_sub_div _ _ hP1.ne' hP0.ne', div_le_div_iff₀ (sq_pos_of_pos hP0) (mul_pos hP1 hP0)]
      have hSub : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
      rw [hSub]; nlinarith
    | succ d ih =>
      have hIns : Finset.Icc P (P + (d + 1)) = insert (P + (d + 1)) (Finset.Icc P (P + d)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIns, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have h1 : (0 : ℝ) < ((P + d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 : (0 : ℝ) < ((P + (d + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hStep : (1 : ℝ) / (((P + (d + 1) : ℕ) : ℝ) ^ 2) ≤ 1 / ((P + d : ℕ) : ℝ) - 1 / ((P + (d + 1) : ℕ) : ℝ) := by
        rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
        push_cast; nlinarith
      linarith
  by_cases hLe : P ≤ M
  · have hEq : P + (M - P) = M := by omega
    have h1 := hStrong (M - P); rw [hEq] at h1
    have hP2 : (P : ℝ) ≤ 2 * ((P - 1 : ℕ) : ℝ) := by
      have : P ≤ 2 * (P - 1) := by omega
      exact_mod_cast this
    have hHalf : 1 / ((P - 1 : ℕ) : ℝ) ≤ 2 / (P : ℝ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))]; linarith
    linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  · rw [Finset.Icc_eq_empty hLe, Finset.sum_empty]; positivity

private lemma pow_four_add_le {x₁ x₂ x₃ x₄ : ℝ}
    (h1 : 0 ≤ x₁) (h2 : 0 ≤ x₂) (h3 : 0 ≤ x₃) (h4 : 0 ≤ x₄) (k : ℕ) :
    (x₁ + x₂ + x₃ + x₄) ^ k ≤ (4 : ℝ) ^ k * (x₁ ^ k + x₂ ^ k + x₃ ^ k + x₄ ^ k) := by
  set M := max (max x₁ x₂) (max x₃ x₄)
  have hM0 : 0 ≤ M := le_trans h1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hSumLe : x₁ + x₂ + x₃ + x₄ ≤ 4 * M := by
    have := le_trans (le_max_left x₁ x₂) (le_max_left (max x₁ x₂) (max x₃ x₄))
    have := le_trans (le_max_right x₁ x₂) (le_max_left (max x₁ x₂) (max x₃ x₄))
    have := le_trans (le_max_left x₃ x₄) (le_max_right (max x₁ x₂) (max x₃ x₄))
    have := le_trans (le_max_right x₃ x₄) (le_max_right (max x₁ x₂) (max x₃ x₄))
    linarith
  have hMPow : M ^ k ≤ x₁ ^ k + x₂ ^ k + x₃ ^ k + x₄ ^ k := by
    dsimp only [M]
    rcases max_cases (max x₁ x₂) (max x₃ x₄) with ⟨hA, _⟩ | ⟨hA, _⟩
    · rw [hA]; rcases max_cases x₁ x₂ with ⟨hB, _⟩ | ⟨hB, _⟩ <;> rw [hB] <;>
        linarith [pow_nonneg h1 k, pow_nonneg h2 k, pow_nonneg h3 k, pow_nonneg h4 k]
    · rw [hA]; rcases max_cases x₃ x₄ with ⟨hB, _⟩ | ⟨hB, _⟩ <;> rw [hB] <;>
        linarith [pow_nonneg h1 k, pow_nonneg h2 k, pow_nonneg h3 k, pow_nonneg h4 k]
  calc (x₁ + x₂ + x₃ + x₄) ^ k ≤ (4 * M) ^ k := pow_le_pow_left₀ (by linarith) hSumLe k
    _ = (4 : ℝ) ^ k * M ^ k := mul_pow _ _ _
    _ ≤ (4 : ℝ) ^ k * (x₁ ^ k + x₂ ^ k + x₃ ^ k + x₄ ^ k) := mul_le_mul_of_nonneg_left hMPow (by positivity)

private lemma prod_fin_le_sum_pow {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∏ i : Fin k, f i ≤ ∑ i : Fin k, (f i) ^ k := by
  have hNE : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, hi₀, hMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k)) f hNE
  have hProd : ∀ s : Finset (Fin k), ∏ i ∈ s, f i ≤ (f i₀) ^ s.card := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hMax a (Finset.mem_univ a)) ih (Finset.prod_nonneg fun i _ => hf i) (hf i₀)
  calc ∏ i : Fin k, f i ≤ (f i₀) ^ (Finset.univ : Finset (Fin k)).card := hProd Finset.univ
    _ = (f i₀) ^ k := by rw [Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ i : Fin k, (f i) ^ k := Finset.single_le_sum (f := fun i => (f i) ^ k) (fun i _ => pow_nonneg (hf i) k) hi₀

/-! #### Two-Parameter Major Arcs, Mod-`D₀` Character Equicontinuity & Major-Arc Power Sums -/

/-- Two-parameter reduced 2D major arc predicate (`1 ≤ q ≤ Q_q`, `|β₁|, |β₂| ≤ Q_b`). -/
def IsMajorArc2DParam (N : ℕ) (Q_q Q_b : ℝ) (ξ : ZMod N × ZMod N) : Prop :=
  ∃ (a₁ a₂ : ℤ) (q : ℕ) (β₁ β₂ : ℝ),
    1 ≤ q ∧ (q : ℝ) ≤ Q_q ∧
    Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) q = 1 ∧
    |β₁| ≤ Q_b ∧ |β₂| ≤ Q_b ∧
    distToInt ((ξ.1.val : ℝ) / (N : ℝ) - ((a₁ : ℝ) / (q : ℝ) + β₁ / (N : ℝ))) = 0 ∧
    distToInt ((ξ.2.val : ℝ) / (N : ℝ) - ((a₂ : ℝ) / (q : ℝ) + β₂ / (N : ℝ))) = 0

noncomputable def majorArcs2DParam (N : ℕ) [NeZero N] (Q_q Q_b : ℝ) : Finset (ZMod N × ZMod N) :=
  Finset.univ.filter (IsMajorArc2DParam N Q_q Q_b)

/-- Low-frequency major arcs `M_low(P₀) = {1 ≤ q ≤ P₀, |β₁|, |β₂| ≤ P₀²}`. -/
noncomputable def majorArcs2DLow (N : ℕ) [NeZero N] (P₀ : ℕ) : Finset (ZMod N × ZMod N) :=
  majorArcs2DParam N (P₀ : ℝ) ((P₀ : ℝ) ^ 2)

/-- Explicit residue modulus `D₀(P₀) = lcm(1, 2, ..., P₀)`. -/
def D0OfP0 (P₀ : ℕ) : ℕ :=
  (Finset.Icc 1 P₀).lcm id

lemma D0OfP0_pos (P₀ : ℕ) : 1 ≤ D0OfP0 P₀ := by
  unfold D0OfP0
  have hNe : (Finset.Icc 1 P₀).lcm id ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    intro x hx; simp only [id]; have := (Finset.mem_Icc.mp hx).1; omega
  omega

lemma dvd_D0OfP0 {P₀ q : ℕ} (hq1 : 1 ≤ q) (hqP : q ≤ P₀) : q ∣ D0OfP0 P₀ :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hq1, hqP⟩)

/-- **Mod-`D₀` Character Equicontinuity on `M_low(P₀)`**:
    When `z ≡ z' (mod D₀(P₀))` and `|z.i - z'.i| ≤ H`, every `ξ ∈ M_low(P₀)` satisfies
    `‖χ_ξ(z) - χ_ξ(z')‖ ≤ 4 * π * P₀² * H / N`! -/
theorem norm_chi2D_sub_le_on_majorArcs2DLow {N P₀ : ℕ} [NeZero N]
    {ξ : ZMod N × ZMod N} (hLow : ξ ∈ majorArcs2DLow N P₀)
    {z z' : ℤ × ℤ} {H : ℝ} (_hH : 0 ≤ H)
    (hMod1 : (D0OfP0 P₀ : ℤ) ∣ z.1 - z'.1) (hMod2 : (D0OfP0 P₀ : ℤ) ∣ z.2 - z'.2)
    (hDist1 : |((z.1 - z'.1 : ℤ) : ℝ)| ≤ H) (hDist2 : |((z.2 - z'.2 : ℤ) : ℝ)| ≤ H) :
    ‖chi2D N ξ (toTorus N z) - chi2D N ξ (toTorus N z')‖ ≤
      4 * Real.pi * (P₀ : ℝ) ^ 2 * H / (N : ℝ) := by
  rcases (Finset.mem_filter.mp hLow).2 with ⟨a₁, a₂, q, β₁, β₂, hq1, hqP, _, hβ1, hβ2, hd1, hd2⟩
  have hqPnat : q ≤ P₀ := by exact_mod_cast hqP
  have hqDvd : (q : ℤ) ∣ (D0OfP0 P₀ : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_D0OfP0 hq1 hqPnat)
  rcases dvd_trans hqDvd hMod1 with ⟨t₁, ht₁⟩
  rcases dvd_trans hqDvd hMod2 with ⟨t₂, ht₂⟩
  obtain ⟨k₁, hk₁⟩ := (distToInt_eq_zero_iff _).mp hd1
  obtain ⟨k₂, hk₂⟩ := (distToInt_eq_zero_iff _).mp hd2
  set Δ : ℤ × ℤ := (z.1 - z'.1, z.2 - z'.2)
  have hFact : chi2D N ξ (toTorus N z) - chi2D N ξ (toTorus N z') =
      chi2D N ξ (toTorus N z') * (chi2D N ξ (toTorus N Δ) - 1) := by
    have hAdd : toTorus N z = toTorus N z' + toTorus N Δ := by
      rw [← toTorus_add]; congr 1; dsimp [Δ]; ext <;> ring
    rw [hAdd, chi2D_add_right]; ring
  rw [hFact, norm_mul, norm_chi2D, one_mul]
  have hChiDelta : chi2D N ξ (toTorus N Δ) =
      Complex.exp ((2 * Real.pi * ((β₁ * (Δ.1 : ℝ) + β₂ * (Δ.2 : ℝ)) / (N : ℝ)) : ℝ) * Complex.I) := by
    have hNeg := chi2D_neg_toTorus_eq_exp ξ (-Δ.1, -Δ.2)
    have hNegEq : -(toTorus N (-Δ.1, -Δ.2)) = toTorus N Δ := by
      unfold toTorus; ext <;> simp
    rw [hNegEq] at hNeg; rw [hNeg]
    have hqNe : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq1).ne'
    have h1 : (ξ.1.val : ℝ) / (N : ℝ) = (a₁ : ℝ) / (q : ℝ) + β₁ / (N : ℝ) + (k₁ : ℝ) := by linarith
    have h2 : (ξ.2.val : ℝ) / (N : ℝ) = (a₂ : ℝ) / (q : ℝ) + β₂ / (N : ℝ) + (k₂ : ℝ) := by linarith
    have hd1R : (Δ.1 : ℝ) = (q : ℝ) * (t₁ : ℝ) := by dsimp [Δ]; exact_mod_cast ht₁
    have hd2R : (Δ.2 : ℝ) = (q : ℝ) * (t₂ : ℝ) := by dsimp [Δ]; exact_mod_cast ht₂
    have hArg : -(((ξ.1.val : ℝ) / (N : ℝ)) * ((-Δ.1 : ℤ) : ℝ) + ((ξ.2.val : ℝ) / (N : ℝ)) * ((-Δ.2 : ℤ) : ℝ)) =
        (β₁ * (Δ.1 : ℝ) + β₂ * (Δ.2 : ℝ)) / (N : ℝ) +
        ((a₁ * t₁ + a₂ * t₂ + k₁ * Δ.1 + k₂ * Δ.2 : ℤ) : ℝ) := by
      rw [h1, h2]; push_cast
      have hq1 : (a₁ : ℝ) / (q : ℝ) * (Δ.1 : ℝ) = (a₁ : ℝ) * (t₁ : ℝ) := by rw [hd1R]; field_simp [hqNe]
      have hq2 : (a₂ : ℝ) / (q : ℝ) * (Δ.2 : ℝ) = (a₂ : ℝ) * (t₂ : ℝ) := by rw [hd2R]; field_simp [hqNe]
      linarith [show -(((a₁ : ℝ) / (q : ℝ) + β₁ / (N : ℝ) + (k₁ : ℝ)) * -(Δ.1 : ℝ) +
          ((a₂ : ℝ) / (q : ℝ) + β₂ / (N : ℝ) + (k₂ : ℝ)) * -(Δ.2 : ℝ)) =
          (a₁ : ℝ) / (q : ℝ) * (Δ.1 : ℝ) + (a₂ : ℝ) / (q : ℝ) * (Δ.2 : ℝ) +
          (β₁ * (Δ.1 : ℝ) + β₂ * (Δ.2 : ℝ)) / (N : ℝ) + (k₁ : ℝ) * (Δ.1 : ℝ) + (k₂ : ℝ) * (Δ.2 : ℝ) by ring]
    rw [hArg]
    have hExpSplit : ((2 * Real.pi * ((β₁ * (Δ.1 : ℝ) + β₂ * (Δ.2 : ℝ)) / (N : ℝ) +
          ((a₁ * t₁ + a₂ * t₂ + k₁ * Δ.1 + k₂ * Δ.2 : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * ((β₁ * (Δ.1 : ℝ) + β₂ * (Δ.2 : ℝ)) / (N : ℝ)) : ℝ) : ℂ) * Complex.I +
        ((a₁ * t₁ + a₂ * t₂ + k₁ * Δ.1 + k₂ * Δ.2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hExpSplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hChiDelta]
  set θ : ℝ := 2 * Real.pi * ((β₁ * (Δ.1 : ℝ) + β₂ * (Δ.2 : ℝ)) / (N : ℝ))
  have hExpSub : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
    have hFac : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) - Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I)) := by
      symm; rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : (((θ / 2 : ℝ) : ℂ) * Complex.I) + (((θ / 2 : ℝ) : ℂ) * Complex.I) = (θ : ℂ) * Complex.I := by push_cast; ring
      have h2 : (((θ / 2 : ℝ) : ℂ) * Complex.I) + (((-(θ / 2) : ℝ) : ℂ) * Complex.I) = 0 := by push_cast; ring
      rw [h1, h2, Complex.exp_zero]
    rw [hFac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hSin : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) - Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]; push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
    rw [hSin, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hS := Real.abs_sin_le_abs (x := θ / 2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hS; linarith
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hθLe : |θ| ≤ 4 * Real.pi * (P₀ : ℝ) ^ 2 * H / (N : ℝ) := by
    dsimp only [θ]
    rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos), abs_div, abs_of_pos hNPos]
    have hNum : |β₁ * (Δ.1 : ℝ) + β₂ * (Δ.2 : ℝ)| ≤ 2 * (P₀ : ℝ) ^ 2 * H := by
      calc |β₁ * (Δ.1 : ℝ) + β₂ * (Δ.2 : ℝ)| ≤ |β₁| * |(Δ.1 : ℝ)| + |β₂| * |(Δ.2 : ℝ)| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ (P₀ : ℝ) ^ 2 * H + (P₀ : ℝ) ^ 2 * H :=
            add_le_add (mul_le_mul hβ1 hDist1 (abs_nonneg _) (sq_nonneg _)) (mul_le_mul hβ2 hDist2 (abs_nonneg _) (sq_nonneg _))
        _ = 2 * (P₀ : ℝ) ^ 2 * H := by ring
    calc 2 * Real.pi * (|β₁ * (Δ.1 : ℝ) + β₂ * (Δ.2 : ℝ)| / (N : ℝ))
        ≤ 2 * Real.pi * (2 * (P₀ : ℝ) ^ 2 * H / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hNum hNPos.le) (by positivity)
      _ = 4 * Real.pi * (P₀ : ℝ) ^ 2 * H / (N : ℝ) := by ring
  exact le_trans hExpSub hθLe

set_option maxHeartbeats 500000 in
/-- **Major-Arc Power Sum & Tail Sum (`sum_majorArcParam_psi_pow_le`)**:
    For ANY `Q_q, Q_b ≥ 1`, ANY `m ≥ 5`, and ANY nonnegative profile `f : ZMod N × ZMod N → ℝ`
    bounded on `M(Q_q, Q_b)` by `((2 + ln(3 * B)) / (q * B))^m` (for EVERY valid reduced witness),
    proves:
    1. Cardinality: `(majorArcs2DParam N Q_q Q_b).card ≤ (Nat.floor Q_q)^3 * (2 * (Nat.ceil Q_b + 1) + 1)^2`;
    2. Total sum: `∑ ξ ∈ majorArcs2DParam N Q_q Q_b, f ξ ≤ 50 * (40 : ℝ)^m`;
    3. Tail sum outside `M_low(P)` (`2 ≤ P`):
       `∑ ξ ∈ (majorArcs2DParam N Q_q Q_b) \ (majorArcs2DLow N P), f ξ ≤ 100 * (40 : ℝ)^m / (P : ℝ)`! -/
theorem sum_majorArcParam_psi_pow_le {N m : ℕ} [NeZero N] (hm : 5 ≤ m)
    {Q_q Q_b : ℝ} (hQq : 1 ≤ Q_q) (_hQb : 1 ≤ Q_b)
    (f : ZMod N × ZMod N → ℝ) (_hf0 : ∀ ξ, 0 ≤ f ξ)
    (hfBd : ∀ ξ (a₁ a₂ : ℤ) (q : ℕ) (β₁ β₂ : ℝ),
      1 ≤ q → (q : ℝ) ≤ Q_q → Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) q = 1 →
      |β₁| ≤ Q_b → |β₂| ≤ Q_b →
      distToInt ((ξ.1.val : ℝ) / (N : ℝ) - ((a₁ : ℝ) / (q : ℝ) + β₁ / (N : ℝ))) = 0 →
      distToInt ((ξ.2.val : ℝ) / (N : ℝ) - ((a₂ : ℝ) / (q : ℝ) + β₂ / (N : ℝ))) = 0 →
      f ξ ≤ ((2 + Real.log (3 * max 1 (max |β₁| |β₂|))) / ((q : ℝ) * max 1 (max |β₁| |β₂|))) ^ m) :
    (majorArcs2DParam N Q_q Q_b).card ≤ (Nat.floor Q_q) ^ 3 * (2 * (Nat.ceil Q_b + 1) + 1) ^ 2 ∧
    (∑ ξ ∈ majorArcs2DParam N Q_q Q_b, f ξ) ≤ 50 * (40 : ℝ) ^ m ∧
    (∀ P : ℕ, 2 ≤ P →
      ∑ ξ ∈ (majorArcs2DParam N Q_q Q_b) \ (majorArcs2DLow N P), f ξ ≤ 100 * (40 : ℝ) ^ m / (P : ℝ)) := by
  set M_q : ℕ := Nat.floor Q_q
  set M_b : ℕ := Nat.ceil Q_b + 1
  have hMq1 : 1 ≤ M_q := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hQq)
  -- For any `ξ ∈ majorArcs2DParam N Q_q Q_b`, extract canonical coordinates `(q, r₁, r₂, h₁, h₂)`:
  have hCoord : ∀ ξ ∈ majorArcs2DParam N Q_q Q_b,
      ∃ (q r₁ r₂ : ℕ) (h₁ h₂ : ℤ),
        q ∈ Finset.Icc 1 M_q ∧ r₁ ∈ Finset.range q ∧ r₂ ∈ Finset.range q ∧
        (h₁, h₂) ∈ intBox M_b ∧
        ξ = (((⌊(r₁ : ℝ) * (N : ℝ) / (q : ℝ)⌋ + h₁ : ℤ) : ZMod N),
             ((⌊(r₂ : ℝ) * (N : ℝ) / (q : ℝ)⌋ + h₂ : ℤ) : ZMod N)) ∧
        f ξ ≤ (40 : ℝ) ^ m / (((q : ℝ) ^ m) * ((max 1 (rInfVec (h₁, h₂)) : ℕ) : ℝ) ^ 3) ∧
        (∀ P : ℕ, 2 ≤ P → ξ ∉ majorArcs2DLow N P → P < q ∨ P ≤ rInfVec (h₁, h₂)) := by
    intro ξ hξ
    rcases (Finset.mem_filter.mp hξ).2 with ⟨a₁, a₂, q, β₁, β₂, hq1, hqQ, hCop, hβ1, hβ2, hd1, hd2⟩
    have hqMq : q ≤ M_q := (Nat.le_floor_iff (by linarith)).mpr hqQ
    set r₁ : ℕ := (a₁ % (q : ℤ)).toNat
    set r₂ : ℕ := (a₂ % (q : ℤ)).toNat
    have hr1Z : (r₁ : ℤ) = a₁ % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hr2Z : (r₂ : ℤ) = a₂ % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hr1Lt : r₁ < q := by have := Int.emod_lt_of_pos a₁ (by omega : (0 : ℤ) < (q : ℤ)); omega
    have hr2Lt : r₂ < q := by have := Int.emod_lt_of_pos a₂ (by omega : (0 : ℤ) < (q : ℤ)); omega
    have hqNe : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq1).ne'
    have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    -- Reduce `a_i / q` to `r_i / q` mod `ℤ`:
    have hd1' : distToInt ((ξ.1.val : ℝ) / (N : ℝ) - ((r₁ : ℝ) / (q : ℝ) + β₁ / (N : ℝ))) = 0 := by
      have hDiv : (q : ℤ) * (a₁ / (q : ℤ)) + (r₁ : ℤ) = a₁ := by rw [hr1Z]; exact Int.mul_ediv_add_emod a₁ (q : ℤ)
      have hRat : (a₁ : ℝ) / (q : ℝ) = (r₁ : ℝ) / (q : ℝ) + ((a₁ / (q : ℤ) : ℤ) : ℝ) := by
        have hC : (a₁ : ℝ) = (q : ℝ) * ((a₁ / (q : ℤ) : ℤ) : ℝ) + (r₁ : ℝ) := by exact_mod_cast hDiv.symm
        rw [hC]; field_simp [hqNe]; ring
      rw [hRat] at hd1
      have hEq : (ξ.1.val : ℝ) / (N : ℝ) - ((r₁ : ℝ) / (q : ℝ) + ((a₁ / (q : ℤ) : ℤ) : ℝ) + β₁ / (N : ℝ)) =
          ((ξ.1.val : ℝ) / (N : ℝ) - ((r₁ : ℝ) / (q : ℝ) + β₁ / (N : ℝ))) - ((a₁ / (q : ℤ) : ℤ) : ℝ) := by ring
      rwa [hEq, distToInt_sub_int] at hd1
    have hd2' : distToInt ((ξ.2.val : ℝ) / (N : ℝ) - ((r₂ : ℝ) / (q : ℝ) + β₂ / (N : ℝ))) = 0 := by
      have hDiv : (q : ℤ) * (a₂ / (q : ℤ)) + (r₂ : ℤ) = a₂ := by rw [hr2Z]; exact Int.mul_ediv_add_emod a₂ (q : ℤ)
      have hRat : (a₂ : ℝ) / (q : ℝ) = (r₂ : ℝ) / (q : ℝ) + ((a₂ / (q : ℤ) : ℤ) : ℝ) := by
        have hC : (a₂ : ℝ) = (q : ℝ) * ((a₂ / (q : ℤ) : ℤ) : ℝ) + (r₂ : ℝ) := by exact_mod_cast hDiv.symm
        rw [hC]; field_simp [hqNe]; ring
      rw [hRat] at hd2
      have hEq : (ξ.2.val : ℝ) / (N : ℝ) - ((r₂ : ℝ) / (q : ℝ) + ((a₂ / (q : ℤ) : ℤ) : ℝ) + β₂ / (N : ℝ)) =
          ((ξ.2.val : ℝ) / (N : ℝ) - ((r₂ : ℝ) / (q : ℝ) + β₂ / (N : ℝ))) - ((a₂ / (q : ℤ) : ℤ) : ℝ) := by ring
      rwa [hEq, distToInt_sub_int] at hd2
    obtain ⟨k₁, hk₁⟩ := (distToInt_eq_zero_iff _).mp hd1'
    obtain ⟨k₂, hk₂⟩ := (distToInt_eq_zero_iff _).mp hd2'
    set c₁ : ℤ := ⌊(r₁ : ℝ) * (N : ℝ) / (q : ℝ)⌋
    set c₂ : ℤ := ⌊(r₂ : ℝ) * (N : ℝ) / (q : ℝ)⌋
    set h₁ : ℤ := (ξ.1.val : ℤ) - k₁ * (N : ℤ) - c₁
    set h₂ : ℤ := (ξ.2.val : ℤ) - k₂ * (N : ℤ) - c₂
    have hh1Eq : (h₁ : ℝ) = ((r₁ : ℝ) * (N : ℝ) / (q : ℝ) - (c₁ : ℝ)) + β₁ := by
      have hMul : (ξ.1.val : ℝ) - (k₁ : ℝ) * (N : ℝ) = (r₁ : ℝ) * (N : ℝ) / (q : ℝ) + β₁ := by
        have h1 := congrArg (· * (N : ℝ)) hk₁
        rw [sub_mul, add_mul, div_mul_cancel₀ _ hNPos.ne', div_mul_cancel₀ _ hNPos.ne'] at h1
        have hEqR : (r₁ : ℝ) / (q : ℝ) * (N : ℝ) = (r₁ : ℝ) * (N : ℝ) / (q : ℝ) := by ring
        linarith
      dsimp only [h₁]; push_cast; linarith
    have hh2Eq : (h₂ : ℝ) = ((r₂ : ℝ) * (N : ℝ) / (q : ℝ) - (c₂ : ℝ)) + β₂ := by
      have hMul : (ξ.2.val : ℝ) - (k₂ : ℝ) * (N : ℝ) = (r₂ : ℝ) * (N : ℝ) / (q : ℝ) + β₂ := by
        have h2 := congrArg (· * (N : ℝ)) hk₂
        rw [sub_mul, add_mul, div_mul_cancel₀ _ hNPos.ne', div_mul_cancel₀ _ hNPos.ne'] at h2
        have hEqR : (r₂ : ℝ) / (q : ℝ) * (N : ℝ) = (r₂ : ℝ) * (N : ℝ) / (q : ℝ) := by ring
        linarith
      dsimp only [h₂]; push_cast; linarith
    have hc1B : 0 ≤ (r₁ : ℝ) * (N : ℝ) / (q : ℝ) - (c₁ : ℝ) ∧ (r₁ : ℝ) * (N : ℝ) / (q : ℝ) - (c₁ : ℝ) < 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    have hc2B : 0 ≤ (r₂ : ℝ) * (N : ℝ) / (q : ℝ) - (c₂ : ℝ) ∧ (r₂ : ℝ) * (N : ℝ) / (q : ℝ) - (c₂ : ℝ) < 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    have hh1Abs : |(h₁ : ℝ)| ≤ |β₁| + 1 ∧ |β₁| - 1 ≤ |(h₁ : ℝ)| := by
      rw [hh1Eq]; constructor
      · calc _ ≤ |(r₁ : ℝ) * (N : ℝ) / (q : ℝ) - (c₁ : ℝ)| + |β₁| := abs_add_le _ _
          _ ≤ 1 + |β₁| := by rw [abs_of_nonneg hc1B.1]; linarith [hc1B.2]
          _ = |β₁| + 1 := add_comm _ _
      · have := abs_sub_abs_le_abs_sub β₁ (-((r₁ : ℝ) * (N : ℝ) / (q : ℝ) - (c₁ : ℝ)))
        rw [abs_neg, abs_of_nonneg hc1B.1, sub_neg_eq_add, add_comm] at this; linarith [hc1B.2]
    have hh2Abs : |(h₂ : ℝ)| ≤ |β₂| + 1 ∧ |β₂| - 1 ≤ |(h₂ : ℝ)| := by
      rw [hh2Eq]; constructor
      · calc _ ≤ |(r₂ : ℝ) * (N : ℝ) / (q : ℝ) - (c₂ : ℝ)| + |β₂| := abs_add_le _ _
          _ ≤ 1 + |β₂| := by rw [abs_of_nonneg hc2B.1]; linarith [hc2B.2]
          _ = |β₂| + 1 := add_comm _ _
      · have := abs_sub_abs_le_abs_sub β₂ (-((r₂ : ℝ) * (N : ℝ) / (q : ℝ) - (c₂ : ℝ)))
        rw [abs_neg, abs_of_nonneg hc2B.1, sub_neg_eq_add, add_comm] at this; linarith [hc2B.2]
    have hInBox : (h₁, h₂) ∈ intBox M_b := by
      have hMbGe : Q_b + 1 ≤ (M_b : ℝ) := by dsimp [M_b]; push_cast; linarith [Nat.le_ceil Q_b]
      have h1 : |(h₁ : ℝ)| ≤ (M_b : ℝ) := by linarith [hh1Abs.1]
      have h2 : |(h₂ : ℝ)| ≤ (M_b : ℝ) := by linarith [hh2Abs.1]
      simp only [intBox, Finset.mem_product, Finset.mem_Icc]
      have h1Z : -(M_b : ℤ) ≤ h₁ ∧ h₁ ≤ (M_b : ℤ) := by
        rcases abs_le.mp h1 with ⟨ha, hb⟩; exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
      have h2Z : -(M_b : ℤ) ≤ h₂ ∧ h₂ ≤ (M_b : ℤ) := by
        rcases abs_le.mp h2 with ⟨ha, hb⟩; exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
      exact ⟨h1Z, h2Z⟩
    have hXiEq : ξ = (((c₁ + h₁ : ℤ) : ZMod N), ((c₂ + h₂ : ℤ) : ZMod N)) := by
      ext
      · have hE : c₁ + h₁ = (ξ.1.val : ℤ) - k₁ * (N : ℤ) := by dsimp [h₁]; ring
        rw [hE]; push_cast; simp
      · have hE : c₂ + h₂ = (ξ.2.val : ℤ) - k₂ * (N : ℤ) := by dsimp [h₂]; ring
        rw [hE]; push_cast; simp
    -- Bound `f ξ ≤ 40^m / (q^m * (max 1 (rInfVec (h₁, h₂)))^3)`:
    set B : ℝ := max 1 (max |β₁| |β₂|)
    set H_inf : ℕ := max 1 (rInfVec (h₁, h₂))
    have hB1 : 1 ≤ B := le_max_left _ _
    have hH1 : 1 ≤ H_inf := le_max_left _ _
    have hNatAbsReal : ∀ z : ℤ, (z.natAbs : ℝ) = |(z : ℝ)| := fun z => by
      rcases le_or_gt 0 z with hz | hz
      · have hzR : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
        rw [abs_of_nonneg hzR]
        have hZ : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz
        have hR : ((z.natAbs : ℤ) : ℝ) = (z : ℝ) := congrArg (Int.cast (R := ℝ)) hZ
        simpa using hR
      · have hzR : (z : ℝ) < 0 := by exact_mod_cast hz
        rw [abs_of_neg hzR]
        have hZ : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hz.le
        have hR : ((z.natAbs : ℤ) : ℝ) = ((-z : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) hZ
        simpa using hR
    have hBGeH : (H_inf : ℝ) / 2 ≤ B := by
      have hRInfLe : (rInfVec (h₁, h₂) : ℝ) ≤ max |β₁| |β₂| + 1 := by
        unfold rInfVec; rw [Nat.cast_max, hNatAbsReal h₁, hNatAbsReal h₂]
        exact max_le (le_trans hh1Abs.1 (by linarith [le_max_left |β₁| |β₂|])) (le_trans hh2Abs.1 (by linarith [le_max_right |β₁| |β₂|]))
      dsimp only [H_inf]; rw [Nat.cast_max, Nat.cast_one]
      by_cases hBig : 2 ≤ (rInfVec (h₁, h₂) : ℝ)
      · rw [max_eq_right (by linarith : (1 : ℝ) ≤ (rInfVec (h₁, h₂) : ℝ))]
        have hMax : (rInfVec (h₁, h₂) : ℝ) / 2 ≤ max |β₁| |β₂| := by linarith
        exact le_trans hMax (le_max_right _ _)
      · have hLe2 : max (1 : ℝ) (rInfVec (h₁, h₂) : ℝ) ≤ 2 := max_le (by norm_num) (le_of_not_ge hBig)
        linarith
    have hFLe : f ξ ≤ (40 : ℝ) ^ m / (((q : ℝ) ^ m) * ((H_inf : ℝ) ^ 3)) := by
      have hStep1 := hfBd ξ a₁ a₂ q β₁ β₂ hq1 hqQ hCop hβ1 hβ2 hd1 hd2
      have hLog20 : 2 + Real.log (3 * B) ≤ 20 * B ^ ((1 : ℝ) / 4) := by
        have hL3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
        have hLProd : Real.log (3 * B) = Real.log 3 + Real.log B := Real.log_mul (by norm_num) (by linarith)
        have hL0 : 0 ≤ Real.log B := Real.log_nonneg hB1
        linarith [one_add_log_le_five_rpow_quarter hB1]
      have hFrac : (2 + Real.log (3 * B)) / ((q : ℝ) * B) ≤ 40 / ((q : ℝ) * (H_inf : ℝ) ^ ((3 : ℝ) / 4)) := by
        have hB34 : B ^ ((3 : ℝ) / 4) * B ^ ((1 : ℝ) / 4) = B := by
          rw [← Real.rpow_add (by linarith)]; norm_num
        have h1 : (2 + Real.log (3 * B)) / ((q : ℝ) * B) ≤ 20 / ((q : ℝ) * B ^ ((3 : ℝ) / 4)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc (2 + Real.log (3 * B)) * ((q : ℝ) * B ^ ((3 : ℝ) / 4))
              ≤ (20 * B ^ ((1 : ℝ) / 4)) * ((q : ℝ) * B ^ ((3 : ℝ) / 4)) :=
                mul_le_mul_of_nonneg_right hLog20 (by positivity)
            _ = 20 * ((q : ℝ) * (B ^ ((3 : ℝ) / 4) * B ^ ((1 : ℝ) / 4))) := by ring
            _ = 20 * ((q : ℝ) * B) := by rw [hB34]
        have h2 : ((H_inf : ℝ) / 2) ^ ((3 : ℝ) / 4) ≤ B ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) hBGeH (by norm_num)
        have h2Pow : (1 / 2 : ℝ) * (H_inf : ℝ) ^ ((3 : ℝ) / 4) ≤ ((H_inf : ℝ) / 2) ^ ((3 : ℝ) / 4) := by
          have hGe : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 4) := by
            have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (3 : ℝ) / 4 ≤ 1)
            simpa using this
          calc (1 / 2 : ℝ) * (H_inf : ℝ) ^ ((3 : ℝ) / 4)
              ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 4) * (H_inf : ℝ) ^ ((3 : ℝ) / 4) :=
                mul_le_mul_of_nonneg_right hGe (by positivity)
            _ = ((1 / 2 : ℝ) * (H_inf : ℝ)) ^ ((3 : ℝ) / 4) := (Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)).symm
            _ = ((H_inf : ℝ) / 2) ^ ((3 : ℝ) / 4) := by congr 1; ring
        calc (2 + Real.log (3 * B)) / ((q : ℝ) * B)
            ≤ 20 / ((q : ℝ) * B ^ ((3 : ℝ) / 4)) := h1
          _ ≤ 20 / ((q : ℝ) * ((1 / 2 : ℝ) * (H_inf : ℝ) ^ ((3 : ℝ) / 4))) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (mul_le_mul_of_nonneg_left (le_trans h2Pow h2) (Nat.cast_nonneg _))
          _ = 40 / ((q : ℝ) * (H_inf : ℝ) ^ ((3 : ℝ) / 4)) := by ring
      have hPowM := pow_le_pow_left₀ (by have := Real.log_nonneg (by linarith : 1 ≤ 3 * B); positivity) hFrac m
      have hHExp : ((H_inf : ℝ) ^ ((3 : ℝ) / 4)) ^ m ≥ (H_inf : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast ((H_inf : ℝ) ^ ((3 : ℝ) / 4)) m, ← Real.rpow_mul (Nat.cast_nonneg _),
            ← Real.rpow_natCast (H_inf : ℝ) 3]
        refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hH1) ?_
        have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        push_cast; linarith
      calc f ξ ≤ ((2 + Real.log (3 * B)) / ((q : ℝ) * B)) ^ m := hStep1
        _ ≤ (40 / ((q : ℝ) * (H_inf : ℝ) ^ ((3 : ℝ) / 4))) ^ m := hPowM
        _ = (40 : ℝ) ^ m / ((q : ℝ) ^ m * ((H_inf : ℝ) ^ ((3 : ℝ) / 4)) ^ m) := by rw [div_pow, mul_pow]
        _ ≤ (40 : ℝ) ^ m / ((q : ℝ) ^ m * (H_inf : ℝ) ^ 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hHExp (by positivity))
    have hTail : ∀ P : ℕ, 2 ≤ P → ξ ∉ majorArcs2DLow N P → P < q ∨ P ≤ rInfVec (h₁, h₂) := fun P hP2 hNotLow => by
      by_cases hqGt : P < q
      · exact Or.inl hqGt
      · right
        have hqLeP : (q : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hqGt)
        have hNotBoth : ¬ (|β₁| ≤ (P : ℝ) ^ 2 ∧ |β₂| ≤ (P : ℝ) ^ 2) := fun ⟨hb1, hb2⟩ =>
          hNotLow (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₁, a₂, q, β₁, β₂, hq1, hqLeP, hCop, hb1, hb2, hd1, hd2⟩)
        have hMaxGt : (P : ℝ) ^ 2 < max |β₁| |β₂| := by
          by_contra hLe; push Not at hLe; exact hNotBoth ⟨le_trans (le_max_left _ _) hLe, le_trans (le_max_right _ _) hLe⟩
        have hP2R : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
        have hP2Ge : (P : ℝ) + 1 ≤ (P : ℝ) ^ 2 := by nlinarith
        have hInfGe : (P : ℝ) ≤ (rInfVec (h₁, h₂) : ℝ) := by
          unfold rInfVec; rw [Nat.cast_max, hNatAbsReal h₁, hNatAbsReal h₂]
          rcases max_cases |β₁| |β₂| with ⟨hEq, _⟩ | ⟨hEq, _⟩
          · rw [hEq] at hMaxGt; exact le_trans (by linarith [hh1Abs.2]) (le_max_left _ _)
          · rw [hEq] at hMaxGt; exact le_trans (by linarith [hh2Abs.2]) (le_max_right _ _)
        exact_mod_cast hInfGe
    exact ⟨q, r₁, r₂, h₁, h₂, Finset.mem_Icc.mpr ⟨hq1, hqMq⟩, Finset.mem_range.mpr hr1Lt, Finset.mem_range.mpr hr2Lt,
      hInBox, hXiEq, hFLe, hTail⟩
  -- Build the injective coordinate map `coord : majorArcs2DParam → (ℕ × ℕ × ℕ) × (ℤ × ℤ)` via `Classical.choose`:
  let recXi : (ℕ × ℕ × ℕ) × (ℤ × ℤ) → ZMod N × ZMod N := fun t =>
    (((⌊(t.1.2.1 : ℝ) * (N : ℝ) / (t.1.1 : ℝ)⌋ + t.2.1 : ℤ) : ZMod N),
     ((⌊(t.1.2.2 : ℝ) * (N : ℝ) / (t.1.1 : ℝ)⌋ + t.2.2 : ℤ) : ZMod N))
  let coord : ZMod N × ZMod N → (ℕ × ℕ × ℕ) × (ℤ × ℤ) := fun ξ =>
    if h : ξ ∈ majorArcs2DParam N Q_q Q_b then
      let q := (hCoord ξ h).choose
      let r₁ := (hCoord ξ h).choose_spec.choose
      let r₂ := (hCoord ξ h).choose_spec.choose_spec.choose
      let h₁ := (hCoord ξ h).choose_spec.choose_spec.choose_spec.choose
      let h₂ := (hCoord ξ h).choose_spec.choose_spec.choose_spec.choose_spec.choose
      ((q, r₁, r₂), (h₁, h₂))
    else ((1, 0, 0), (0, 0))
  have hCoordSpec : ∀ ξ (h : ξ ∈ majorArcs2DParam N Q_q Q_b),
      let t := coord ξ
      t.1.1 ∈ Finset.Icc 1 M_q ∧ t.1.2.1 ∈ Finset.range t.1.1 ∧ t.1.2.2 ∈ Finset.range t.1.1 ∧
      t.2 ∈ intBox M_b ∧ recXi t = ξ ∧
      f ξ ≤ (40 : ℝ) ^ m / (((t.1.1 : ℝ) ^ m) * ((max 1 (rInfVec t.2) : ℕ) : ℝ) ^ 3) ∧
      (∀ P : ℕ, 2 ≤ P → ξ ∉ majorArcs2DLow N P → P < t.1.1 ∨ P ≤ rInfVec t.2) := fun ξ h => by
    dsimp only [coord]; rw [dite_eq_left h]
    rcases (hCoord ξ h).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, h4, h5.symm, h6, h7⟩
  have hInj : Set.InjOn coord (majorArcs2DParam N Q_q Q_b) := fun ξ₁ h₁ ξ₂ h₂ hEq => by
    have hs1 := (hCoordSpec ξ₁ h₁).2.2.2.2.1; have hs2 := (hCoordSpec ξ₂ h₂).2.2.2.2.1
    rw [← hs1, ← hs2, hEq]
  -- Helper sums on `q ∈ Icc P_lo M_q` and `h ∈ intBox M_b`:
  have hSumQ : ∀ P_lo : ℕ, 1 ≤ P_lo →
      ∑ q ∈ Finset.Icc P_lo M_q, ((q : ℝ) ^ 2) / ((q : ℝ) ^ m) ≤ 2 / (P_lo : ℝ) := fun P_lo hPlo => by
    have hTerm : ∀ q ∈ Finset.Icc P_lo M_q, ((q : ℝ) ^ 2) / ((q : ℝ) ^ m) ≤ (1 / (P_lo : ℝ)) * ((1 : ℝ) / ((q : ℝ) ^ 2)) := fun q hq => by
      have hqGe : (P_lo : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (le_trans hPlo (Finset.mem_Icc.mp hq).1)
      have hPow5 : (q : ℝ) ^ 5 ≤ (q : ℝ) ^ m := pow_le_pow_right₀ hq1 hm
      have hqPos : (0 : ℝ) < (q : ℝ) := by linarith
      calc ((q : ℝ) ^ 2) / ((q : ℝ) ^ m) ≤ ((q : ℝ) ^ 2) / ((q : ℝ) ^ 5) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hqPos 5) hPow5
        _ = (1 / (q : ℝ)) * ((1 : ℝ) / ((q : ℝ) ^ 2)) := by field_simp [hqPos.ne']
        _ ≤ (1 / (P_lo : ℝ)) * ((1 : ℝ) / ((q : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (Nat.cast_pos.mpr hPlo) hqGe) (by positivity)
    calc _ ≤ (1 / (P_lo : ℝ)) * ∑ q ∈ Finset.Icc P_lo M_q, (1 : ℝ) / ((q : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hTerm
      _ ≤ (1 / (P_lo : ℝ)) * ∑ q ∈ Finset.Icc 1 M_q, (1 : ℝ) / ((q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hPlo) fun _ _ _ => by positivity) (by positivity)
      _ ≤ (1 / (P_lo : ℝ)) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two M_q) (by positivity)
      _ = 2 / (P_lo : ℝ) := by ring
  have hSumH : ∑ h ∈ intBox M_b, (1 : ℝ) / (((max 1 (rInfVec h) : ℕ) : ℝ) ^ 3) ≤ 25 := by
    have h0Mem : (0, 0) ∈ intBox M_b := by simp [intBox]
    rw [← Finset.add_sum_erase _ _ h0Mem]
    have h0Val : (1 : ℝ) / (((max 1 (rInfVec (0, 0)) : ℕ) : ℝ) ^ 3) = 1 := by unfold rInfVec; norm_num
    rw [h0Val]
    have hSubR : (intBox M_b).erase (0, 0) ⊆ (Finset.Icc 1 M_b).biUnion fun r => (intBox r).filter fun h => rInfVec h = r := by
      intro h hh
      have hB := Finset.mem_product.mp (Finset.mem_of_mem_erase hh)
      have hNe := Finset.ne_of_mem_erase hh
      have h1 := Finset.mem_Icc.mp hB.1; have h2 := Finset.mem_Icc.mp hB.2
      have hrPos : 1 ≤ rInfVec h := by
        unfold rInfVec; by_contra h0; apply hNe
        exact Prod.ext (Int.natAbs_eq_zero.mp (by omega)) (Int.natAbs_eq_zero.mp (by omega))
      have hrLe : rInfVec h ≤ M_b := by unfold rInfVec; omega
      refine Finset.mem_biUnion.mpr ⟨rInfVec h, Finset.mem_Icc.mpr ⟨hrPos, hrLe⟩, Finset.mem_filter.mpr ⟨?_, rfl⟩⟩
      simp only [intBox, Finset.mem_product, Finset.mem_Icc]; unfold rInfVec; omega
    have hShell : ∀ r ∈ Finset.Icc 1 M_b,
        ∑ h ∈ (intBox r).filter (fun h => rInfVec h = r), (1 : ℝ) / (((max 1 (rInfVec h) : ℕ) : ℝ) ^ 3) ≤
          12 * ((1 : ℝ) / ((r : ℝ) ^ 2)) := fun r hr => by
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hCard : (((intBox r).filter fun h => rInfVec h = r).card : ℝ) ≤ 12 * (r : ℝ) := by
        exact_mod_cast card_rInfVec_eq_le r hr1
      calc _ = ∑ _h ∈ (intBox r).filter (fun h => rInfVec h = r), (1 : ℝ) / ((r : ℝ) ^ 3) :=
            Finset.sum_congr rfl fun h hh => by rw [(Finset.mem_filter.mp hh).2, max_eq_right hr1]
        _ = (((intBox r).filter fun h => rInfVec h = r).card : ℝ) * ((1 : ℝ) / ((r : ℝ) ^ 3)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (12 * (r : ℝ)) * ((1 : ℝ) / ((r : ℝ) ^ 3)) := mul_le_mul_of_nonneg_right hCard (by positivity)
        _ = 12 * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by field_simp [(Nat.cast_pos.mpr hr1).ne']
    have hRest : ∑ h ∈ (intBox M_b).erase (0, 0), (1 : ℝ) / (((max 1 (rInfVec h) : ℕ) : ℝ) ^ 3) ≤ 24 :=
      calc _ ≤ ∑ r ∈ Finset.Icc 1 M_b, ∑ h ∈ (intBox r).filter (fun h => rInfVec h = r),
                (1 : ℝ) / (((max 1 (rInfVec h) : ℕ) : ℝ) ^ 3) :=
              le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSubR fun _ _ _ => by positivity)
                (Geometry.sum_biUnion_le_sum _ _ _ fun _ => by positivity)
        _ ≤ ∑ r ∈ Finset.Icc 1 M_b, 12 * ((1 : ℝ) / ((r : ℝ) ^ 2)) := Finset.sum_le_sum hShell
        _ = 12 * ∑ r ∈ Finset.Icc 1 M_b, (1 : ℝ) / ((r : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ 12 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two M_b) (by norm_num)
        _ = 24 := by norm_num
    linarith
  have hSumHTail : ∀ P : ℕ, 2 ≤ P →
      ∑ h ∈ (intBox M_b).filter (fun h => P ≤ rInfVec h), (1 : ℝ) / (((max 1 (rInfVec h) : ℕ) : ℝ) ^ 3) ≤
        24 / (P : ℝ) := fun P hP2 => by
    have hSubR : (intBox M_b).filter (fun h => P ≤ rInfVec h) ⊆
        (Finset.Icc P M_b).biUnion fun r => (intBox r).filter fun h => rInfVec h = r := fun h hh => by
      have hF := Finset.mem_filter.mp hh; have hB := Finset.mem_product.mp hF.1
      have h1 := Finset.mem_Icc.mp hB.1; have h2 := Finset.mem_Icc.mp hB.2
      have hrLe : rInfVec h ≤ M_b := by unfold rInfVec; omega
      refine Finset.mem_biUnion.mpr ⟨rInfVec h, Finset.mem_Icc.mpr ⟨hF.2, hrLe⟩, Finset.mem_filter.mpr ⟨?_, rfl⟩⟩
      simp only [intBox, Finset.mem_product, Finset.mem_Icc]; unfold rInfVec; omega
    calc _ ≤ ∑ r ∈ Finset.Icc P M_b, ∑ h ∈ (intBox r).filter (fun h => rInfVec h = r),
              (1 : ℝ) / (((max 1 (rInfVec h) : ℕ) : ℝ) ^ 3) :=
            le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSubR fun _ _ _ => by positivity)
              (Geometry.sum_biUnion_le_sum _ _ _ fun _ => by positivity)
      _ ≤ ∑ r ∈ Finset.Icc P M_b, 12 * ((1 : ℝ) / ((r : ℝ) ^ 2)) := Finset.sum_le_sum fun r hr => by
            have hr1 : 1 ≤ r := le_trans (by omega : 1 ≤ P) (Finset.mem_Icc.mp hr).1
            have hCard : (((intBox r).filter fun h => rInfVec h = r).card : ℝ) ≤ 12 * (r : ℝ) := by
              exact_mod_cast card_rInfVec_eq_le r hr1
            calc _ = ∑ _h ∈ (intBox r).filter (fun h => rInfVec h = r), (1 : ℝ) / ((r : ℝ) ^ 3) :=
                  Finset.sum_congr rfl fun h hh => by rw [(Finset.mem_filter.mp hh).2, max_eq_right hr1]
              _ = (((intBox r).filter fun h => rInfVec h = r).card : ℝ) * ((1 : ℝ) / ((r : ℝ) ^ 3)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (12 * (r : ℝ)) * ((1 : ℝ) / ((r : ℝ) ^ 3)) := mul_le_mul_of_nonneg_right hCard (by positivity)
              _ = 12 * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by field_simp [(Nat.cast_pos.mpr hr1).ne']
      _ = 12 * ∑ r ∈ Finset.Icc P M_b, (1 : ℝ) / ((r : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ 12 * (2 / (P : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le P M_b hP2) (by norm_num)
      _ = 24 / (P : ℝ) := by ring
  -- Helper evaluating sum over `U_tri(P_lo) ×ˢ H_sub` where `U_tri` enumerates `(q, r₁, r₂)`:
  let U_tri : ℕ → Finset (ℕ × ℕ × ℕ) := fun P_lo =>
    (Finset.Icc P_lo M_q).biUnion fun q => (Finset.range q ×ˢ Finset.range q).image fun rr => (q, rr.1, rr.2)
  have hSumTri : ∀ (P_lo : ℕ) (H_sub : Finset (ℤ × ℤ)), 1 ≤ P_lo →
      ∑ t ∈ U_tri P_lo ×ˢ H_sub, (40 : ℝ) ^ m / (((t.1.1 : ℝ) ^ m) * ((max 1 (rInfVec t.2) : ℕ) : ℝ) ^ 3) ≤
        (40 : ℝ) ^ m * (2 / (P_lo : ℝ)) * ∑ h ∈ H_sub, (1 : ℝ) / (((max 1 (rInfVec h) : ℕ) : ℝ) ^ 3) := fun P_lo H_sub hPlo => by
    rw [Finset.sum_product]
    have hFactor : ∀ u ∈ U_tri P_lo,
        ∑ h ∈ H_sub, (40 : ℝ) ^ m / (((u.1 : ℝ) ^ m) * ((max 1 (rInfVec h) : ℕ) : ℝ) ^ 3) =
        ((40 : ℝ) ^ m / ((u.1 : ℝ) ^ m)) * ∑ h ∈ H_sub, (1 : ℝ) / (((max 1 (rInfVec h) : ℕ) : ℝ) ^ 3) := fun u _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl hFactor, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => by positivity)
    have hU : ∑ u ∈ U_tri P_lo, (40 : ℝ) ^ m / ((u.1 : ℝ) ^ m) ≤ (40 : ℝ) ^ m * (2 / (P_lo : ℝ)) := by
      dsimp only [U_tri]
      calc _ ≤ ∑ q ∈ Finset.Icc P_lo M_q, ∑ u ∈ (Finset.range q ×ˢ Finset.range q).image (fun rr => (q, rr.1, rr.2)),
                (40 : ℝ) ^ m / ((u.1 : ℝ) ^ m) := Geometry.sum_biUnion_le_sum _ _ _ fun _ => by positivity
        _ ≤ ∑ q ∈ Finset.Icc P_lo M_q, ∑ _rr ∈ Finset.range q ×ˢ Finset.range q, (40 : ℝ) ^ m / ((q : ℝ) ^ m) :=
            Finset.sum_le_sum fun q _ => Finset.sum_image_le_of_nonneg fun _ _ => by positivity
        _ = (40 : ℝ) ^ m * ∑ q ∈ Finset.Icc P_lo M_q, ((q : ℝ) ^ 2) / ((q : ℝ) ^ m) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]; ring
        _ ≤ (40 : ℝ) ^ m * (2 / (P_lo : ℝ)) := mul_le_mul_of_nonneg_left (hSumQ P_lo hPlo) (by positivity)
    exact hU
  -- Combine all three results!
  have hSubAll : (majorArcs2DParam N Q_q Q_b).image coord ⊆ U_tri 1 ×ˢ intBox M_b := fun t ht => by
    rcases Finset.mem_image.mp ht with ⟨ξ, hξ, rfl⟩
    rcases hCoordSpec ξ hξ with ⟨h1, h2, h3, h4, _, _, _⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨(coord ξ).1.1, h1,
      Finset.mem_image.mpr ⟨((coord ξ).1.2.1, (coord ξ).1.2.2), Finset.mem_product.mpr ⟨h2, h3⟩, rfl⟩⟩, h4⟩
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Cardinality:
    have hBoxCard : (intBox M_b).card = (2 * M_b + 1) ^ 2 := by
      unfold intBox; rw [Finset.card_product, Int.card_Icc]
      have hZ : (M_b : ℤ) + 1 - -(M_b : ℤ) = ((2 * M_b + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hZ, Int.toNat_natCast, sq]
    have hTriCard : (U_tri 1).card ≤ M_q ^ 3 := by
      dsimp only [U_tri]
      calc _ ≤ ∑ q ∈ Finset.Icc 1 M_q, ((Finset.range q ×ˢ Finset.range q).image fun rr => (q, rr.1, rr.2)).card := Finset.card_biUnion_le
        _ ≤ ∑ q ∈ Finset.Icc 1 M_q, q * q := Finset.sum_le_sum fun q _ => le_trans Finset.card_image_le (by rw [Finset.card_product, Finset.card_range])
        _ ≤ ∑ _q ∈ Finset.Icc 1 M_q, M_q * M_q := Finset.sum_le_sum fun q hq => Nat.mul_le_mul (Finset.mem_Icc.mp hq).2 (Finset.mem_Icc.mp hq).2
        _ = M_q ^ 3 := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; have : M_q + 1 - 1 = M_q := by omega
                          rw [this]; ring
    rw [← Finset.card_image_of_injOn hInj]
    exact le_trans (Finset.card_le_card hSubAll) (by rw [Finset.card_product, hBoxCard]; exact Nat.mul_le_mul_right _ hTriCard)
  · -- (2) Total sum:
    calc ∑ ξ ∈ majorArcs2DParam N Q_q Q_b, f ξ
        ≤ ∑ ξ ∈ majorArcs2DParam N Q_q Q_b, (40 : ℝ) ^ m / (((coord ξ).1.1 : ℝ) ^ m * ((max 1 (rInfVec (coord ξ).2) : ℕ) : ℝ) ^ 3) :=
          Finset.sum_le_sum fun ξ hξ => (hCoordSpec ξ hξ).2.2.2.2.2.1
      _ = ∑ t ∈ (majorArcs2DParam N Q_q Q_b).image coord, (40 : ℝ) ^ m / (((t.1.1 : ℝ) ^ m) * ((max 1 (rInfVec t.2) : ℕ) : ℝ) ^ 3) :=
          (Finset.sum_image (f := fun t : (ℕ × ℕ × ℕ) × (ℤ × ℤ) => (40 : ℝ) ^ m / (((t.1.1 : ℝ) ^ m) * ((max 1 (rInfVec t.2) : ℕ) : ℝ) ^ 3))
            (fun a ha b hb h => hInj ha hb h)).symm
      _ ≤ ∑ t ∈ U_tri 1 ×ˢ intBox M_b, (40 : ℝ) ^ m / (((t.1.1 : ℝ) ^ m) * ((max 1 (rInfVec t.2) : ℕ) : ℝ) ^ 3) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSubAll fun _ _ _ => by positivity
      _ ≤ (40 : ℝ) ^ m * (2 / (1 : ℕ)) * 25 :=
          le_trans (hSumTri 1 (intBox M_b) le_rfl) (mul_le_mul_of_nonneg_left hSumH (by positivity))
      _ = 50 * (40 : ℝ) ^ m := by norm_num; ring
  · -- (3) Tail sum outside `M_low(P)`:
    intro P hP2
    set S := (majorArcs2DParam N Q_q Q_b) \ (majorArcs2DLow N P)
    have hSubS : S.image coord ⊆ (U_tri (P + 1) ×ˢ intBox M_b) ∪ (U_tri 1 ×ˢ (intBox M_b).filter (fun h => P ≤ rInfVec h)) := by
      intro t ht; rcases Finset.mem_image.mp ht with ⟨ξ, hξ, rfl⟩
      rcases Finset.mem_sdiff.mp hξ with ⟨hM, hNotL⟩
      rcases hCoordSpec ξ hM with ⟨h1, h2, h3, h4, _, _, hTail⟩
      rcases hTail P hP2 hNotL with hqGt | hHGe
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨(coord ξ).1.1,
          Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp h1).2⟩,
          Finset.mem_image.mpr ⟨((coord ξ).1.2.1, (coord ξ).1.2.2), Finset.mem_product.mpr ⟨h2, h3⟩, rfl⟩⟩, h4⟩)
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨(coord ξ).1.1, h1,
          Finset.mem_image.mpr ⟨((coord ξ).1.2.1, (coord ξ).1.2.2), Finset.mem_product.mpr ⟨h2, h3⟩, rfl⟩⟩,
          Finset.mem_filter.mpr ⟨h4, hHGe⟩⟩)
    have hInjS : Set.InjOn coord S := hInj.mono Finset.sdiff_subset
    have hP1 : (P : ℝ) ≤ ((P + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ P
    have hDivP : 2 / ((P + 1 : ℕ) : ℝ) ≤ 2 / (P : ℝ) := div_le_div_of_nonneg_left zero_le_two (Nat.cast_pos.mpr (by omega)) hP1
    calc ∑ ξ ∈ S, f ξ
        ≤ ∑ ξ ∈ S, (40 : ℝ) ^ m / (((coord ξ).1.1 : ℝ) ^ m * ((max 1 (rInfVec (coord ξ).2) : ℕ) : ℝ) ^ 3) :=
          Finset.sum_le_sum fun ξ hξ => (hCoordSpec ξ (Finset.mem_sdiff.mp hξ).1).2.2.2.2.2.1
      _ = ∑ t ∈ S.image coord, (40 : ℝ) ^ m / (((t.1.1 : ℝ) ^ m) * ((max 1 (rInfVec t.2) : ℕ) : ℝ) ^ 3) :=
          (Finset.sum_image (f := fun t : (ℕ × ℕ × ℕ) × (ℤ × ℤ) => (40 : ℝ) ^ m / (((t.1.1 : ℝ) ^ m) * ((max 1 (rInfVec t.2) : ℕ) : ℝ) ^ 3))
            (fun a ha b hb h => hInjS ha hb h)).symm
      _ ≤ ∑ t ∈ (U_tri (P + 1) ×ˢ intBox M_b) ∪ (U_tri 1 ×ˢ (intBox M_b).filter (fun h => P ≤ rInfVec h)),
            (40 : ℝ) ^ m / (((t.1.1 : ℝ) ^ m) * ((max 1 (rInfVec t.2) : ℕ) : ℝ) ^ 3) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSubS fun _ _ _ => by positivity
      _ ≤ (∑ t ∈ U_tri (P + 1) ×ˢ intBox M_b, (40 : ℝ) ^ m / (((t.1.1 : ℝ) ^ m) * ((max 1 (rInfVec t.2) : ℕ) : ℝ) ^ 3)) +
          (∑ t ∈ U_tri 1 ×ˢ (intBox M_b).filter (fun h => P ≤ rInfVec h), (40 : ℝ) ^ m / (((t.1.1 : ℝ) ^ m) * ((max 1 (rInfVec t.2) : ℕ) : ℝ) ^ 3)) := by
            have hUI := Finset.sum_union_inter (s₁ := U_tri (P + 1) ×ˢ intBox M_b)
              (s₂ := U_tri 1 ×ˢ (intBox M_b).filter (fun h => P ≤ rInfVec h))
              (f := fun t : (ℕ × ℕ × ℕ) × (ℤ × ℤ) => (40 : ℝ) ^ m / (((t.1.1 : ℝ) ^ m) * ((max 1 (rInfVec t.2) : ℕ) : ℝ) ^ 3))
            have hIntNN : 0 ≤ ∑ t ∈ (U_tri (P + 1) ×ˢ intBox M_b) ∩ (U_tri 1 ×ˢ (intBox M_b).filter (fun h => P ≤ rInfVec h)),
                (40 : ℝ) ^ m / (((t.1.1 : ℝ) ^ m) * ((max 1 (rInfVec t.2) : ℕ) : ℝ) ^ 3) :=
              Finset.sum_nonneg fun _ _ => by positivity
            linarith
      _ ≤ ((40 : ℝ) ^ m * (2 / ((P + 1 : ℕ) : ℝ)) * 25) + ((40 : ℝ) ^ m * (2 / (1 : ℕ)) * (24 / (P : ℝ))) :=
          add_le_add (le_trans (hSumTri (P + 1) (intBox M_b) (by omega)) (mul_le_mul_of_nonneg_left hSumH (by positivity)))
            (le_trans (hSumTri 1 _ le_rfl) (mul_le_mul_of_nonneg_left (hSumHTail P hP2) (by positivity)))
      _ ≤ ((40 : ℝ) ^ m * (2 / (P : ℝ)) * 25) + ((40 : ℝ) ^ m * 2 * (24 / (P : ℝ))) := by
          refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDivP (by positivity)) (by norm_num)) ?_
          norm_num
      _ = 98 * (40 : ℝ) ^ m / (P : ℝ) := by ring
      _ ≤ 100 * (40 : ℝ) ^ m / (P : ℝ) := by
          have hNN : 0 ≤ (40 : ℝ) ^ m / (P : ℝ) := by positivity
          have h1 : 98 * (40 : ℝ) ^ m / (P : ℝ) = 98 * ((40 : ℝ) ^ m / (P : ℝ)) := by ring
          have h2 : 100 * (40 : ℝ) ^ m / (P : ℝ) = 100 * ((40 : ℝ) ^ m / (P : ℝ)) := by ring
          rw [h1, h2]; linarith

/-! #### Unified Single-Block Power-`k` Closure (`k ≥ 4`), Lemma 3.8(i) & Shifted 9-Block Smoothness (Lemma 3.8(ii)) -/

private lemma shift_mem_majorArcs2DParam {N : ℕ} [NeZero N] {Q_q Q_b K : ℝ}
    {ξ : ZMod N × ZMod N} (hMem : ξ ∈ majorArcs2DParam N Q_q Q_b)
    {r : ℤ × ℤ} (hr1 : |(r.1 : ℝ)| ≤ K) (hr2 : |(r.2 : ℝ)| ≤ K) :
    ξ - toTorus N r ∈ majorArcs2DParam N Q_q (Q_b + K) := by
  rcases (Finset.mem_filter.mp hMem).2 with ⟨a₁, a₂, q, β₁, β₂, hq1, hqQ, hCop, hβ1, hβ2, hd1, hd2⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hModShift : ∀ (x : ZMod N) (m : ℤ),
      distToInt (((x - (m : ZMod N)).val : ℝ) / (N : ℝ) - ((x.val : ℝ) / (N : ℝ) - (m : ℝ) / (N : ℝ))) = 0 := fun x m => by
    have hZ : (((((x - (m : ZMod N)).val : ℤ) - ((x.val : ℤ) - m) : ℤ)) : ZMod N) = 0 := by push_cast; simp
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hZ with ⟨k, hk⟩
    rw [distToInt_eq_zero_iff]; refine ⟨k, ?_⟩
    have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos N)).ne'
    have hC : ((x - (m : ZMod N)).val : ℝ) - ((x.val : ℝ) - (m : ℝ)) = (N : ℝ) * (k : ℝ) := by exact_mod_cast hk
    field_simp [hNne]; linarith
  have hAdd0 : ∀ {u v : ℝ}, distToInt u = 0 → distToInt v = 0 → distToInt (u + v) = 0 := fun {u v} hu hv =>
    le_antisymm (le_trans (distToInt_add_le u v) (by rw [hu, hv, add_zero])) (distToInt_nonneg _)
  have hd1' : distToInt (((ξ - toTorus N r).1.val : ℝ) / (N : ℝ) - ((a₁ : ℝ) / (q : ℝ) + (β₁ - (r.1 : ℝ)) / (N : ℝ))) = 0 := by
    have h := hAdd0 (hModShift ξ.1 r.1) hd1
    have hEq : (((ξ.1 - (r.1 : ZMod N)).val : ℝ) / (N : ℝ) - ((ξ.1.val : ℝ) / (N : ℝ) - (r.1 : ℝ) / (N : ℝ))) +
        ((ξ.1.val : ℝ) / (N : ℝ) - ((a₁ : ℝ) / (q : ℝ) + β₁ / (N : ℝ))) =
        ((ξ - toTorus N r).1.val : ℝ) / (N : ℝ) - ((a₁ : ℝ) / (q : ℝ) + (β₁ - (r.1 : ℝ)) / (N : ℝ)) := by
      dsimp only [toTorus, Prod.fst_sub]; ring
    rwa [hEq] at h
  have hd2' : distToInt (((ξ - toTorus N r).2.val : ℝ) / (N : ℝ) - ((a₂ : ℝ) / (q : ℝ) + (β₂ - (r.2 : ℝ)) / (N : ℝ))) = 0 := by
    have h := hAdd0 (hModShift ξ.2 r.2) hd2
    have hEq : (((ξ.2 - (r.2 : ZMod N)).val : ℝ) / (N : ℝ) - ((ξ.2.val : ℝ) / (N : ℝ) - (r.2 : ℝ) / (N : ℝ))) +
        ((ξ.2.val : ℝ) / (N : ℝ) - ((a₂ : ℝ) / (q : ℝ) + β₂ / (N : ℝ))) =
        ((ξ - toTorus N r).2.val : ℝ) / (N : ℝ) - ((a₂ : ℝ) / (q : ℝ) + (β₂ - (r.2 : ℝ)) / (N : ℝ)) := by
      dsimp only [toTorus, Prod.snd_sub]; ring
    rwa [hEq] at h
  exact ⟨a₁, a₂, q, β₁ - (r.1 : ℝ), β₂ - (r.2 : ℝ), hq1, hqQ, hCop,
    le_trans (abs_sub _ _) (by linarith), le_trans (abs_sub _ _) (by linarith), hd1', hd2'⟩

private lemma shift_not_mem_majorArcs2DLow {N P₀ : ℕ} [NeZero N] {K : ℝ} (hK : 0 ≤ K)
    (hP : 4 * K + 4 ≤ (P₀ : ℝ))
    {ξ : ZMod N × ZMod N} (hNotLow : ξ ∉ majorArcs2DLow N P₀)
    {r : ℤ × ℤ} (hr1 : |(r.1 : ℝ)| ≤ K) (hr2 : |(r.2 : ℝ)| ≤ K) :
    ξ - toTorus N r ∉ majorArcs2DLow N (P₀ / 2) := by
  intro hMem
  have hBack := shift_mem_majorArcs2DParam (K := K) hMem (r := (-r.1, -r.2))
    (by simpa [abs_neg] using hr1) (by simpa [abs_neg] using hr2)
  have hEqXi : ξ - toTorus N r - toTorus N (-r.1, -r.2) = ξ := by
    unfold toTorus; ext <;> simp
  rw [hEqXi] at hBack
  apply hNotLow
  rcases (Finset.mem_filter.mp hBack).2 with ⟨a₁, a₂, q, β₁, β₂, hq1, hqP, hCop, hβ1, hβ2, hd1, hd2⟩
  have hHalf : ((P₀ / 2 : ℕ) : ℝ) ≤ (P₀ : ℝ) / 2 := by
    simpa [Nat.cast_ofNat] using Nat.cast_div_le (m := P₀) (n := 2) (α := ℝ)
  have hP0Ge4 : (4 : ℝ) ≤ (P₀ : ℝ) := by linarith
  have hSq : ((P₀ / 2 : ℕ) : ℝ) ^ 2 + K ≤ (P₀ : ℝ) ^ 2 := by
    have h1 : ((P₀ / 2 : ℕ) : ℝ) ^ 2 ≤ ((P₀ : ℝ) / 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hHalf 2
    nlinarith
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₁, a₂, q, β₁, β₂, hq1, by linarith, hCop,
    le_trans hβ1 hSq, le_trans hβ2 hSq, hd1, hd2⟩

private lemma majorArcs2D_eq_param {N : ℕ} [NeZero N] (Q : ℝ) :
    majorArcs2D N Q = majorArcs2DParam N Q Q := by
  ext ξ
  simp only [majorArcs2D, majorArcs2DParam, Finset.mem_filter, Finset.mem_univ, true_and,
    IsMajorArc2D, IsMajorArc2DParam]

set_option maxHeartbeats 400000 in
private lemma minorArc_K_leMod_Linfty_step {n N : ℕ} [NeZero N] (hn1 : 1 ≤ n) (h4n : 4 * n ≤ N)
    {η₁ δ C_N : ℝ} (hη0 : 0 < η₁) (hδ0 : 0 < δ) (hδEta : 4 * δ ≤ η₁) (hδ10 : δ ≤ 1 / 10)
    (hCN : 4 ≤ C_N) (hNCN : (N : ℝ) ≤ C_N * (n : ℝ))
    {K_sm : ℕ}
    (hE1 : (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) / δ ^ 4 * (1 + Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) ^ (δ / 100))
    (hLogPos : 0 < Real.log (n : ℝ))
    (hKsmLeQn : (K_sm : ℝ) ≤ (n : ℝ) ^ (δ / 10))
    (hEloMax : (n : ℝ) ^ η₁ + 1 ≤ (n : ℝ) ^ (1 - δ))
    (hL1Ge : (1 / 2 : ℝ) * (n : ℝ) ^ (δ / 2) ≤ (Nat.floor ((n : ℝ) ^ (δ / 2)) : ℝ))
    (hL1Pos : 1 ≤ Nat.floor ((n : ℝ) ^ (δ / 2)))
    (h4SqrtQ : 4 * Real.sqrt ((n : ℝ) ^ (δ / 10)) ≤ (Nat.floor ((n : ℝ) ^ (δ / 2)) : ℝ))
    (hQnLeN : (n : ℝ) ^ (δ / 10) ≤ (N : ℝ))
    (φ : ℤ × ℤ → ℂ) (hφ : ∀ e, ‖φ e‖ ≤ 1)
    (sh : ℤ × ℤ) (h1 : |(sh.1 : ℝ)| ≤ (K_sm : ℝ)) (h2 : |(sh.2 : ℝ)| ≤ (K_sm : ℝ))
    {ξ : ZMod N × ZMod N} (hNotM : ξ ∉ majorArcs2D N (2 * (n : ℝ) ^ (δ / 10))) :
    ‖dft2D N (embedTorusC N n (K_leMod n ((n : ℝ) ^ η₁) ((n : ℝ) ^ (1 - δ)) φ)) (ξ - toTorus N sh)‖ ≤
      (n : ℝ) ^ (2 - δ / 25) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1Log : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith only [hLogPos]
  have hCNPos : 0 < C_N := by linarith only [hCN]
  set E_lo : ℝ := (n : ℝ) ^ η₁
  set E_max : ℝ := (n : ℝ) ^ (1 - δ)
  set Q_n : ℝ := (n : ℝ) ^ (δ / 10)
  set L₁ : ℕ := Nat.floor ((n : ℝ) ^ (δ / 2))
  have hQnGe1 : 1 ≤ Q_n := Real.one_le_rpow hnGe1 (by positivity)
  have hElo1 : 1 ≤ E_lo := Real.one_le_rpow hnGe1 hη0.le
  have hEmaxN : E_max ≤ (n : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnGe1 (show 1 - δ ≤ 1 by linarith only [hδ0])
  have hMinSh : ξ - toTorus N sh ∉ majorArcs2D N Q_n :=
    not_mem_majorArcs2D_sub_shift hNotM (le_trans h1 hKsmLeQn) (le_trans h2 hKsmLeQn)
  have hM := dft2D_K_leMod_minorArc_le hn1 h4n hL1Pos hElo1 hEloMax hEmaxN hQnGe1 hQnLeN h4SqrtQ hφ hMinSh
  have hLog2n : 1 + 2 * Real.log (2 * (n : ℝ)) ≤ 3 * (1 + Real.log (n : ℝ)) := by
    have hEq := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hnPos.ne'
    have hL2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hEq, hL2, hLogPos]
  have hL1Le : (L₁ : ℝ) ≤ (n : ℝ) ^ (δ / 2) := Nat.floor_le (by positivity)
  have hLogL1 : 1 + Real.log (L₁ : ℝ) ≤ 1 + Real.log (n : ℝ) := by
    have : (L₁ : ℝ) ≤ (n : ℝ) := le_trans hL1Le (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnGe1 (show δ / 2 ≤ 1 by linarith only [hδ10]))
    linarith only [Real.log_le_log (Nat.cast_pos.mpr hL1Pos) this]
  have hLogN : 1 + Real.log (2 * (N : ℝ) / Q_n) ≤ 2 * C_N * (1 + Real.log (n : ℝ)) := by
    have hR1 : 2 * (N : ℝ) / Q_n ≤ (2 * C_N) * (n : ℝ) := by
      calc 2 * (N : ℝ) / Q_n ≤ 2 * (N : ℝ) := div_le_self (by positivity) hQnGe1
        _ ≤ 2 * (C_N * (n : ℝ)) := mul_le_mul_of_nonneg_left hNCN zero_le_two
        _ = _ := by ring
    have hL := Real.log_le_log (by positivity) hR1
    rw [Real.log_mul (by positivity) hnPos.ne'] at hL
    have hLC : Real.log (2 * C_N) ≤ 2 * C_N - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2C : 1 ≤ 2 * C_N := by linarith only [hCN]
    nlinarith only [hL, hLC, hLogPos, h2C]
  have hSqrtQ : Real.sqrt Q_n = (n : ℝ) ^ (δ / 20) := by
    dsimp [Q_n]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnPos.le]; congr 1; ring
  have hSqrLe : (1 + Real.log (n : ℝ)) ≤ (1 + Real.log (n : ℝ)) ^ 2 := by nlinarith only [h1Log]
  have hCap10 : 10 * ((10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (2 - δ / 20)) ≤ (n : ℝ) ^ (2 - δ / 25) := by
    have hGap : (10 ^ 6 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (δ / 100) := by
      have hC : (10 ^ 6 : ℝ) * C_N ^ 2 ≤ (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) / δ ^ 4 := by
        rw [le_div_iff₀ (by positivity)]
        have hδLe1 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0.le (by linarith only [hδ10])
        have hK1 : (1 : ℝ) ≤ (K_sm : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) K_sm]
        calc (10 ^ 6 : ℝ) * C_N ^ 2 * δ ^ 4 ≤ (10 ^ 6 : ℝ) * C_N ^ 2 * 1 := mul_le_mul_of_nonneg_left hδLe1 (by positivity)
          _ ≤ (10 ^ 8 : ℝ) * C_N ^ 2 * 1 := by linarith only [sq_nonneg C_N]
          _ ≤ (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) := mul_le_mul_of_nonneg_left hK1 (by positivity)
      have hP : (1 + Real.log (n : ℝ)) ^ 2 ≤ (1 + Real.log (n : ℝ)) ^ 6 := pow_le_pow_right₀ h1Log (by omega)
      exact le_trans (mul_le_mul hC hP (by positivity) (by positivity)) hE1
    calc 10 * ((10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (2 - δ / 20))
        = ((10 ^ 6 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ (2 - δ / 20) := by ring
      _ ≤ (n : ℝ) ^ (δ / 100) * (n : ℝ) ^ (2 - δ / 20) := mul_le_mul_of_nonneg_right hGap (by positivity)
      _ = (n : ℝ) ^ (2 - δ / 25) := by rw [← Real.rpow_add hnPos]; congr 1; ring
  set U10 : ℝ := (10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (2 - δ / 20)
  have hRpowDiv : ∀ a b : ℝ, (n : ℝ) ^ a / (n : ℝ) ^ b = (n : ℝ) ^ (a - b) := fun a b => (Real.rpow_sub hnPos a b).symm
  have hPow2 : (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast (n : ℝ) 2).symm
  have hPowLe20 : ∀ e : ℝ, e ≤ 2 - δ / 20 → (n : ℝ) ^ e ≤ (n : ℝ) ^ (2 - δ / 20) := fun _ he =>
    Real.rpow_le_rpow_of_exponent_le hnGe1 he
  have hCN1 : (1 : ℝ) ≤ C_N ^ 2 := by nlinarith only [hCN]
  have hCNLeSq : C_N ≤ C_N ^ 2 := by nlinarith only [hCN]
  have hSqL : (1 : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ 2 := one_le_pow₀ h1Log
  have hBaseC : (1 : ℝ) ≤ C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 := one_le_mul_of_one_le_of_one_le hCN1 hSqL
  have hT1 : 125 * (n : ℝ) ^ 2 * (1 + 2 * Real.log (2 * (n : ℝ))) / Real.sqrt Q_n ≤ U10 := by
    have h1 : 125 * (1 + 2 * Real.log (2 * (n : ℝ))) ≤ (10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 := by
      have hL := mul_le_mul_of_nonneg_left (le_trans hLog2n (mul_le_mul_of_nonneg_left hSqrLe (by norm_num))) (by norm_num : (0 : ℝ) ≤ 125)
      have h2 : 375 * (1 + Real.log (n : ℝ)) ^ 2 ≤ (10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hCN1]) (sq_nonneg _)
      linarith only [hL, h2]
    calc 125 * (n : ℝ) ^ 2 * (1 + 2 * Real.log (2 * (n : ℝ))) / Real.sqrt Q_n
        = (125 * (1 + 2 * Real.log (2 * (n : ℝ)))) * ((n : ℝ) ^ (2 : ℝ) / (n : ℝ) ^ (δ / 20)) := by rw [hSqrtQ, hPow2]; ring
      _ = (125 * (1 + 2 * Real.log (2 * (n : ℝ)))) * (n : ℝ) ^ (2 - δ / 20) := by rw [hRpowDiv]
      _ ≤ U10 := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hT2 : 100 * (n : ℝ) ^ 2 / E_lo ≤ U10 := by
    have h1 : (100 : ℝ) ≤ (10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 := by
      linarith only [hBaseC, show (10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 = (10 ^ 5 : ℝ) * (C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2) by ring]
    calc 100 * (n : ℝ) ^ 2 / E_lo = 100 * ((n : ℝ) ^ (2 : ℝ) / (n : ℝ) ^ η₁) := by dsimp [E_lo]; rw [hPow2]; ring
      _ = 100 * (n : ℝ) ^ (2 - η₁) := by rw [hRpowDiv]
      _ ≤ U10 := mul_le_mul h1 (hPowLe20 _ (by linarith only [hδEta, hδ0])) (by positivity) (by positivity)
  have hT3 : 50 * (n : ℝ) * E_max * (1 + Real.log (L₁ : ℝ)) ≤ U10 := by
    have hE : (n : ℝ) * E_max = (n : ℝ) ^ (2 - δ) := by
      calc (n : ℝ) * E_max = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 - δ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + (1 - δ)) := (Real.rpow_add hnPos 1 (1 - δ)).symm
        _ = (n : ℝ) ^ (2 - δ) := by rw [show (1 : ℝ) + (1 - δ) = 2 - δ by ring]
    have hCoeff : 50 * (1 + Real.log (L₁ : ℝ)) ≤ (10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 := by
      have h1 : 50 * (1 + Real.log (L₁ : ℝ)) ≤ 50 * (1 + Real.log (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (le_trans hLogL1 hSqrLe) (by norm_num)
      have h2 : 50 * (1 + Real.log (n : ℝ)) ^ 2 ≤ (10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hCN1]) (sq_nonneg _)
      linarith only [h1, h2]
    calc _ = (50 * (1 + Real.log (L₁ : ℝ))) * ((n : ℝ) * E_max) := by ring
      _ ≤ U10 := by rw [hE]; exact mul_le_mul hCoeff (hPowLe20 _ (by linarith only [hδ0])) (by positivity) (by positivity)
  have hT4 : 5 * (n : ℝ) * (L₁ : ℝ) * (1 + Real.log (L₁ : ℝ)) * (1 + 2 * Real.log (2 * (n : ℝ))) ≤ U10 := by
    have hNL : (n : ℝ) * (L₁ : ℝ) ≤ (n : ℝ) ^ (1 + δ / 2) := by
      rw [Real.rpow_add hnPos, Real.rpow_one]; exact mul_le_mul_of_nonneg_left hL1Le hnPos.le
    have hLL : (1 + Real.log (L₁ : ℝ)) * (1 + 2 * Real.log (2 * (n : ℝ))) ≤ 3 * (1 + Real.log (n : ℝ)) ^ 2 := by
      have hM0 := mul_le_mul hLogL1 hLog2n (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (n : ℝ))]) (by positivity)
      linarith only [hM0, show (1 + Real.log (n : ℝ)) * (3 * (1 + Real.log (n : ℝ))) = 3 * (1 + Real.log (n : ℝ)) ^ 2 by ring]
    have hCoeff : 5 * ((1 + Real.log (L₁ : ℝ)) * (1 + 2 * Real.log (2 * (n : ℝ)))) ≤ (10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 := by
      have h1 : 15 * (1 + Real.log (n : ℝ)) ^ 2 ≤ (10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hCN1]) (sq_nonneg _)
      linarith only [hLL, h1]
    calc _ = (5 * ((1 + Real.log (L₁ : ℝ)) * (1 + 2 * Real.log (2 * (n : ℝ))))) * ((n : ℝ) * (L₁ : ℝ)) := by ring
      _ ≤ U10 := mul_le_mul hCoeff (le_trans hNL (hPowLe20 _ (by linarith only [hδ10]))) (by positivity) (by positivity)
  have hSqrtDivL1 : Real.sqrt Q_n / (L₁ : ℝ) ≤ 2 * (n : ℝ) ^ (-(9 * δ / 20)) := by
    rw [hSqrtQ]
    calc (n : ℝ) ^ (δ / 20) / (L₁ : ℝ) ≤ (n : ℝ) ^ (δ / 20) / ((1 / 2 : ℝ) * (n : ℝ) ^ (δ / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hL1Ge
      _ = 2 * ((n : ℝ) ^ (δ / 20) / (n : ℝ) ^ (δ / 2)) := by ring
      _ = 2 * (n : ℝ) ^ (-(9 * δ / 20)) := by rw [hRpowDiv, show δ / 20 - δ / 2 = -(9 * δ / 20) by ring]
  have hT5 : 200 * (n : ℝ) ^ 2 * (1 + 2 * Real.log (2 * (n : ℝ))) * (Real.sqrt Q_n / (L₁ : ℝ)) ≤ U10 := by
    have hP : (n : ℝ) ^ 2 * (n : ℝ) ^ (-(9 * δ / 20)) = (n : ℝ) ^ (2 - 9 * δ / 20) := by
      rw [hPow2, ← Real.rpow_add hnPos, show (2 : ℝ) + -(9 * δ / 20) = 2 - 9 * δ / 20 by ring]
    have hCoeff : 1200 * (1 + Real.log (n : ℝ)) ≤ (10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 := by
      have h1 : 1200 * (1 + Real.log (n : ℝ)) ^ 2 ≤ (10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hCN1]) (sq_nonneg _)
      linarith only [hSqrLe, h1]
    calc _ ≤ 200 * (n : ℝ) ^ 2 * (3 * (1 + Real.log (n : ℝ))) * (2 * (n : ℝ) ^ (-(9 * δ / 20))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLog2n (by positivity)) hSqrtDivL1 (by positivity) (by positivity)
      _ = (1200 * (1 + Real.log (n : ℝ))) * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-(9 * δ / 20))) := by ring
      _ ≤ U10 := by rw [hP]; exact mul_le_mul hCoeff (hPowLe20 _ (by linarith only [hδ0])) (by positivity) (by positivity)
  have hT6 : 160 * (n : ℝ) ^ 2 * Q_n * (Real.sqrt Q_n / (L₁ : ℝ)) / E_lo ≤ U10 := by
    have hP : (n : ℝ) ^ 2 * Q_n * (n : ℝ) ^ (-(9 * δ / 20)) / E_lo = (n : ℝ) ^ (2 + δ / 10 - 9 * δ / 20 - η₁) := by
      dsimp [Q_n, E_lo]; rw [hPow2, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos, hRpowDiv,
        show (2 : ℝ) + δ / 10 + -(9 * δ / 20) - η₁ = 2 + δ / 10 - 9 * δ / 20 - η₁ by ring]
    have hCoeff : (320 : ℝ) ≤ (10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 := by
      linarith only [hBaseC, show (10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 = (10 ^ 5 : ℝ) * (C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2) by ring]
    calc _ ≤ 160 * (n : ℝ) ^ 2 * Q_n * (2 * (n : ℝ) ^ (-(9 * δ / 20))) / E_lo :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrtDivL1 (by positivity)) (by positivity)
      _ = 320 * ((n : ℝ) ^ 2 * Q_n * (n : ℝ) ^ (-(9 * δ / 20)) / E_lo) := by ring
      _ ≤ U10 := by rw [hP]; exact mul_le_mul hCoeff (hPowLe20 _ (by linarith only [hδ0, hη0])) (by positivity) (by positivity)
  have hT7 : 200 * (n : ℝ) * E_max * (1 + Real.log (2 * (N : ℝ) / Q_n)) ≤ U10 := by
    have hE : (n : ℝ) * E_max = (n : ℝ) ^ (2 - δ) := by
      calc (n : ℝ) * E_max = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 - δ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + (1 - δ)) := (Real.rpow_add hnPos 1 (1 - δ)).symm
        _ = (n : ℝ) ^ (2 - δ) := by rw [show (1 : ℝ) + (1 - δ) = 2 - δ by ring]
    calc _ = (200 * (1 + Real.log (2 * (N : ℝ) / Q_n))) * ((n : ℝ) * E_max) := by ring
      _ ≤ U10 := by
          rw [hE]; refine mul_le_mul ?_ (hPowLe20 _ (by linarith only [hδ0])) (by positivity) (by positivity)
          calc 200 * (1 + Real.log (2 * (N : ℝ) / Q_n)) ≤ 200 * (2 * C_N * (1 + Real.log (n : ℝ))) :=
                mul_le_mul_of_nonneg_left hLogN (by norm_num)
            _ = (400 * C_N) * (1 + Real.log (n : ℝ)) := by ring
            _ ≤ ((10 ^ 5 : ℝ) * C_N ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 :=
                mul_le_mul (by linarith only [hCNLeSq, hCNPos]) hSqrLe (by linarith only [h1Log]) (by positivity)
            _ = _ := by ring
  have hT8 : 20 * (n : ℝ) * Q_n * (1 + 2 * Real.log (2 * (n : ℝ))) * (1 + Real.log (2 * (N : ℝ) / Q_n)) ≤ U10 := by
    have hP : (n : ℝ) * Q_n = (n : ℝ) ^ (1 + δ / 10) := by
      calc (n : ℝ) * Q_n = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (δ / 10) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + δ / 10) := (Real.rpow_add hnPos 1 (δ / 10)).symm
    have hLL : (1 + 2 * Real.log (2 * (n : ℝ))) * (1 + Real.log (2 * (N : ℝ) / Q_n)) ≤
        6 * C_N * (1 + Real.log (n : ℝ)) ^ 2 := by
      have hM0 := mul_le_mul hLog2n hLogN (by linarith [Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith : Q_n ≤ 2 * (N : ℝ)))]) (by positivity)
      linarith only [hM0, show 3 * (1 + Real.log (n : ℝ)) * (2 * C_N * (1 + Real.log (n : ℝ))) = 6 * C_N * (1 + Real.log (n : ℝ)) ^ 2 by ring]
    have hCoeff : 20 * ((1 + 2 * Real.log (2 * (n : ℝ))) * (1 + Real.log (2 * (N : ℝ) / Q_n))) ≤ (10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 := by
      have h1 : 120 * C_N * (1 + Real.log (n : ℝ)) ^ 2 ≤ (10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hCNLeSq, hCNPos]) (sq_nonneg _)
      linarith only [hLL, h1]
    calc _ = (20 * ((1 + 2 * Real.log (2 * (n : ℝ))) * (1 + Real.log (2 * (N : ℝ) / Q_n)))) * ((n : ℝ) * Q_n) := by ring
      _ ≤ U10 := by rw [hP]; exact mul_le_mul hCoeff (hPowLe20 _ (by linarith only [hδ10])) (by positivity) (by positivity)
  have hT9 : 80 * (n : ℝ) ^ 2 * Q_n / E_lo ≤ U10 := by
    have hP : (n : ℝ) ^ 2 * Q_n / E_lo = (n : ℝ) ^ (2 + δ / 10 - η₁) := by
      dsimp [Q_n, E_lo]; rw [hPow2, ← Real.rpow_add hnPos, hRpowDiv]
    have hCoeff : (80 : ℝ) ≤ (10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 := by
      linarith only [hBaseC, show (10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 = (10 ^ 5 : ℝ) * (C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2) by ring]
    calc _ = 80 * ((n : ℝ) ^ 2 * Q_n / E_lo) := by ring
      _ ≤ U10 := by rw [hP]; exact mul_le_mul hCoeff (hPowLe20 _ (by linarith only [hδEta, hδ0])) (by positivity) (by positivity)
  have hT10 : 10 * (n : ℝ) * (N : ℝ) * (1 + 2 * Real.log (2 * (n : ℝ))) * (1 + Real.log (2 * (N : ℝ) / Q_n)) / Q_n ≤ U10 := by
    have hP : (n : ℝ) ^ 2 / Q_n = (n : ℝ) ^ (2 - δ / 10) := by dsimp [Q_n]; rw [hPow2, hRpowDiv]
    have hLL : (1 + 2 * Real.log (2 * (n : ℝ))) * (1 + Real.log (2 * (N : ℝ) / Q_n)) ≤
        6 * C_N * (1 + Real.log (n : ℝ)) ^ 2 := by
      have hM0 := mul_le_mul hLog2n hLogN (by linarith [Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith : Q_n ≤ 2 * (N : ℝ)))]) (by positivity)
      linarith only [hM0, show 3 * (1 + Real.log (n : ℝ)) * (2 * C_N * (1 + Real.log (n : ℝ))) = 6 * C_N * (1 + Real.log (n : ℝ)) ^ 2 by ring]
    have hCoeff : 60 * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 ≤ (10 ^ 5 : ℝ) * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg C_N]) (sq_nonneg _)
    calc 10 * (n : ℝ) * (N : ℝ) * (1 + 2 * Real.log (2 * (n : ℝ))) * (1 + Real.log (2 * (N : ℝ) / Q_n)) / Q_n
        = 10 * (n : ℝ) * (N : ℝ) * ((1 + 2 * Real.log (2 * (n : ℝ))) * (1 + Real.log (2 * (N : ℝ) / Q_n))) / Q_n := by ring
      _ ≤ 10 * (n : ℝ) * (C_N * (n : ℝ)) * (6 * C_N * (1 + Real.log (n : ℝ)) ^ 2) / Q_n :=
          div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hNCN (by positivity)) hLL
            (mul_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (n : ℝ))])
              (by linarith [Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith : Q_n ≤ 2 * (N : ℝ)))])) (by positivity)) (by positivity)
      _ = (60 * C_N ^ 2 * (1 + Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ 2 / Q_n) := by ring
      _ ≤ U10 := by rw [hP]; exact mul_le_mul hCoeff (hPowLe20 _ (by linarith only [hδ0])) (by positivity) (by positivity)
  linarith only [hM, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9, hT10, hCap10]

set_option maxHeartbeats 400000 in
private lemma majorArc_K_leMod_L2k_step {k n N : ℕ} [NeZero N] (hk : 4 ≤ k) (hn1 : 1 ≤ n) (h4n : 4 * n ≤ N)
    {η₁ δ C_N : ℝ} (hη0 : 0 < η₁) (hδ0 : 0 < δ) (hδEta : 4 * δ ≤ η₁) (hδ10 : δ ≤ 1 / 10)
    (hCN : 4 ≤ C_N) (hNCN : (N : ℝ) ≤ C_N * (n : ℝ))
    {K_sm P₀ : ℕ} (hP4 : 4 * (K_sm : ℝ) + 4 ≤ (P₀ : ℝ))
    (hE1 : (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) / δ ^ 4 * (1 + Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) ^ (δ / 100))
    (hLogPos : 0 < Real.log (n : ℝ))
    (hEloMax : (n : ℝ) ^ η₁ + 1 ≤ (n : ℝ) ^ (1 - δ))
    (φ : ℤ × ℤ → ℂ) (hφ : ∀ e, ‖φ e‖ ≤ 1) :
    let E_lo : ℝ := (n : ℝ) ^ η₁
    let E_max : ℝ := (n : ℝ) ^ (1 - δ)
    let Q_n : ℝ := (n : ℝ) ^ (δ / 10)
    (∑ η ∈ majorArcs2DParam N (2 * Q_n) (3 * Q_n), ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) η‖ ^ (2 * k) ≤
      50 * (1920 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k)) ∧
    (∑ η ∈ (majorArcs2DParam N (2 * Q_n) (3 * Q_n)) \ (majorArcs2DLow N (P₀ / 2)),
      ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) η‖ ^ (2 * k) ≤
      (100 / ((P₀ / 2 : ℕ) : ℝ)) * (1920 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k)) := by
  intro E_lo E_max Q_n
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1Log : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith only [hLogPos]
  have hQnGe1 : 1 ≤ Q_n := Real.one_le_rpow hnGe1 (by positivity)
  have hElo1 : 1 ≤ E_lo := Real.one_le_rpow hnGe1 hη0.le
  have hEmaxN : E_max ≤ (n : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnGe1 (show 1 - δ ≤ 1 by linarith only [hδ0])
  have hBasePow : ∀ {α : ℝ}, δ / 100 ≤ α → (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) / δ ^ 4 * (1 + Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) ^ α := fun hα =>
    le_trans hE1 (Real.rpow_le_rpow_of_exponent_le hnGe1 hα)
  have hNd40 : (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) / δ ^ 4 ≤ (n : ℝ) ^ (δ / 100) :=
    le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1Log)) hE1
  have hConstBig : (10 ^ 6 : ℝ) ≤ (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) / δ ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have hδLe1 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0.le (by linarith only [hδ10])
    have hK1 : (1 : ℝ) ≤ (K_sm : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) K_sm]
    have hC1 : (1 : ℝ) ≤ C_N ^ 2 := by nlinarith only [hCN]
    have hCK : (1 : ℝ) ≤ C_N ^ 2 * ((K_sm : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hC1 hK1
    calc (10 ^ 6 : ℝ) * δ ^ 4 ≤ (10 ^ 6 : ℝ) * 1 := mul_le_mul_of_nonneg_left hδLe1 (by positivity)
      _ ≤ (10 ^ 8 : ℝ) * (C_N ^ 2 * ((K_sm : ℝ) + 1)) := by linarith only [hCK]
      _ = _ := by ring
  set S_scale : ℝ := 48 * C_N * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))
  have hSpos : 0 < S_scale := by dsimp [S_scale]; positivity
  have hFbd : ∀ η (a₁ a₂ : ℤ) (q : ℕ) (β₁ β₂ : ℝ),
      1 ≤ q → (q : ℝ) ≤ 2 * Q_n → Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) q = 1 →
      |β₁| ≤ 3 * Q_n → |β₂| ≤ 3 * Q_n →
      distToInt ((η.1.val : ℝ) / (N : ℝ) - ((a₁ : ℝ) / (q : ℝ) + β₁ / (N : ℝ))) = 0 →
      distToInt ((η.2.val : ℝ) / (N : ℝ) - ((a₂ : ℝ) / (q : ℝ) + β₂ / (N : ℝ))) = 0 →
      (‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) η‖ / S_scale) ^ (2 * k) ≤
        ((2 + Real.log (3 * max 1 (max |β₁| |β₂|))) / ((q : ℝ) * max 1 (max |β₁| |β₂|))) ^ (2 * k) := by
    intro η a₁ a₂ q β₁ β₂ hq1 hqQ hCop hβ1 hβ2 hd1 hd2
    set B := max 1 (max |β₁| |β₂|)
    have hB1 : 1 ≤ B := le_max_left _ _
    have hBLe3Q : B ≤ 3 * Q_n := max_le (by linarith only [hQnGe1]) (max_le hβ1 hβ2)
    have hqBLe : (q : ℝ) * B ≤ 6 * Q_n ^ 2 := by
      calc (q : ℝ) * B ≤ (2 * Q_n) * (3 * Q_n) := mul_le_mul hqQ hBLe3Q (by linarith only [hB1]) (by positivity)
        _ = 6 * Q_n ^ 2 := by ring
    have hQnSq : Q_n ^ 2 = (n : ℝ) ^ (δ / 5) := by
      dsimp [Q_n]; rw [← Real.rpow_natCast ((n : ℝ) ^ (δ / 10)) 2, ← Real.rpow_mul hnPos.le]; congr 1; push_cast; ring
    have hNoWrap : 8 * (q : ℝ) * E_max * B ≤ (N : ℝ) := by
      have h48 : (48 : ℝ) ≤ (n : ℝ) ^ (4 * δ / 5) :=
        le_trans (by linarith only [hConstBig]) (le_trans hNd40 (Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hδ0])))
      have h1 : 8 * (q : ℝ) * E_max * B ≤ 48 * Q_n ^ 2 * E_max := by
        calc 8 * (q : ℝ) * E_max * B = 8 * ((q : ℝ) * B) * E_max := by ring
          _ ≤ 8 * (6 * Q_n ^ 2) * E_max :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqBLe (by norm_num)) (by positivity)
          _ = 48 * Q_n ^ 2 * E_max := by ring
      have h2 : 48 * Q_n ^ 2 * E_max ≤ (n : ℝ) := by
        rw [hQnSq]; dsimp [E_max]
        calc 48 * (n : ℝ) ^ (δ / 5) * (n : ℝ) ^ (1 - δ)
            ≤ (n : ℝ) ^ (4 * δ / 5) * (n : ℝ) ^ (δ / 5) * (n : ℝ) ^ (1 - δ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h48 (by positivity)) (by positivity)
          _ = (n : ℝ) ^ (4 * δ / 5 + δ / 5 + (1 - δ)) := by rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
          _ = (n : ℝ) := by rw [show 4 * δ / 5 + δ / 5 + (1 - δ) = 1 by ring, Real.rpow_one]
      exact le_trans h1 (le_trans h2 (by exact_mod_cast (by omega : n ≤ N)))
    have hMaj := dft2D_K_leMod_majorArc_le hn1 h4n hElo1 hEloMax hEmaxN hφ hq1 hCop hd1 hd2 hNoWrap
    set L_log := 1 + 2 * Real.log (2 * (n : ℝ))
    have hLlogGe1 : 1 ≤ L_log := by dsimp [L_log]; linarith [Real.log_nonneg (by linarith only [hnGe1] : (1 : ℝ) ≤ 2 * (n : ℝ))]
    have hLog3B : 0 ≤ Real.log (3 * B) := Real.log_nonneg (by linarith only [hB1])
    have hSec1 : 40 * (n : ℝ) ^ 2 / E_lo ≤ 4 * (n : ℝ) * (N : ℝ) * L_log * (2 + Real.log (3 * B)) / ((q : ℝ) * B) := by
      have h1 : 60 * Q_n ^ 2 ≤ E_lo := by
        rw [hQnSq]; dsimp [E_lo]
        have h60 : (60 : ℝ) ≤ (n : ℝ) ^ (η₁ - δ / 5) :=
          le_trans (by linarith only [hConstBig]) (le_trans hNd40 (Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hδEta, hδ0])))
        calc 60 * (n : ℝ) ^ (δ / 5) ≤ (n : ℝ) ^ (η₁ - δ / 5) * (n : ℝ) ^ (δ / 5) := mul_le_mul_of_nonneg_right h60 (by positivity)
          _ = (n : ℝ) ^ η₁ := by rw [← Real.rpow_add hnPos, sub_add_cancel]
      have h2 : 10 * ((q : ℝ) * B) ≤ E_lo := by linarith only [hqBLe, h1]
      have h4nR : 4 * (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4n
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 40 * (n : ℝ) ^ 2 * ((q : ℝ) * B) = (4 * (n : ℝ) * (n : ℝ)) * (10 * ((q : ℝ) * B)) := by ring
        _ ≤ (4 * (n : ℝ) * (N : ℝ)) * E_lo :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [h4nR, hnPos]) (by positivity)) h2 (by positivity) (by positivity)
        _ ≤ (4 * (n : ℝ) * (N : ℝ) * L_log * (2 + Real.log (3 * B))) * E_lo := by
            have hBig : 1 ≤ L_log * (2 + Real.log (3 * B)) :=
              one_le_mul_of_one_le_of_one_le hLlogGe1 (by linarith only [hLog3B])
            calc (4 * (n : ℝ) * (N : ℝ)) * E_lo = (4 * (n : ℝ) * (N : ℝ)) * 1 * E_lo := by ring
              _ ≤ (4 * (n : ℝ) * (N : ℝ)) * (L_log * (2 + Real.log (3 * B))) * E_lo :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBig (by positivity)) (by positivity)
              _ = _ := by ring
    have hSec2 : 4 * (n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / (E_lo * B) ≤
        4 * (n : ℝ) * (N : ℝ) * L_log * (2 + Real.log (3 * B)) / ((q : ℝ) * B) := by
      have hqLeE : (q : ℝ) ≤ E_lo := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) ^ (η₁ - δ / 10) :=
          le_trans (by linarith only [hConstBig]) (le_trans hNd40 (Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hδEta, hδ0])))
        have h2Q : 2 * Q_n ≤ E_lo := by
          dsimp [Q_n, E_lo]
          calc 2 * (n : ℝ) ^ (δ / 10) ≤ (n : ℝ) ^ (η₁ - δ / 10) * (n : ℝ) ^ (δ / 10) := mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = (n : ℝ) ^ η₁ := by rw [← Real.rpow_add hnPos, sub_add_cancel]
        linarith only [hqQ, h2Q]
      calc 4 * (n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / (E_lo * B)
          ≤ 4 * (n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B)) / ((q : ℝ) * B) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hqLeE (by linarith only [hB1]))
        _ ≤ 4 * (n : ℝ) * (N : ℝ) * L_log * (2 + Real.log (3 * B)) / ((q : ℝ) * B) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have hEq : 4 * (n : ℝ) * (N : ℝ) * L_log * (2 + Real.log (3 * B)) =
                (4 * (n : ℝ) * (N : ℝ) * (2 + Real.log (3 * B))) * L_log := by ring
            rw [hEq]; exact le_mul_of_one_le_right (by positivity) hLlogGe1
    have hSec3 : (64 * (n : ℝ) * E_max + 18 * (q : ℝ) * (n : ℝ) * L_log) * (1 + Real.log (q : ℝ)) ≤
        4 * (n : ℝ) * (N : ℝ) * L_log * (2 + Real.log (3 * B)) / ((q : ℝ) * B) := by
      have hLogQLe : 1 + Real.log (q : ℝ) ≤ 2 * (1 + Real.log (n : ℝ)) := by
        have hqN : (q : ℝ) ≤ 2 * (n : ℝ) := by
          have hQ1 : Q_n ≤ (n : ℝ) := by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnGe1 (show δ / 10 ≤ 1 by linarith only [hδ10])
          linarith only [hqQ, hQ1]
        have hL := Real.log_le_log (Nat.cast_pos.mpr hq1) hqN
        rw [Real.log_mul (by norm_num) hnPos.ne'] at hL
        have hL2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [hL, hL2, hLogPos]
      have hqLeEmax : (q : ℝ) * L_log ≤ E_max := by
        have hLog2n : L_log ≤ 3 * (1 + Real.log (n : ℝ)) := by
          dsimp [L_log]; rw [Real.log_mul (by norm_num) hnPos.ne']
          have hL2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith only [hL2, hLogPos]
        have h6 : 6 * (1 + Real.log (n : ℝ)) ≤ (n : ℝ) ^ (1 - 11 * δ / 10) :=
          le_trans (by have h1 : (1 + Real.log (n : ℝ)) ≤ (1 + Real.log (n : ℝ)) ^ 6 := by
                         calc 1 + Real.log (n : ℝ) = (1 + Real.log (n : ℝ)) ^ 1 := (pow_one _).symm
                           _ ≤ (1 + Real.log (n : ℝ)) ^ 6 := pow_le_pow_right₀ h1Log (by omega)
                       have hC6 : (6 : ℝ) ≤ (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) / δ ^ 4 := by linarith only [hConstBig]
                       exact mul_le_mul hC6 h1 (by linarith only [h1Log]) (by positivity)) (hBasePow (by linarith only [hδ10]))
        calc (q : ℝ) * L_log ≤ (2 * Q_n) * (3 * (1 + Real.log (n : ℝ))) := mul_le_mul hqQ hLog2n (by linarith only [hLlogGe1]) (by positivity)
          _ = Q_n * (6 * (1 + Real.log (n : ℝ))) := by ring
          _ ≤ (n : ℝ) ^ (δ / 10) * (n : ℝ) ^ (1 - 11 * δ / 10) := mul_le_mul_of_nonneg_left h6 (by positivity)
          _ = E_max := by dsimp [E_max]; rw [← Real.rpow_add hnPos]; congr 1; ring
      have hLHSLe : (64 * (n : ℝ) * E_max + 18 * (q : ℝ) * (n : ℝ) * L_log) * (1 + Real.log (q : ℝ)) ≤
          164 * (n : ℝ) * E_max * (1 + Real.log (n : ℝ)) := by
        have h1 : 18 * (q : ℝ) * (n : ℝ) * L_log ≤ 18 * (n : ℝ) * E_max := by
          have hM0 := mul_le_mul_of_nonneg_left hqLeEmax (show 0 ≤ 18 * (n : ℝ) by positivity)
          linarith only [hM0, show 18 * (n : ℝ) * ((q : ℝ) * L_log) = 18 * (q : ℝ) * (n : ℝ) * L_log by ring]
        calc _ ≤ (82 * (n : ℝ) * E_max) * (2 * (1 + Real.log (n : ℝ))) :=
              mul_le_mul (by linarith only [h1]) hLogQLe (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hq1)]) (by positivity)
          _ = _ := by ring
      have hAbsorb : 164 * (n : ℝ) * E_max * (1 + Real.log (n : ℝ)) * ((q : ℝ) * B) ≤ 4 * (n : ℝ) * (N : ℝ) := by
        have h1000 : 984 * (1 + Real.log (n : ℝ)) ≤ (n : ℝ) ^ (4 * δ / 5) :=
          le_trans (by have h1 : (1 + Real.log (n : ℝ)) ≤ (1 + Real.log (n : ℝ)) ^ 6 := by
                         calc 1 + Real.log (n : ℝ) = (1 + Real.log (n : ℝ)) ^ 1 := (pow_one _).symm
                           _ ≤ (1 + Real.log (n : ℝ)) ^ 6 := pow_le_pow_right₀ h1Log (by omega)
                       have hC984 : (984 : ℝ) ≤ (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) / δ ^ 4 := by linarith only [hConstBig]
                       exact mul_le_mul hC984 h1 (by linarith only [h1Log]) (by positivity)) (hBasePow (by linarith only [hδ0]))
        have h4nR : 4 * (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4n
        calc 164 * (n : ℝ) * E_max * (1 + Real.log (n : ℝ)) * ((q : ℝ) * B)
            ≤ 164 * (n : ℝ) * E_max * (1 + Real.log (n : ℝ)) * (6 * Q_n ^ 2) :=
              mul_le_mul_of_nonneg_left hqBLe (by positivity)
          _ = (n : ℝ) * (984 * (1 + Real.log (n : ℝ))) * (Q_n ^ 2 * E_max) := by ring
          _ ≤ (n : ℝ) * (n : ℝ) ^ (4 * δ / 5) * ((n : ℝ) ^ (δ / 5) * (n : ℝ) ^ (1 - δ)) := by
              rw [hQnSq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1000 hnPos.le) (by positivity)
          _ = (n : ℝ) * (n : ℝ) ^ (4 * δ / 5 + δ / 5 + (1 - δ)) := by rw [mul_assoc, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; ring_nf
          _ = (n : ℝ) * (n : ℝ) := by rw [show 4 * δ / 5 + δ / 5 + (1 - δ) = 1 by ring, Real.rpow_one]
          _ ≤ 4 * (n : ℝ) * (N : ℝ) := by nlinarith only [hnPos, h4nR]
      rw [le_div_iff₀ (by positivity)]
      have hBig : 1 ≤ L_log * (2 + Real.log (3 * B)) :=
        one_le_mul_of_one_le_of_one_le hLlogGe1 (by linarith only [hLog3B])
      calc _ ≤ 164 * (n : ℝ) * E_max * (1 + Real.log (n : ℝ)) * ((q : ℝ) * B) :=
            mul_le_mul_of_nonneg_right hLHSLe (by positivity)
        _ ≤ 4 * (n : ℝ) * (N : ℝ) := hAbsorb
        _ = (4 * (n : ℝ) * (N : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (4 * (n : ℝ) * (N : ℝ)) * (L_log * (2 + Real.log (3 * B))) := mul_le_mul_of_nonneg_left hBig (by positivity)
        _ = _ := by ring
    have hTot : ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) η‖ ≤
        16 * (n : ℝ) * (N : ℝ) * L_log * (2 + Real.log (3 * B)) / ((q : ℝ) * B) := by
      dsimp only [B, E_max] at hMaj hSec1 hSec2 hSec3 ⊢
      have h416 : 4 * (4 * (n : ℝ) * (N : ℝ) * L_log * (2 + Real.log (3 * max 1 (max |β₁| |β₂|))) / ((q : ℝ) * max 1 (max |β₁| |β₂|))) =
          16 * (n : ℝ) * (N : ℝ) * L_log * (2 + Real.log (3 * max 1 (max |β₁| |β₂|))) / ((q : ℝ) * max 1 (max |β₁| |β₂|)) := by ring
      linarith only [hMaj, hSec1, hSec2, hSec3, h416]
    have hScaleLe : 16 * (n : ℝ) * (N : ℝ) * L_log ≤ S_scale := by
      have hLog2n : L_log ≤ 3 * (1 + Real.log (n : ℝ)) := by
        dsimp [L_log]; rw [Real.log_mul (by norm_num) hnPos.ne']
        have hL2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [hL2, hLogPos]
      calc 16 * (n : ℝ) * (N : ℝ) * L_log ≤ 16 * (n : ℝ) * (C_N * (n : ℝ)) * (3 * (1 + Real.log (n : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNCN (by positivity)) hLog2n (by linarith only [hLlogGe1]) (by positivity)
        _ = S_scale := by dsimp [S_scale]; ring
    have hDiv1 : ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) η‖ / S_scale ≤
        (2 + Real.log (3 * B)) / ((q : ℝ) * B) := by
      rw [div_le_iff₀ hSpos]
      calc ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) η‖
          ≤ (16 * (n : ℝ) * (N : ℝ) * L_log) * ((2 + Real.log (3 * B)) / ((q : ℝ) * B)) := by
            linarith only [hTot, show 16 * (n : ℝ) * (N : ℝ) * L_log * (2 + Real.log (3 * B)) / ((q : ℝ) * B) =
              (16 * (n : ℝ) * (N : ℝ) * L_log) * ((2 + Real.log (3 * B)) / ((q : ℝ) * B)) by ring]
        _ ≤ S_scale * ((2 + Real.log (3 * B)) / ((q : ℝ) * B)) := mul_le_mul_of_nonneg_right hScaleLe (by positivity)
        _ = ((2 + Real.log (3 * B)) / ((q : ℝ) * B)) * S_scale := mul_comm _ _
    exact pow_le_pow_left₀ (by positivity) hDiv1 (2 * k)
  have hSumRes := sum_majorArcParam_psi_pow_le (N := N) (m := 2 * k) (by omega)
    (by linarith only [hQnGe1] : 1 ≤ 2 * Q_n) (by linarith only [hQnGe1] : 1 ≤ 3 * Q_n)
    (fun η => (‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) η‖ / S_scale) ^ (2 * k))
    (fun _ => by positivity) hFbd
  have hUnscale : ∀ U : Finset (ZMod N × ZMod N),
      ∑ η ∈ U, ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) η‖ ^ (2 * k) =
      S_scale ^ (2 * k) * ∑ η ∈ U, (‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) η‖ / S_scale) ^ (2 * k) := fun U => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η _ => ?_
    rw [div_pow, mul_div_cancel₀ _ (pow_pos hSpos (2 * k)).ne']
  have hSclEq : (40 : ℝ) ^ (2 * k) * S_scale ^ (2 * k) = (1920 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k) := by
    dsimp [S_scale]; rw [← mul_pow, ← mul_pow]; congr 1; ring
  have hP0Half2 : 2 ≤ P₀ / 2 := by
    have h4 : (4 : ℝ) ≤ (P₀ : ℝ) := by linarith only [hP4, Nat.cast_nonneg (α := ℝ) K_sm]
    have : 4 ≤ P₀ := by exact_mod_cast h4
    omega
  constructor
  · rw [hUnscale]
    calc _ ≤ S_scale ^ (2 * k) * (50 * (40 : ℝ) ^ (2 * k)) := mul_le_mul_of_nonneg_left hSumRes.2.1 (by positivity)
      _ = 50 * ((40 : ℝ) ^ (2 * k) * S_scale ^ (2 * k)) := by ring
      _ = _ := by rw [hSclEq]; ring
  · rw [hUnscale]
    calc _ ≤ S_scale ^ (2 * k) * (100 * (40 : ℝ) ^ (2 * k) / ((P₀ / 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hSumRes.2.2 (P₀ / 2) hP0Half2) (by positivity)
      _ = (100 / ((P₀ / 2 : ℕ) : ℝ)) * ((40 : ℝ) ^ (2 * k) * S_scale ^ (2 * k)) := by ring
      _ = _ := by rw [hSclEq]; ring

set_option maxHeartbeats 1200000 in
/-- **Unified Single-Block Power-`k` Closure (`k ≥ 4`, Full Average + `M_low(P₀)ᶜ` Tail)**:
    Simultaneously powers **Lemma 3.8(i)** (`k ≥ 4`) and **Lemma 3.8(ii)** (`k = 9`)! -/
theorem single_block_pow_k_full_and_tail {k : ℕ} (hk : 4 ≤ k)
    {η₁ δ C_N : ℝ} (hη0 : 0 < η₁) (hη7 : η₁ < 1 / 7)
    (hδ0 : 0 < δ) (hδLe : δ ≤ min (η₁ / 4) (1 / 10)) (hCN : 4 ≤ C_N)
    (K_sm P₀ : ℕ) (hP4 : 4 * (K_sm : ℝ) + 4 ≤ (P₀ : ℝ)) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ (N : ℕ) [NeZero N],
      4 * n ≤ N → (N : ℝ) ≤ C_N * (n : ℝ) →
      ∀ (φ₁ φ₂ : ℤ × ℤ → ℂ), (∀ e, ‖φ₁ e‖ ≤ 1) → (∀ e, ‖φ₂ e‖ ≤ 1) →
      ∀ (r s : ℤ × ℤ), |(r.1 : ℝ)| ≤ (K_sm : ℝ) → |(r.2 : ℝ)| ≤ (K_sm : ℝ) →
        |(s.1 : ℝ)| ≤ (K_sm : ℝ) → |(s.2 : ℝ)| ≤ (K_sm : ℝ) →
      let B_hat := fun ξ : ZMod N × ZMod N =>
        dft2D N (embedTorusC N n (block2ModZ N n
          (K0Mod n ((n : ℝ) ^ η₁) φ₁) (K0Mod n ((n : ℝ) ^ η₁) φ₂)
          (toTorus N r) (toTorus N s))) ξ
      let T_k := ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k) / ((n : ℝ) ^ 2)
      (((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, ‖B_hat ξ‖ ^ k ≤
        (100 * (8000 * C_N) ^ (2 * k) + (10 ^ 13 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4) * T_k) ∧
      (((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ (majorArcs2DLow N P₀)ᶜ, ‖B_hat ξ‖ ^ k ≤
        (400 * (8000 * C_N) ^ (2 * k) / (P₀ : ℝ) + (10 ^ 13 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4) * T_k) := by
  have hδEta : 4 * δ ≤ η₁ := by linarith [le_trans hδLe (min_le_left _ _)]
  have hδ10 : δ ≤ 1 / 10 := le_trans hδLe (min_le_right _ _)
  have hCNPos : 0 < C_N := by linarith
  -- Gather all finite `n`-independent threshold constants via `exists_N_log_pow_le_rpow` & `exists_N_tauMax_le_rpow_loc`:
  obtain ⟨N_tau, _, hNtau⟩ := exists_N_tauMax_le_rpow_loc (δ := δ / 400) (by positivity)
  obtain ⟨N_e1, _, hNe1⟩ := exists_N_log_pow_le_rpow (C := (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) / δ ^ 4) (α := δ / 100) (by positivity) (by positivity) 6
  obtain ⟨N_e2, _, hNe2⟩ := exists_N_log_pow_le_rpow (C := (400 : ℝ) ^ (2 * k) * (10 ^ 14 : ℝ) / δ ^ 4) (α := δ / 20) (by positivity) (by positivity) (2 * k + 6)
  set N_log1 : ℕ := max 3 (Nat.ceil (Real.exp (10 / δ)) + 1)
  set N₀ : ℕ := max (max N_tau N_log1) (max N_e1 N_e2)
  refine ⟨N₀, le_trans (le_max_left 3 _) (le_trans (le_max_right N_tau _) (le_max_left _ _)),
    fun n hnGe N hNeZ h4n hNCN φ₁ φ₂ hφ₁ hφ₂ r s hr1 hr2 hs1 hs2 => ?_⟩
  intro B_hat T_k
  have hn3 : 3 ≤ n := le_trans (le_max_left 3 _) (le_trans (le_max_right N_tau _) (le_trans (le_max_left _ _) hnGe))
  have hn1 : 1 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLog1 : 10 / δ ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp (10 / δ) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (by have := le_trans (le_max_right 3 _) (le_trans (le_max_right N_tau _) (le_trans (le_max_left _ _) hnGe)); omega : Nat.ceil (Real.exp (10 / δ)) ≤ n))
    calc 10 / δ = Real.log (Real.exp (10 / δ)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith [show (0 : ℝ) < 10 / δ by positivity]
  have h1Log : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith
  have hTkPos : 0 < T_k := by dsimp [T_k]; positivity
  -- Core scales: `E_lo = n^{η₁}`, `E_max = n^{1 - δ}`, `Q_n = n^{δ/10}`, `L₁ = ⌊n^{δ/2}⌋`:
  set E_lo : ℝ := (n : ℝ) ^ η₁
  set E_max : ℝ := (n : ℝ) ^ (1 - δ)
  set Q_n : ℝ := (n : ℝ) ^ (δ / 10)
  set L₁ : ℕ := Nat.floor ((n : ℝ) ^ (δ / 2))
  have hE1 := hNe1 n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe))
  have hE2 := hNe2 n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hBasePow : ∀ {α : ℝ}, δ / 100 ≤ α → (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) / δ ^ 4 * (1 + Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) ^ α := fun hα =>
    le_trans hE1 (Real.rpow_le_rpow_of_exponent_le hnGe1 hα)
  have hNd40 : (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) / δ ^ 4 ≤ (n : ℝ) ^ (δ / 100) :=
    le_trans (by have h1 : (1 : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ 6 := one_le_pow₀ h1Log
                 exact le_mul_of_one_le_right (by positivity) h1) hE1
  have hConstBig : (10 ^ 6 : ℝ) ≤ (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) / δ ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have hδLe1 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0.le (by linarith only [hδ10])
    have hK1 : (1 : ℝ) ≤ (K_sm : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) K_sm]
    have hC1 : (1 : ℝ) ≤ C_N ^ 2 := by nlinarith only [hCN]
    have hCK : (1 : ℝ) ≤ C_N ^ 2 * ((K_sm : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hC1 hK1
    calc (10 ^ 6 : ℝ) * δ ^ 4 ≤ (10 ^ 6 : ℝ) * 1 := mul_le_mul_of_nonneg_left hδLe1 (by positivity)
      _ ≤ (10 ^ 8 : ℝ) * (C_N ^ 2 * ((K_sm : ℝ) + 1)) := by linarith only [hCK]
      _ = _ := by ring
  have hQnGe1 : 1 ≤ Q_n := Real.one_le_rpow hnGe1 (by positivity)
  have hKsmLeQn : (K_sm : ℝ) ≤ Q_n := by
    have h1 : (K_sm : ℝ) ≤ (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) / δ ^ 4 := by
      have hC1 : (1 : ℝ) ≤ (10 ^ 8 : ℝ) * C_N ^ 2 / δ ^ 4 := by
        rw [one_le_div (by positivity)]
        have hδ1 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0.le (by linarith only [hδ10])
        have hCN1 : (1 : ℝ) ≤ C_N ^ 2 := by nlinarith only [hCN]
        linarith only [hδ1, hCN1]
      calc (K_sm : ℝ) ≤ (K_sm : ℝ) + 1 := by linarith
        _ ≤ ((10 ^ 8 : ℝ) * C_N ^ 2 / δ ^ 4) * ((K_sm : ℝ) + 1) := le_mul_of_one_le_left (by positivity) hC1
        _ = _ := by ring
    exact le_trans h1 (le_trans hNd40 (Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hδ0])))
  have hElo1 : 1 ≤ E_lo := Real.one_le_rpow hnGe1 hη0.le
  have hEmax1 : 1 ≤ E_max := Real.one_le_rpow hnGe1 (by linarith only [hδ10])
  have hEmaxN : E_max ≤ (n : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnGe1 (show 1 - δ ≤ 1 by linarith only [hδ0])
  have hEloMax : E_lo + 1 ≤ E_max := by
    have hGap : 2 * E_lo ≤ E_max := by
      have hMul : E_max = E_lo * (n : ℝ) ^ (1 - δ - η₁) := by
        dsimp [E_lo, E_max]; rw [← Real.rpow_add hnPos]; congr 1; ring
      have h2Le : (2 : ℝ) ≤ (n : ℝ) ^ (1 - δ - η₁) :=
        le_trans (by linarith only [hConstBig] : (2 : ℝ) ≤ (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) / δ ^ 4)
          (le_trans hNd40 (Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hδ10, hη7])))
      rw [hMul]; nlinarith only [hElo1, h2Le]
    linarith only [hGap, hElo1]
  have h2nLeEmax2 : 2 * (n : ℝ) ≤ E_max ^ 2 := by
    have hEq : E_max ^ 2 = (n : ℝ) * (n : ℝ) ^ (1 - 2 * δ) := by
      dsimp [E_max]; rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - δ)) 2, ← Real.rpow_mul hnPos.le,
        show (1 - δ) * ((2 : ℕ) : ℝ) = 1 + (1 - 2 * δ) by push_cast; ring, Real.rpow_add hnPos, Real.rpow_one]
    have h2Le : (2 : ℝ) ≤ (n : ℝ) ^ (1 - 2 * δ) :=
      le_trans (by linarith only [hConstBig] : (2 : ℝ) ≤ (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) / δ ^ 4)
        (le_trans hNd40 (Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hδ10])))
    rw [hEq]; nlinarith only [hnPos, h2Le]
  have hQnLeN : Q_n ≤ (N : ℝ) := le_trans (Real.rpow_le_rpow_of_exponent_le hnGe1 (show δ / 10 ≤ 1 by linarith)) (by rw [Real.rpow_one]; exact_mod_cast (by omega : n ≤ N))
  have hL1Ge : (1 / 2 : ℝ) * (n : ℝ) ^ (δ / 2) ≤ (L₁ : ℝ) := by
    have hFl := Nat.sub_one_lt_floor ((n : ℝ) ^ (δ / 2))
    have h2Le : (2 : ℝ) ≤ (n : ℝ) ^ (δ / 2) :=
      le_trans (by linarith : (2 : ℝ) ≤ (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) / δ ^ 4)
        (le_trans hNd40 (Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith)))
    linarith
  have hL1Pos : 1 ≤ L₁ := by
    have h2Le : (2 : ℝ) ≤ (n : ℝ) ^ (δ / 2) :=
      le_trans (by linarith : (2 : ℝ) ≤ (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) / δ ^ 4)
        (le_trans hNd40 (Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith)))
    have h1 : (1 : ℝ) ≤ (L₁ : ℝ) := by linarith
    exact_mod_cast h1
  have h4SqrtQ : 4 * Real.sqrt Q_n ≤ (L₁ : ℝ) := by
    have hSq : Real.sqrt Q_n = (n : ℝ) ^ (δ / 20) := by
      dsimp [Q_n]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnPos.le]; congr 1; ring
    have h8 : (8 : ℝ) ≤ (n : ℝ) ^ (9 * δ / 20) :=
      le_trans (by linarith : (8 : ℝ) ≤ (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) / δ ^ 4)
        (le_trans hNd40 (Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith)))
    have hMul : 8 * (n : ℝ) ^ (δ / 20) ≤ (n : ℝ) ^ (δ / 2) := by
      rw [show (n : ℝ) ^ (δ / 2) = (n : ℝ) ^ (9 * δ / 20) * (n : ℝ) ^ (δ / 20) by rw [← Real.rpow_add hnPos]; congr 1; ring]
      exact mul_le_mul_of_nonneg_right h8 (by positivity)
    rw [hSq]; linarith
  -- Pointwise 4-term decomposition of `B_hat`:
  set R_sh := toTorus N r
  set S_sh := toTorus N s
  let A : ZMod N × ZMod N → ℝ := fun ξ =>
    ‖dft2D N (embedTorusC N n (block2ModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R_sh S_sh)) ξ‖
  let B₁ : ZMod N × ZMod N → ℝ := fun ξ => ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₁)) (ξ - R_sh)‖
  let B₂ : ZMod N × ZMod N → ℝ := fun ξ => ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₂)) (ξ - S_sh)‖
  let G₁ : ZMod N × ZMod N → ℝ := fun ξ => ‖dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ₁)) (ξ - R_sh)‖
  let G₂ : ZMod N × ZMod N → ℝ := fun ξ => ‖dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ₂)) (ξ - S_sh)‖
  let B_f : ZMod N × ZMod N → ℝ := fun ξ => max (B₁ ξ) (B₂ ξ)
  let G_f : ZMod N × ZMod N → ℝ := fun ξ => max (G₁ ξ) (G₂ ξ)
  let C_f : ZMod N × ZMod N → ℝ := fun ξ =>
    ‖dft2D N (embedTorusC N n (block2ColModZ N n (K_gtMod n E_lo E_max φ₁) (K_gtMod n E_lo E_max φ₂) R_sh S_sh)) ξ‖
  have hPtB : ∀ ξ, ‖B_hat ξ‖ ^ k ≤
      (4 : ℝ) ^ k * (A ξ ^ k + (2 : ℝ) ^ k * B_f ξ ^ k * G_f ξ ^ k + G_f ξ ^ (2 * k) + C_f ξ ^ k) := fun ξ => by
    have hId := dft2D_block2Mod_exact h4n E_lo E_max φ₁ φ₂ R_sh S_sh ξ
    have hTri : ‖B_hat ξ‖ ≤ A ξ + 2 * B_f ξ * G_f ξ + G_f ξ ^ 2 + C_f ξ := by
      dsimp only [B_hat]; rw [hId]
      have h1 := norm_sub_le (dft2D N (embedTorusC N n (block2ModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R_sh S_sh)) ξ +
        dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₁)) (ξ - R_sh) * dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ₂)) (ξ - S_sh) +
        dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ₁)) (ξ - R_sh) * dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₂)) (ξ - S_sh) +
        dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ₁)) (ξ - R_sh) * dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ₂)) (ξ - S_sh))
        (dft2D N (embedTorusC N n (block2ColModZ N n (K_gtMod n E_lo E_max φ₁) (K_gtMod n E_lo E_max φ₂) R_sh S_sh)) ξ)
      have h2 := norm_add_le (dft2D N (embedTorusC N n (block2ModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R_sh S_sh)) ξ +
        dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₁)) (ξ - R_sh) * dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ₂)) (ξ - S_sh) +
        dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ₁)) (ξ - R_sh) * dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₂)) (ξ - S_sh))
        (dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ₁)) (ξ - R_sh) * dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ₂)) (ξ - S_sh))
      have h3 := norm_add_le (dft2D N (embedTorusC N n (block2ModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R_sh S_sh)) ξ +
        dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₁)) (ξ - R_sh) * dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ₂)) (ξ - S_sh))
        (dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ₁)) (ξ - R_sh) * dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₂)) (ξ - S_sh))
      have h4 := norm_add_le (dft2D N (embedTorusC N n (block2ModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R_sh S_sh)) ξ)
        (dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₁)) (ξ - R_sh) * dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ₂)) (ξ - S_sh))
      have hm1 : B₁ ξ * G₂ ξ ≤ B_f ξ * G_f ξ := mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_left _ _))
      have hm2 : G₁ ξ * B₂ ξ ≤ B_f ξ * G_f ξ := by rw [mul_comm]; exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_left _ _))
      have hm3 : G₁ ξ * G₂ ξ ≤ G_f ξ ^ 2 := by rw [sq]; exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_left _ _))
      simp only [norm_mul] at h1 h2 h3 h4
      dsimp only [A, B₁, B₂, G₁, G₂, C_f] at hm1 hm2 hm3 ⊢
      linarith
    have hPow := le_trans (pow_le_pow_left₀ (norm_nonneg _) hTri k)
      (pow_four_add_le (norm_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (le_trans (norm_nonneg _) (le_max_left _ _)))
        (le_trans (norm_nonneg _) (le_max_left _ _))) (sq_nonneg _) (norm_nonneg _) k)
    have hEq : (2 * B_f ξ * G_f ξ) ^ k = (2 : ℝ) ^ k * B_f ξ ^ k * G_f ξ ^ k := by rw [mul_pow, mul_pow]
    have hEqG : (G_f ξ ^ 2) ^ k = G_f ξ ^ (2 * k) := by rw [← pow_mul]
    rw [hEq, hEqG] at hPow; exact hPow
  -- Global bounds on `B_f, G_f, C_f, L2_A, L4_G`:
  have hBInf : ∀ ξ, B_f ξ ≤ 12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) := fun ξ =>
    max_le (dft2D_K_leMod_Linfty_le hn1 h4n E_lo E_max hφ₁ _) (dft2D_K_leMod_Linfty_le hn1 h4n E_lo E_max hφ₂ _)
  have hLogRatio : Real.log ((n : ℝ) / E_max) = δ * Real.log (n : ℝ) := by
    have h1 : (n : ℝ) / E_max = (n : ℝ) ^ δ := by
      dsimp [E_max]; rw [div_eq_iff (Real.rpow_pos_of_pos hnPos _).ne', ← Real.rpow_add hnPos, add_sub_cancel, Real.rpow_one]
    rw [h1, Real.log_rpow hnPos]
  have hGInf : ∀ ξ, G_f ξ ≤ 24 * δ * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) := fun ξ => by
    have h1 : 1 / E_max ≤ δ * Real.log (n : ℝ) := by
      have : (1 : ℝ) / E_max ≤ 1 := div_le_one_of_le₀ hEmax1 (by positivity)
      have : (1 : ℝ) ≤ δ * Real.log (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hLog1 hδ0.le
        rw [mul_div_cancel₀ _ hδ0.ne'] at this; linarith
      linarith
    have hEach : ∀ (φ : ℤ × ℤ → ℂ) (hφ : ∀ e, ‖φ e‖ ≤ 1) (η : ZMod N × ZMod N),
        ‖dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ)) η‖ ≤ 24 * δ * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) := fun φ hφ η => by
      have hG := dft2D_K_gtMod_Linfty_le h4n hEmax1 hEmaxN (E_lo := E_lo) hφ η
      rw [hLogRatio] at hG
      calc _ ≤ 12 * (n : ℝ) ^ 2 * (2 * δ * Real.log (n : ℝ)) :=
            le_trans hG (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        _ = 24 * δ * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by ring
        _ ≤ 24 * δ * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact max_le (hEach φ₁ hφ₁ _) (hEach φ₂ hφ₂ _)
  have hGL4 : ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, G_f ξ ^ 4 ≤
      2 * (10 ^ 12 : ℝ) * δ ^ 4 * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)) ^ 4 := by
    have hPt : ∀ ξ, G_f ξ ^ 4 ≤ G₁ ξ ^ 4 + G₂ ξ ^ 4 := fun ξ => by
      have hG10 : 0 ≤ G₁ ξ := norm_nonneg _
      have hG20 : 0 ≤ G₂ ξ := norm_nonneg _
      dsimp only [G_f]; rcases max_cases (G₁ ξ) (G₂ ξ) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
        linarith [pow_nonneg hG10 4, pow_nonneg hG20 4]
    have hEach : ∀ (φ : ℤ × ℤ → ℂ) (hφ : ∀ e, ‖φ e‖ ≤ 1) (sh : ZMod N × ZMod N),
        ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, ‖dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ)) (ξ - sh)‖ ^ 4 ≤
          (10 ^ 12 : ℝ) * δ ^ 4 * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)) ^ 4 := fun φ hφ sh => by
      have hCh : ∑ ξ : ZMod N × ZMod N, ‖dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ)) (ξ - sh)‖ ^ 4 =
          ∑ η : ZMod N × ZMod N, ‖dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ)) η‖ ^ 4 :=
        Equiv.sum_comp (Equiv.subRight sh) (fun η => ‖dft2D N (embedTorusC N n (K_gtMod n E_lo E_max φ)) η‖ ^ 4)
      rw [hCh]
      have hP := L4_K_gtMod_parseval (E_lo := E_lo) hn1 h4n hEmax1 hEmaxN h2nLeEmax2 hφ
      rw [hLogRatio] at hP
      have h1dL : 1 + δ * Real.log (n : ℝ) ≤ 2 * δ * (1 + Real.log (n : ℝ)) := by
        have h1 : 1 ≤ δ * Real.log (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hLog1 hδ0.le; rw [mul_div_cancel₀ _ hδ0.ne'] at this; linarith
        linarith [show 0 ≤ 2 * δ by positivity]
      have hPow4 : (1 + δ * Real.log (n : ℝ)) ^ 4 ≤ 16 * δ ^ 4 * (1 + Real.log (n : ℝ)) ^ 4 := by
        have h := pow_le_pow_left₀ (by positivity) h1dL 4
        linarith [show (2 * δ * (1 + Real.log (n : ℝ))) ^ 4 = 16 * δ ^ 4 * (1 + Real.log (n : ℝ)) ^ 4 by ring]
      have h576 : 576 * (n : ℝ) ^ 6 / E_max ^ 2 ≤ (10 ^ 11 : ℝ) * δ ^ 4 * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)) ^ 4 := by
        have hInvE : 576 / E_max ^ 2 ≤ (10 ^ 11 : ℝ) * δ ^ 4 := by
          rw [div_le_iff₀ (sq_pos_of_pos (by positivity))]
          have h576Le : (576 : ℝ) / δ ^ 4 ≤ E_max ^ 2 := by
            have h1 : (576 : ℝ) / δ ^ 4 ≤ (n : ℝ) ^ (δ / 100) :=
              le_trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]
                           have hC1 : (1 : ℝ) ≤ C_N ^ 2 * ((K_sm : ℝ) + 1) :=
                             one_le_mul_of_one_le_of_one_le (by nlinarith only [hCN]) (by linarith only [Nat.cast_nonneg (α := ℝ) K_sm])
                           have hMul1 : (576 : ℝ) ≤ (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) := by
                             linarith only [hC1, show (10 ^ 8 : ℝ) * C_N ^ 2 * ((K_sm : ℝ) + 1) = (10 ^ 8 : ℝ) * (C_N ^ 2 * ((K_sm : ℝ) + 1)) by ring]
                           exact mul_le_mul_of_nonneg_right hMul1 (by positivity)) hNd40
            have h2 : (n : ℝ) ^ (δ / 100) ≤ (n : ℝ) ^ (2 - 2 * δ) := Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith)
            have hE2Eq : E_max ^ 2 = (n : ℝ) ^ (2 - 2 * δ) := by
              dsimp [E_max]; rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - δ)) 2, ← Real.rpow_mul hnPos.le]; congr 1; push_cast; ring
            rw [hE2Eq]; exact le_trans h1 h2
          have hMul := (div_le_iff₀ (by positivity)).mp h576Le
          have hNN : (0 : ℝ) ≤ δ ^ 4 * E_max ^ 2 := by positivity
          linarith only [hMul, hNN, show (10 ^ 11 : ℝ) * δ ^ 4 * E_max ^ 2 = (10 ^ 11 : ℝ) * (δ ^ 4 * E_max ^ 2) by ring,
            show E_max ^ 2 * δ ^ 4 = δ ^ 4 * E_max ^ 2 by ring]
        have h1Pow : (1 : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ 4 := one_le_pow₀ h1Log
        calc 576 * (n : ℝ) ^ 6 / E_max ^ 2 = (576 / E_max ^ 2) * (n : ℝ) ^ 6 := by ring
          _ ≤ ((10 ^ 11 : ℝ) * δ ^ 4) * (n : ℝ) ^ 6 := mul_le_mul_of_nonneg_right hInvE (by positivity)
          _ ≤ ((10 ^ 11 : ℝ) * δ ^ 4 * (n : ℝ) ^ 6) * (1 + Real.log (n : ℝ)) ^ 4 :=
              le_mul_of_one_le_right (by positivity) h1Pow
          _ = _ := by ring
      have hSecond : 50000000000 * (n : ℝ) ^ 6 * (1 + δ * Real.log (n : ℝ)) ^ 4 ≤
          8 * (10 ^ 11 : ℝ) * δ ^ 4 * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)) ^ 4 := by
        calc _ ≤ 50000000000 * (n : ℝ) ^ 6 * (16 * δ ^ 4 * (1 + Real.log (n : ℝ)) ^ 4) :=
              mul_le_mul_of_nonneg_left hPow4 (by positivity)
          _ = 8 * (10 ^ 11 : ℝ) * δ ^ 4 * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)) ^ 4 := by ring
      have hNonneg : 0 ≤ δ ^ 4 * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)) ^ 4 := by positivity
      linarith only [hP, h576, hSecond, hNonneg]
    calc ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, G_f ξ ^ 4
        ≤ ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, (G₁ ξ ^ 4 + G₂ ξ ^ 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => hPt ξ) (by positivity)
      _ = ((1 : ℝ) / ((N : ℝ) ^ 2)) * (∑ ξ, G₁ ξ ^ 4) + ((1 : ℝ) / ((N : ℝ) ^ 2)) * (∑ ξ, G₂ ξ ^ 4) := by
          rw [Finset.sum_add_distrib, mul_add]
      _ ≤ _ := by linarith [hEach φ₁ hφ₁ R_sh, hEach φ₂ hφ₂ S_sh]
  -- Bound Term 2 (`4^k * 2^k * B^k * G^k`), Term 3 (`4^k * G^{2k}`), Term 4 (`4^k * C^k`) globally on ALL of `𝕋_N²`:
  have hTerm2 : ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, (4 : ℝ) ^ k * ((2 : ℝ) ^ k * B_f ξ ^ k * G_f ξ ^ k) ≤
      2 * (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4 * T_k := by
    have hSplitG : ∀ ξ, G_f ξ ^ k = G_f ξ ^ (k - 4) * G_f ξ ^ 4 := fun ξ => by rw [← pow_add, Nat.sub_add_cancel hk]
    have hCoef : (4 : ℝ) ^ k * (2 : ℝ) ^ k * (12 : ℝ) ^ k * (24 : ℝ) ^ (k - 4) ≤ (200 : ℝ) ^ (2 * k) := by
      have h24 : (24 : ℝ) ^ (k - 4) ≤ (24 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 4)
      calc (4 : ℝ) ^ k * (2 : ℝ) ^ k * (12 : ℝ) ^ k * (24 : ℝ) ^ (k - 4)
          ≤ (4 : ℝ) ^ k * (2 : ℝ) ^ k * (12 : ℝ) ^ k * (24 : ℝ) ^ k := mul_le_mul_of_nonneg_left h24 (by positivity)
        _ = (2304 : ℝ) ^ k := by rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
        _ ≤ (40000 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
        _ = (200 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
    have hδPow : δ ^ (k - 4) * δ ^ 4 ≤ δ ^ 4 := by
      have h1 : δ ^ (k - 4) ≤ 1 := pow_le_one₀ hδ0.le (by linarith only [hδ10])
      simpa using mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ δ ^ 4 by positivity)
    have hPt : ∀ ξ, (4 : ℝ) ^ k * ((2 : ℝ) ^ k * B_f ξ ^ k * G_f ξ ^ k) ≤
        ((4 : ℝ) ^ k * (2 : ℝ) ^ k * (12 : ℝ) ^ k * (24 : ℝ) ^ (k - 4) * δ ^ (k - 4) *
          ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k - 4)) * G_f ξ ^ 4 := fun ξ => by
      rw [hSplitG ξ]
      have hBk : B_f ξ ^ k ≤ (12 : ℝ) ^ k * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ k := by
        have := pow_le_pow_left₀ (le_trans (norm_nonneg _) (le_max_left _ _)) (hBInf ξ) k
        linarith [show (12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ k = (12 : ℝ) ^ k * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ k by rw [← mul_pow]; congr 1; ring]
      have hGk : G_f ξ ^ (k - 4) ≤ (24 : ℝ) ^ (k - 4) * δ ^ (k - 4) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (k - 4) := by
        have := pow_le_pow_left₀ (le_trans (norm_nonneg _) (le_max_left _ _)) (hGInf ξ) (k - 4)
        linarith [show (24 * δ * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (k - 4) =
            (24 : ℝ) ^ (k - 4) * δ ^ (k - 4) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (k - 4) by rw [← mul_pow, ← mul_pow]; congr 1; ring]
      have hPAdd : ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ k * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (k - 4) =
          ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k - 4) := by rw [← pow_add]; congr 1; omega
      have hMul := mul_le_mul hBk hGk (pow_nonneg (le_trans (norm_nonneg _) (le_max_left _ _)) _) (by positivity)
      calc (4 : ℝ) ^ k * ((2 : ℝ) ^ k * B_f ξ ^ k * (G_f ξ ^ (k - 4) * G_f ξ ^ 4))
          = ((4 : ℝ) ^ k * (2 : ℝ) ^ k * (B_f ξ ^ k * G_f ξ ^ (k - 4))) * G_f ξ ^ 4 := by ring
        _ ≤ ((4 : ℝ) ^ k * (2 : ℝ) ^ k * ((12 : ℝ) ^ k * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ k *
              ((24 : ℝ) ^ (k - 4) * δ ^ (k - 4) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (k - 4)))) * G_f ξ ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMul (by positivity)) (by positivity)
        _ = ((4 : ℝ) ^ k * (2 : ℝ) ^ k * (12 : ℝ) ^ k * (24 : ℝ) ^ (k - 4) * δ ^ (k - 4) *
              (((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ k * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (k - 4))) * G_f ξ ^ 4 := by ring
        _ = _ := by rw [hPAdd]
    have hScl : ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k - 4) * ((n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)) ^ 4) = T_k := by
      dsimp only [T_k]
      have h1 : (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)) ^ 4 = ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 4 / ((n : ℝ) ^ 2) := by
        rw [mul_pow, ← pow_mul]; field_simp [hnPos.ne']
      rw [h1, mul_div_assoc', ← pow_add, Nat.sub_add_cancel (by omega : 4 ≤ 2 * k)]
    calc _ ≤ ((4 : ℝ) ^ k * (2 : ℝ) ^ k * (12 : ℝ) ^ k * (24 : ℝ) ^ (k - 4) * δ ^ (k - 4) *
                ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k - 4)) *
              (((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, G_f ξ ^ 4) := by
            set c2 := (4 : ℝ) ^ k * (2 : ℝ) ^ k * (12 : ℝ) ^ k * (24 : ℝ) ^ (k - 4) * δ ^ (k - 4) *
                ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k - 4)
            have hRhs : c2 * (((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, G_f ξ ^ 4) =
                ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, c2 * G_f ξ ^ 4 := by
              rw [← Finset.mul_sum]; ring
            rw [hRhs]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => hPt ξ) (by positivity)
      _ ≤ ((4 : ℝ) ^ k * (2 : ℝ) ^ k * (12 : ℝ) ^ k * (24 : ℝ) ^ (k - 4) * δ ^ (k - 4) *
                ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k - 4)) *
              (2 * (10 ^ 12 : ℝ) * δ ^ 4 * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)) ^ 4) :=
            mul_le_mul_of_nonneg_left hGL4 (by positivity)
      _ = 2 * (10 ^ 12 : ℝ) * ((4 : ℝ) ^ k * (2 : ℝ) ^ k * (12 : ℝ) ^ k * (24 : ℝ) ^ (k - 4)) * (δ ^ (k - 4) * δ ^ 4) *
            (((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k - 4) * ((n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)) ^ 4)) := by ring
      _ ≤ 2 * (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4 * T_k := by
            rw [hScl]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hCoef (by positivity)) hδPow (by positivity) (by positivity)) hTkPos.le
  have hTerm3 : ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, (4 : ℝ) ^ k * G_f ξ ^ (2 * k) ≤
      2 * (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4 * T_k := by
    have hSplitG : ∀ ξ, G_f ξ ^ (2 * k) = G_f ξ ^ (2 * k - 4) * G_f ξ ^ 4 := fun ξ => by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hCoef : (4 : ℝ) ^ k * (24 : ℝ) ^ (2 * k - 4) ≤ (200 : ℝ) ^ (2 * k) := by
      have h1 : (24 : ℝ) ^ (2 * k - 4) ≤ (24 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ 4)
      have h2 : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
      calc (4 : ℝ) ^ k * (24 : ℝ) ^ (2 * k - 4) ≤ (2 : ℝ) ^ (2 * k) * (24 : ℝ) ^ (2 * k) := by rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (48 : ℝ) ^ (2 * k) := by rw [← mul_pow]; norm_num
        _ ≤ (200 : ℝ) ^ (2 * k) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hδPow : δ ^ (2 * k - 4) * δ ^ 4 ≤ δ ^ 4 := by
      have h1 : δ ^ (2 * k - 4) ≤ 1 := pow_le_one₀ hδ0.le (by linarith only [hδ10])
      simpa using mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ δ ^ 4 by positivity)
    have hPt : ∀ ξ, (4 : ℝ) ^ k * G_f ξ ^ (2 * k) ≤
        ((4 : ℝ) ^ k * (24 : ℝ) ^ (2 * k - 4) * δ ^ (2 * k - 4) *
          ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k - 4)) * G_f ξ ^ 4 := fun ξ => by
      rw [hSplitG ξ]
      have hGk := pow_le_pow_left₀ (le_trans (norm_nonneg _) (le_max_left _ _)) (hGInf ξ) (2 * k - 4)
      have hEq : (24 * δ * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k - 4) =
          (24 : ℝ) ^ (2 * k - 4) * δ ^ (2 * k - 4) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k - 4) := by
        rw [← mul_pow, ← mul_pow]; congr 1; ring
      rw [hEq] at hGk
      calc (4 : ℝ) ^ k * (G_f ξ ^ (2 * k - 4) * G_f ξ ^ 4) = ((4 : ℝ) ^ k * G_f ξ ^ (2 * k - 4)) * G_f ξ ^ 4 := by ring
        _ ≤ ((4 : ℝ) ^ k * ((24 : ℝ) ^ (2 * k - 4) * δ ^ (2 * k - 4) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k - 4))) * G_f ξ ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGk (by positivity)) (by positivity)
        _ = _ := by ring
    have hScl : ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k - 4) * ((n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)) ^ 4) = T_k := by
      dsimp only [T_k]
      have h1 : (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)) ^ 4 = ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 4 / ((n : ℝ) ^ 2) := by
        rw [mul_pow, ← pow_mul]; field_simp [hnPos.ne']
      rw [h1, mul_div_assoc', ← pow_add, Nat.sub_add_cancel (by omega : 4 ≤ 2 * k)]
    calc _ ≤ ((4 : ℝ) ^ k * (24 : ℝ) ^ (2 * k - 4) * δ ^ (2 * k - 4) *
                ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k - 4)) *
              (((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, G_f ξ ^ 4) := by
            set c3 := (4 : ℝ) ^ k * (24 : ℝ) ^ (2 * k - 4) * δ ^ (2 * k - 4) *
                ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k - 4)
            have hRhs : c3 * (((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, G_f ξ ^ 4) =
                ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, c3 * G_f ξ ^ 4 := by
              rw [← Finset.mul_sum]; ring
            rw [hRhs]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => hPt ξ) (by positivity)
      _ ≤ ((4 : ℝ) ^ k * (24 : ℝ) ^ (2 * k - 4) * δ ^ (2 * k - 4) *
                ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k - 4)) *
              (2 * (10 ^ 12 : ℝ) * δ ^ 4 * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)) ^ 4) :=
            mul_le_mul_of_nonneg_left hGL4 (by positivity)
      _ = 2 * (10 ^ 12 : ℝ) * ((4 : ℝ) ^ k * (24 : ℝ) ^ (2 * k - 4)) * (δ ^ (2 * k - 4) * δ ^ 4) *
            (((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k - 4) * ((n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)) ^ 4)) := by ring
      _ ≤ 2 * (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4 * T_k := by
            rw [hScl]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hCoef (by positivity)) hδPow (by positivity) (by positivity)) hTkPos.le
  have hTerm4 : ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, (4 : ℝ) ^ k * C_f ξ ^ k ≤
      (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4 * T_k := by
    have hCInf : ∀ ξ, C_f ξ ≤ 48 * (n : ℝ) ^ (2 + 2 * δ) := fun ξ => by
      have h1 := Linfty_block2GtColMod_le (E_lo := E_lo) hn1 h4n hEmax1 hφ₁ hφ₂ R_sh S_sh ξ
      have hEq : 48 * (n : ℝ) ^ 4 / E_max ^ 2 = 48 * (n : ℝ) ^ (2 + 2 * δ) := by
        dsimp [E_max]; rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - δ)) 2, ← Real.rpow_mul hnPos.le,
          div_eq_iff (Real.rpow_pos_of_pos hnPos _).ne', mul_assoc, ← Real.rpow_add hnPos,
          show 2 + 2 * δ + (1 - δ) * ((2 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      rwa [hEq] at h1
    have hPowSav : (192 : ℝ) ^ k * (n : ℝ) ^ ((2 + 2 * δ) * (k : ℝ)) ≤ δ ^ 4 * ((n : ℝ) ^ (4 * k - 2)) := by
      have hExp : (2 + 2 * δ) * (k : ℝ) + δ / 20 ≤ ((4 * k - 2 : ℕ) : ℝ) := by
        have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        rw [Nat.cast_sub (by omega : 2 ≤ 4 * k)]; push_cast; nlinarith only [hkR, hδ10]
      have hC1 : (192 : ℝ) ^ k / δ ^ 4 ≤ (n : ℝ) ^ (δ / 20) := by
        have h192 : (192 : ℝ) ^ k ≤ (400 : ℝ) ^ (2 * k) * (10 ^ 14 : ℝ) := by
          have : (192 : ℝ) ^ k ≤ (400 : ℝ) ^ (2 * k) := le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
            (pow_le_pow_right₀ (by norm_num) (by omega))
          linarith [show (0 : ℝ) ≤ (400 : ℝ) ^ (2 * k) by positivity]
        have hL1p : (1 : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ (2 * k + 6) := one_le_pow₀ h1Log
        have hLe : (192 : ℝ) ^ k / δ ^ 4 ≤ (400 : ℝ) ^ (2 * k) * (10 ^ 14 : ℝ) / δ ^ 4 * (1 + Real.log (n : ℝ)) ^ (2 * k + 6) :=
          le_trans (div_le_div_of_nonneg_right h192 (by positivity)) (le_mul_of_one_le_right (by positivity) hL1p)
        exact le_trans hLe hE2
      have hMul := (div_le_iff₀ (by positivity)).mp hC1
      calc (192 : ℝ) ^ k * (n : ℝ) ^ ((2 + 2 * δ) * (k : ℝ))
          ≤ (δ ^ 4 * (n : ℝ) ^ (δ / 20)) * (n : ℝ) ^ ((2 + 2 * δ) * (k : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = δ ^ 4 * (n : ℝ) ^ ((2 + 2 * δ) * (k : ℝ) + δ / 20) := by rw [mul_assoc, ← Real.rpow_add hnPos, add_comm (δ / 20)]
        _ ≤ δ ^ 4 * (n : ℝ) ^ (((4 * k - 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnGe1 hExp) (by positivity)
        _ = δ ^ 4 * ((n : ℝ) ^ (4 * k - 2)) := by rw [Real.rpow_natCast]
    have hTkGe : (n : ℝ) ^ (4 * k - 2) ≤ T_k := by
      dsimp only [T_k]; rw [mul_pow, ← pow_mul, mul_div_right_comm]
      have hDiv : (n : ℝ) ^ (2 * (2 * k)) / (n : ℝ) ^ 2 = (n : ℝ) ^ (4 * k - 2) := by
        rw [div_eq_iff (sq_pos_of_pos hnPos).ne', ← pow_add]; congr 1; omega
      rw [hDiv]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1Log)
    have hCard : ((Finset.univ : Finset (ZMod N × ZMod N)).card : ℝ) = (N : ℝ) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
    calc _ ≤ ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ _ξ : ZMod N × ZMod N, (192 : ℝ) ^ k * (n : ℝ) ^ ((2 + 2 * δ) * (k : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (by positivity)
            have hP := pow_le_pow_left₀ (norm_nonneg _) (hCInf ξ) k
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (2 + 2 * δ)) k, ← Real.rpow_mul hnPos.le] at hP
            calc (4 : ℝ) ^ k * C_f ξ ^ k ≤ (4 : ℝ) ^ k * ((48 : ℝ) ^ k * (n : ℝ) ^ ((2 + 2 * δ) * (k : ℝ))) :=
                  mul_le_mul_of_nonneg_left hP (by positivity)
              _ = (192 : ℝ) ^ k * (n : ℝ) ^ ((2 + 2 * δ) * (k : ℝ)) := by rw [← mul_assoc, ← mul_pow]; norm_num
      _ = (192 : ℝ) ^ k * (n : ℝ) ^ ((2 + 2 * δ) * (k : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hCard]; field_simp [hNPos.ne']
      _ ≤ δ ^ 4 * T_k := le_trans hPowSav (mul_le_mul_of_nonneg_left hTkGe (by positivity))
      _ ≤ (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4 * T_k := by
            have hBig : (1 : ℝ) ≤ (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) :=
              one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
            calc δ ^ 4 * T_k = 1 * (δ ^ 4 * T_k) := (one_mul _).symm
              _ ≤ ((10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k)) * (δ ^ 4 * T_k) := mul_le_mul_of_nonneg_right hBig (by positivity)
              _ = _ := by ring
  -- Now bound Term 1 (`4^k * A^k`) on Minor Arcs `M(2 Q_n)ᶜ` (common to BOTH Full & Tail!) and Major Arcs `M(2 Q_n)`:
  set M2Q := majorArcs2D N (2 * Q_n)
  have hMinorA : ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ M2Qᶜ, (4 : ℝ) ^ k * A ξ ^ k ≤
      (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4 * T_k := by
    -- Minor-arc `L^∞` cap `m_B ≤ n^{2 - δ/25}`, `m_A ≤ n^{4 - δ/15}`:
    have hmB : ∀ ξ ∉ M2Q, B₁ ξ ≤ (n : ℝ) ^ (2 - δ / 25) ∧ B₂ ξ ≤ (n : ℝ) ^ (2 - δ / 25) := fun ξ hNotM =>
      ⟨minorArc_K_leMod_Linfty_step hn1 h4n hη0 hδ0 hδEta hδ10 hCN hNCN hE1 hLogPos hKsmLeQn hEloMax hL1Ge hL1Pos h4SqrtQ hQnLeN φ₁ hφ₁ r hr1 hr2 hNotM,
       minorArc_K_leMod_Linfty_step hn1 h4n hη0 hδ0 hδEta hδ10 hCN hNCN hE1 hLogPos hKsmLeQn hEloMax hL1Ge hL1Pos h4SqrtQ hQnLeN φ₂ hφ₂ s hs1 hs2 hNotM⟩
    have hmA : ∀ ξ ∉ M2Q, A ξ ≤ 2 * (n : ℝ) ^ (4 - 2 * δ / 25) := fun ξ hNotM => by
      have hId := dft2D_block2LeMod_exact h4n E_lo E_max φ₁ φ₂ R_sh S_sh ξ
      have hCol := Linfty_block2LeColMod_le (E_max := E_max) hn1 h4n hElo1 hφ₁ hφ₂ R_sh S_sh ξ
      have hB := hmB ξ hNotM
      have hTri : A ξ ≤ B₁ ξ * B₂ ξ + 48 * (n : ℝ) ^ 4 / E_lo ^ 2 := by
        dsimp only [A, B₁, B₂]; rw [hId]
        have hSub := norm_sub_le (dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₁)) (ξ - R_sh) *
            dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₂)) (ξ - S_sh))
          (dft2D N (embedTorusC N n (block2ColModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R_sh S_sh)) ξ)
        rw [norm_mul] at hSub; linarith only [hSub, hCol]
      have hProd : B₁ ξ * B₂ ξ ≤ (n : ℝ) ^ (4 - 2 * δ / 25) := by
        calc B₁ ξ * B₂ ξ ≤ (n : ℝ) ^ (2 - δ / 25) * (n : ℝ) ^ (2 - δ / 25) :=
              mul_le_mul hB.1 hB.2 (norm_nonneg _) (by positivity)
          _ = (n : ℝ) ^ (4 - 2 * δ / 25) := by rw [← Real.rpow_add hnPos]; congr 1; ring
      have hColLe : 48 * (n : ℝ) ^ 4 / E_lo ^ 2 ≤ (n : ℝ) ^ (4 - 2 * δ / 25) := by
        have hE : (n : ℝ) ^ 4 / E_lo ^ 2 = (n : ℝ) ^ (4 - 2 * η₁) := by
          dsimp [E_lo]; rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_natCast ((n : ℝ) ^ η₁) 2,
            ← Real.rpow_mul hnPos.le, ← Real.rpow_sub hnPos]; congr 1; push_cast; ring
        have h48 : (48 : ℝ) ≤ (n : ℝ) ^ (δ / 100) := le_trans (by linarith only [hConstBig]) hNd40
        calc 48 * (n : ℝ) ^ 4 / E_lo ^ 2 = 48 * ((n : ℝ) ^ 4 / E_lo ^ 2) := by ring
          _ ≤ (n : ℝ) ^ (δ / 100) * (n : ℝ) ^ (4 - 2 * η₁) := by rw [hE]; exact mul_le_mul_of_nonneg_right h48 (by positivity)
          _ = (n : ℝ) ^ (4 - 2 * η₁ + δ / 100) := by rw [← Real.rpow_add hnPos]; congr 1; ring
          _ ≤ (n : ℝ) ^ (4 - 2 * δ / 25) := Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hδEta, hδ0])
      linarith only [hTri, hProd, hColLe]
    have hL2A : ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, A ξ ^ 2 ≤
        (10 ^ 13 : ℝ) * (n : ℝ) ^ (6 + δ / 50) * (1 + Real.log (n : ℝ)) ^ 4 := by
      set K_cl : ℕ := Nat.clog 2 (8 * n)
      have hKcl : 2 * (4 * n) ≤ 2 ^ K_cl := by
        simpa [show 2 * (4 * n) = 8 * n by ring] using Nat.le_pow_clog (by omega : 1 < 2) (8 * n)
      have hKcl1 : 1 ≤ K_cl := Nat.clog_pos (by omega : 1 < 2) (by omega : 1 < 8 * n)
      have hKclLe : (K_cl : ℝ) ≤ 15 * (1 + Real.log (n : ℝ)) := by
        have hLog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have hExpNeg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
          rw [Real.exp_neg] at hExpNeg
          have hExpHalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hPos := Real.exp_pos (1 / 2 : ℝ)
            have hMul := mul_le_mul_of_nonneg_right hExpNeg hPos.le
            rw [inv_mul_cancel₀ hPos.ne'] at hMul; linarith
          calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
            _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hExpHalf
        have hPredLt : 2 ^ (K_cl - 1) < 8 * n := by
          by_contra hGe; push Not at hGe
          have hClog := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hGe
          omega
        have hPredR : ((2 : ℝ) ^ (K_cl - 1)) ≤ 8 * (n : ℝ) := by exact_mod_cast hPredLt.le
        have hLogPred := Real.log_le_log (by positivity) hPredR
        rw [Real.log_pow, Real.log_mul (by norm_num) hnPos.ne'] at hLogPred
        have hLog8 : Real.log 8 ≤ 7 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
        have hSub : ((K_cl - 1 : ℕ) : ℝ) = (K_cl : ℝ) - 1 := by rw [Nat.cast_sub hKcl1, Nat.cast_one]
        rw [hSub] at hLogPred
        have hHalf : ((K_cl : ℝ) - 1) * (1 / 2) ≤ ((K_cl : ℝ) - 1) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hLog2 (by have hK1R : (1 : ℝ) ≤ (K_cl : ℝ) := Nat.one_le_cast.mpr hKcl1; linarith only [hK1R])
        linarith only [hLogPred, hLog8, hHalf, hLogPos]
      have hKcl4 : (K_cl : ℝ) ^ 4 ≤ 50625 * (1 + Real.log (n : ℝ)) ^ 4 := by
        have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hKclLe 4
        linarith only [h, show (15 * (1 + Real.log (n : ℝ))) ^ 4 = 50625 * (1 + Real.log (n : ℝ)) ^ 4 by ring]
      have hP := L2_block2LeMod_parseval hn1 h4n hKcl E_lo E_max hφ₁ hφ₂ R_sh S_sh
      have hTau : (tauMax (4 * (4 * n) ^ 2) : ℝ) ≤ (64 * (n : ℝ) ^ 2) ^ (δ / 400) := by
        have hGe : N_tau ≤ 4 * (4 * n) ^ 2 := by
          have h1 : N_tau ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnGe
          have h2 : n ≤ 4 * (4 * n) ^ 2 := by nlinarith only [hn1]
          exact le_trans h1 h2
        have hEq64 : ((4 * (4 * n) ^ 2 : ℕ) : ℝ) = 64 * (n : ℝ) ^ 2 := by push_cast; ring
        have hT := hNtau (4 * (4 * n) ^ 2) hGe
        rwa [hEq64] at hT
      have hTauSq : (tauMax (4 * (4 * n) ^ 2) : ℝ) ^ 2 ≤ 64 * (n : ℝ) ^ (δ / 50) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hTau 2
        rw [← Real.rpow_natCast ((64 * (n : ℝ) ^ 2) ^ (δ / 400)) 2, ← Real.rpow_mul (by positivity),
            Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hnPos.le] at h1
        have h64p : (64 : ℝ) ^ (δ / 400 * ((2 : ℕ) : ℝ)) ≤ 64 := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 64)
            (show δ / 400 * ((2 : ℕ) : ℝ) ≤ 1 by push_cast; linarith only [hδ10])
        have hNp : (n : ℝ) ^ (((2 : ℕ) : ℝ) * (δ / 400 * ((2 : ℕ) : ℝ))) ≤ (n : ℝ) ^ (δ / 50) :=
          Real.rpow_le_rpow_of_exponent_le hnGe1 (by push_cast; linarith only [hδ0])
        exact le_trans h1 (mul_le_mul h64p hNp (by positivity) (by norm_num))
      have hPow6 : (n : ℝ) ^ (δ / 50) * (n : ℝ) ^ 6 = (n : ℝ) ^ (6 + δ / 50) := by
        rw [← Real.rpow_natCast (n : ℝ) 6, ← Real.rpow_add hnPos]; congr 1; push_cast; ring
      calc ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, A ξ ^ 2
          ≤ (16 * (n : ℝ) ^ 2) * (250 * (n : ℝ) ^ 2 * (K_cl : ℝ) ^ 2 * (tauMax (4 * (4 * n) ^ 2) : ℝ)) ^ 2 := hP
        _ = (10 ^ 6 : ℝ) * (tauMax (4 * (4 * n) ^ 2) : ℝ) ^ 2 * (n : ℝ) ^ 6 * (K_cl : ℝ) ^ 4 := by ring
        _ ≤ (10 ^ 6 : ℝ) * (64 * (n : ℝ) ^ (δ / 50)) * (n : ℝ) ^ 6 * (50625 * (1 + Real.log (n : ℝ)) ^ 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTauSq (by positivity)) (by positivity))
              hKcl4 (by positivity) (by positivity)
        _ = 3240000000000 * ((n : ℝ) ^ (δ / 50) * (n : ℝ) ^ 6) * (1 + Real.log (n : ℝ)) ^ 4 := by ring
        _ ≤ (10 ^ 13 : ℝ) * (n : ℝ) ^ (6 + δ / 50) * (1 + Real.log (n : ℝ)) ^ 4 := by
            rw [hPow6]
            have hPos : 0 ≤ (n : ℝ) ^ (6 + δ / 50) * (1 + Real.log (n : ℝ)) ^ 4 := by positivity
            linarith only [hPos, show (3240000000000 : ℝ) * (n : ℝ) ^ (6 + δ / 50) * (1 + Real.log (n : ℝ)) ^ 4 =
              3240000000000 * ((n : ℝ) ^ (6 + δ / 50) * (1 + Real.log (n : ℝ)) ^ 4) by ring,
              show (10 ^ 13 : ℝ) * (n : ℝ) ^ (6 + δ / 50) * (1 + Real.log (n : ℝ)) ^ 4 =
              (10 ^ 13 : ℝ) * ((n : ℝ) ^ (6 + δ / 50) * (1 + Real.log (n : ℝ)) ^ 4) by ring]
    have hSplitA : ∀ ξ, A ξ ^ k = A ξ ^ (k - 2) * A ξ ^ 2 := fun ξ => by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hTkGe : (n : ℝ) ^ (4 * k - 2) ≤ T_k := by
      dsimp only [T_k]; rw [mul_pow, ← pow_mul, mul_div_right_comm]
      have hDiv : (n : ℝ) ^ (2 * (2 * k)) / (n : ℝ) ^ 2 = (n : ℝ) ^ (4 * k - 2) := by
        rw [div_eq_iff (sq_pos_of_pos hnPos).ne', ← pow_add]; congr 1; omega
      rw [hDiv]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1Log)
    have hMainSav : (4 : ℝ) ^ k * (2 : ℝ) ^ (k - 2) * (10 ^ 13 : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 *
        (n : ℝ) ^ ((4 - 2 * δ / 25) * ((k - 2 : ℕ) : ℝ) + (6 + δ / 50)) ≤ δ ^ 4 * (n : ℝ) ^ (4 * k - 2) := by
      have hExp : (4 - 2 * δ / 25) * ((k - 2 : ℕ) : ℝ) + (6 + δ / 50) + δ / 20 ≤ ((4 * k - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 2 ≤ 4 * k)]; push_cast
        have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith only [hkR, hδ0]
      have hC : (4 : ℝ) ^ k * (2 : ℝ) ^ (k - 2) * (10 ^ 13 : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 / δ ^ 4 ≤ (n : ℝ) ^ (δ / 20) := by
        have h1 : (4 : ℝ) ^ k * (2 : ℝ) ^ (k - 2) * (10 ^ 13 : ℝ) ≤ (400 : ℝ) ^ (2 * k) * (10 ^ 14 : ℝ) := by
          have h2 : (2 : ℝ) ^ (k - 2) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 2)
          have h8 : (4 : ℝ) ^ k * (2 : ℝ) ^ (k - 2) ≤ (8 : ℝ) ^ k :=
            le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) (by rw [← mul_pow]; norm_num)
          have h8b : (8 : ℝ) ^ k ≤ (400 : ℝ) ^ (2 * k) :=
            le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (pow_le_pow_right₀ (by norm_num) (by omega))
          have hPos4 : (0 : ℝ) ≤ (400 : ℝ) ^ (2 * k) := by positivity
          linarith only [h8, h8b, hPos4]
        have hL : (1 + Real.log (n : ℝ)) ^ 4 ≤ (1 + Real.log (n : ℝ)) ^ (2 * k + 6) := pow_le_pow_right₀ h1Log (by omega)
        calc _ = ((4 : ℝ) ^ k * (2 : ℝ) ^ (k - 2) * (10 ^ 13 : ℝ) / δ ^ 4) * (1 + Real.log (n : ℝ)) ^ 4 := by ring
          _ ≤ ((400 : ℝ) ^ (2 * k) * (10 ^ 14 : ℝ) / δ ^ 4) * (1 + Real.log (n : ℝ)) ^ (2 * k + 6) :=
              mul_le_mul (div_le_div_of_nonneg_right h1 (by positivity)) hL (by positivity) (by positivity)
          _ ≤ (n : ℝ) ^ (δ / 20) := hE2
      have hMul := (div_le_iff₀ (by positivity)).mp hC
      calc _ ≤ (δ ^ 4 * (n : ℝ) ^ (δ / 20)) * (n : ℝ) ^ ((4 - 2 * δ / 25) * ((k - 2 : ℕ) : ℝ) + (6 + δ / 50)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = δ ^ 4 * (n : ℝ) ^ ((4 - 2 * δ / 25) * ((k - 2 : ℕ) : ℝ) + (6 + δ / 50) + δ / 20) := by
            rw [mul_assoc, ← Real.rpow_add hnPos, add_comm (δ / 20)]
        _ ≤ δ ^ 4 * (n : ℝ) ^ (((4 * k - 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnGe1 hExp) (by positivity)
        _ = δ ^ 4 * (n : ℝ) ^ (4 * k - 2) := by rw [Real.rpow_natCast]
    calc ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ M2Qᶜ, (4 : ℝ) ^ k * A ξ ^ k
        ≤ ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ M2Qᶜ, ((4 : ℝ) ^ k * (2 * (n : ℝ) ^ (4 - 2 * δ / 25)) ^ (k - 2)) * A ξ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ hξ => ?_) (by positivity)
          rw [hSplitA ξ]
          have hP := pow_le_pow_left₀ (norm_nonneg _) (hmA ξ (Finset.mem_compl.mp hξ)) (k - 2)
          calc (4 : ℝ) ^ k * (A ξ ^ (k - 2) * A ξ ^ 2) = ((4 : ℝ) ^ k * A ξ ^ (k - 2)) * A ξ ^ 2 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by positivity)) (sq_nonneg _)
      _ ≤ ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, ((4 : ℝ) ^ k * (2 * (n : ℝ) ^ (4 - 2 * δ / 25)) ^ (k - 2)) * A ξ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity) (by positivity)
      _ = ((4 : ℝ) ^ k * (2 * (n : ℝ) ^ (4 - 2 * δ / 25)) ^ (k - 2)) * (((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, A ξ ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ ((4 : ℝ) ^ k * (2 * (n : ℝ) ^ (4 - 2 * δ / 25)) ^ (k - 2)) * ((10 ^ 13 : ℝ) * (n : ℝ) ^ (6 + δ / 50) * (1 + Real.log (n : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hL2A (by positivity)
      _ = (4 : ℝ) ^ k * (2 : ℝ) ^ (k - 2) * (10 ^ 13 : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 *
          (n : ℝ) ^ ((4 - 2 * δ / 25) * ((k - 2 : ℕ) : ℝ) + (6 + δ / 50)) := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (4 - 2 * δ / 25)) (k - 2), ← Real.rpow_mul hnPos.le,
              Real.rpow_add hnPos ((4 - 2 * δ / 25) * ((k - 2 : ℕ) : ℝ)) (6 + δ / 50)]
          ring
      _ ≤ δ ^ 4 * T_k := le_trans hMainSav (mul_le_mul_of_nonneg_left hTkGe (by positivity))
      _ ≤ (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4 * T_k := by
          have hBig : (1 : ℝ) ≤ (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) :=
            one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
          calc δ ^ 4 * T_k = 1 * (δ ^ 4 * T_k) := (one_mul _).symm
            _ ≤ ((10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k)) * (δ ^ 4 * T_k) := mul_le_mul_of_nonneg_right hBig (by positivity)
            _ = _ := by ring
  -- Now bound Term 1 (`4^k * A^k`) on Major Arcs `M2Q` (Full) and `M2Q \ M_low(P₀)` (Tail):
  have hMajorK : ∀ (φ : ℤ × ℤ → ℂ), (∀ e, ‖φ e‖ ≤ 1) →
      (∑ η ∈ majorArcs2DParam N (2 * Q_n) (3 * Q_n), ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) η‖ ^ (2 * k) ≤
        50 * (1920 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k)) ∧
      (∑ η ∈ (majorArcs2DParam N (2 * Q_n) (3 * Q_n)) \ (majorArcs2DLow N (P₀ / 2)),
        ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) η‖ ^ (2 * k) ≤
        (100 / ((P₀ / 2 : ℕ) : ℝ)) * (1920 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k)) :=
    fun φ hφ => majorArc_K_leMod_L2k_step hk hn1 h4n hη0 hδ0 hδEta hδ10 hCN hNCN hP4 hE1 hLogPos hEloMax φ hφ
  -- Collinear `E_lo^{-2}` major-arc error:
  have hMajCol : ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ _ξ ∈ M2Q, (8 : ℝ) ^ k * (48 * (n : ℝ) ^ 4 / E_lo ^ 2) ^ k ≤
      (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4 * T_k := by
    have hCardM2Q : (M2Q.card : ℝ) ≤ 1000 * Q_n ^ 5 := by
      have hEqM : M2Q = majorArcs2DParam N (2 * Q_n) (2 * Q_n) := majorArcs2D_eq_param (2 * Q_n)
      have hC := (sum_majorArcParam_psi_pow_le (N := N) (m := 5) le_rfl (by linarith only [hQnGe1] : 1 ≤ 2 * Q_n) (by linarith only [hQnGe1] : 1 ≤ 2 * Q_n)
        (fun _ => (0 : ℝ)) (fun _ => le_rfl) (fun _ _ _ _ β₁ β₂ _ _ _ _ _ _ _ => by
          have : 0 ≤ Real.log (3 * max 1 (max |β₁| |β₂|)) := Real.log_nonneg (by linarith only [le_max_left (1 : ℝ) (max |β₁| |β₂|)])
          positivity)).1
      rw [← hEqM] at hC
      have hFl : (Nat.floor (2 * Q_n) : ℝ) ≤ 2 * Q_n := Nat.floor_le (by positivity)
      have hCeil : (2 * (Nat.ceil (2 * Q_n) + 1) + 1 : ℝ) ≤ 10 * Q_n := by
        have hC1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Q_n); linarith only [hC1, hQnGe1]
      have hCast : (M2Q.card : ℝ) ≤ (Nat.floor (2 * Q_n) : ℝ) ^ 3 * ((2 * (Nat.ceil (2 * Q_n) + 1) + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hC
      calc (M2Q.card : ℝ) ≤ (2 * Q_n) ^ 3 * (10 * Q_n) ^ 2 := by
            push_cast at hCast
            exact le_trans hCast (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hFl 3) (pow_le_pow_left₀ (by positivity) hCeil 2) (by positivity) (by positivity))
        _ = 800 * Q_n ^ 5 := by ring
        _ ≤ 1000 * Q_n ^ 5 := by linarith only [show (0 : ℝ) ≤ Q_n ^ 5 by positivity]
    have hQ5 : Q_n ^ 5 = (n : ℝ) ^ (δ / 2) := by
      dsimp [Q_n]; rw [← Real.rpow_natCast ((n : ℝ) ^ (δ / 10)) 5, ← Real.rpow_mul hnPos.le]; congr 1; push_cast; ring
    have hEloK : ((n : ℝ) ^ 4 / E_lo ^ 2) ^ k = (n : ℝ) ^ ((4 - 2 * η₁) * (k : ℝ)) := by
      dsimp [E_lo]; rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_natCast ((n : ℝ) ^ η₁) 2,
        ← Real.rpow_mul hnPos.le, ← Real.rpow_sub hnPos, ← Real.rpow_natCast _ k, ← Real.rpow_mul hnPos.le]
      congr 1; push_cast; ring
    have hN2 : (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : n ≤ N)
      exact pow_le_pow_left₀ hnPos.le this 2
    have hSav : 1000 * (384 : ℝ) ^ k * (n : ℝ) ^ (δ / 2 + (4 - 2 * η₁) * (k : ℝ)) / ((n : ℝ) ^ 2) ≤ δ ^ 4 * T_k := by
      have hExp : δ / 2 + (4 - 2 * η₁) * (k : ℝ) + δ / 20 ≤ ((4 * k : ℕ) : ℝ) := by
        have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        push_cast; nlinarith only [hkR, hδEta, hδ0]
      have hC : 1000 * (384 : ℝ) ^ k / δ ^ 4 ≤ (n : ℝ) ^ (δ / 20) := by
        have h1 : 1000 * (384 : ℝ) ^ k ≤ (400 : ℝ) ^ (2 * k) * (10 ^ 14 : ℝ) := by
          have h384 : (384 : ℝ) ^ k ≤ (400 : ℝ) ^ (2 * k) :=
            le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (pow_le_pow_right₀ (by norm_num) (by omega))
          have hPos4 : (0 : ℝ) ≤ (400 : ℝ) ^ (2 * k) := by positivity
          linarith only [h384, hPos4]
        exact le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1Log))
          (le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by positivity)) (by positivity)) hE2)
      have hMul := (div_le_iff₀ (by positivity)).mp hC
      have hTkEq : (n : ℝ) ^ (4 * k) / ((n : ℝ) ^ 2) ≤ T_k := by
        dsimp only [T_k]; rw [mul_pow, ← pow_mul, mul_div_right_comm]
        rw [show 2 * (2 * k) = 4 * k by ring]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1Log)
      calc _ ≤ (δ ^ 4 * (n : ℝ) ^ (δ / 20)) * (n : ℝ) ^ (δ / 2 + (4 - 2 * η₁) * (k : ℝ)) / ((n : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
        _ = δ ^ 4 * ((n : ℝ) ^ (δ / 2 + (4 - 2 * η₁) * (k : ℝ) + δ / 20) / ((n : ℝ) ^ 2)) := by
            rw [mul_assoc, ← Real.rpow_add hnPos, add_comm (δ / 20), mul_div_assoc']
        _ ≤ δ ^ 4 * ((n : ℝ) ^ (((4 * k : ℕ) : ℝ)) / ((n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hnGe1 hExp) (by positivity)) (by positivity)
        _ ≤ δ ^ 4 * T_k := by rw [Real.rpow_natCast]; exact mul_le_mul_of_nonneg_left hTkEq (by positivity)
    calc _ = ((1 : ℝ) / ((N : ℝ) ^ 2)) * ((M2Q.card : ℝ) * ((8 : ℝ) ^ k * (48 * (n : ℝ) ^ 4 / E_lo ^ 2) ^ k)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((1 : ℝ) / ((n : ℝ) ^ 2)) * ((1000 * Q_n ^ 5) * ((384 : ℝ) ^ k * ((n : ℝ) ^ 4 / E_lo ^ 2) ^ k)) := by
            have hEq384 : (8 : ℝ) ^ k * (48 * (n : ℝ) ^ 4 / E_lo ^ 2) ^ k = (384 : ℝ) ^ k * ((n : ℝ) ^ 4 / E_lo ^ 2) ^ k := by
              rw [show 48 * (n : ℝ) ^ 4 / E_lo ^ 2 = 48 * ((n : ℝ) ^ 4 / E_lo ^ 2) by ring, mul_pow, ← mul_assoc, ← mul_pow]; norm_num
            rw [hEq384]
            exact mul_le_mul (one_div_le_one_div_of_le (sq_pos_of_pos hnPos) hN2)
              (mul_le_mul_of_nonneg_right hCardM2Q (by positivity)) (by positivity) (by positivity)
      _ = 1000 * (384 : ℝ) ^ k * (n : ℝ) ^ (δ / 2 + (4 - 2 * η₁) * (k : ℝ)) / ((n : ℝ) ^ 2) := by
            rw [hQ5, hEloK, Real.rpow_add hnPos]; ring
      _ ≤ δ ^ 4 * T_k := hSav
      _ ≤ (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4 * T_k := by
            have hBig : (1 : ℝ) ≤ (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) :=
              one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
            calc δ ^ 4 * T_k = 1 * (δ ^ 4 * T_k) := (one_mul _).symm
              _ ≤ ((10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k)) * (δ ^ 4 * T_k) := mul_le_mul_of_nonneg_right hBig (by positivity)
              _ = _ := by ring
  -- Pointwise bound on `4^k * A^k ≤ 8^k * (B₁^{2k} + B₂^{2k} + (48 n⁴ / E_lo²)^k)`:
  have hPtA : ∀ ξ, (4 : ℝ) ^ k * A ξ ^ k ≤ (8 : ℝ) ^ k * (B₁ ξ ^ (2 * k) + B₂ ξ ^ (2 * k) + (48 * (n : ℝ) ^ 4 / E_lo ^ 2) ^ k) := fun ξ => by
    have hId := dft2D_block2LeMod_exact h4n E_lo E_max φ₁ φ₂ R_sh S_sh ξ
    have hCol := Linfty_block2LeColMod_le (E_max := E_max) hn1 h4n hElo1 hφ₁ hφ₂ R_sh S_sh ξ
    have hA1 : A ξ ≤ B₁ ξ * B₂ ξ + 48 * (n : ℝ) ^ 4 / E_lo ^ 2 := by
      dsimp only [A, B₁, B₂]; rw [hId]
      have hSub := norm_sub_le (dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₁)) (ξ - R_sh) *
          dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ₂)) (ξ - S_sh))
        (dft2D N (embedTorusC N n (block2ColModZ N n (K_leMod n E_lo E_max φ₁) (K_leMod n E_lo E_max φ₂) R_sh S_sh)) ξ)
      rw [norm_mul] at hSub; linarith only [hSub, hCol]
    have hSum2 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (u + v) ^ k ≤ (2 : ℝ) ^ k * (u ^ k + v ^ k) := fun u v hu hv => by
      set M := max u v
      have h1 : (u + v) ^ k ≤ (2 * M) ^ k := pow_le_pow_left₀ (by linarith only [hu, hv]) (by linarith only [le_max_left u v, le_max_right u v]) k
      have h2 : M ^ k ≤ u ^ k + v ^ k := by
        dsimp [M]; rcases max_cases u v with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith only [pow_nonneg hu k, pow_nonneg hv k]
      rw [mul_pow] at h1; exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hProd2 : (B₁ ξ * B₂ ξ) ^ k ≤ B₁ ξ ^ (2 * k) + B₂ ξ ^ (2 * k) := by
      set M := max (B₁ ξ) (B₂ ξ)
      have h1 : B₁ ξ * B₂ ξ ≤ M ^ 2 := by rw [sq]; exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_left _ _))
      have h2 : (B₁ ξ * B₂ ξ) ^ k ≤ M ^ (2 * k) := by rw [pow_mul]; exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1 k
      have h3 : M ^ (2 * k) ≤ B₁ ξ ^ (2 * k) + B₂ ξ ^ (2 * k) := by
        have hB10 : 0 ≤ B₁ ξ := norm_nonneg _
        have hB20 : 0 ≤ B₂ ξ := norm_nonneg _
        dsimp [M]; rcases max_cases (B₁ ξ) (B₂ ξ) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
          linarith only [pow_nonneg hB10 (2 * k), pow_nonneg hB20 (2 * k)]
      exact le_trans h2 h3
    calc (4 : ℝ) ^ k * A ξ ^ k ≤ (4 : ℝ) ^ k * ((2 : ℝ) ^ k * ((B₁ ξ * B₂ ξ) ^ k + (48 * (n : ℝ) ^ 4 / E_lo ^ 2) ^ k)) :=
          mul_le_mul_of_nonneg_left (le_trans (pow_le_pow_left₀ (norm_nonneg _) hA1 k)
            (hSum2 _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity))) (by positivity)
      _ = (8 : ℝ) ^ k * ((B₁ ξ * B₂ ξ) ^ k + (48 * (n : ℝ) ^ 4 / E_lo ^ 2) ^ k) := by rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hProd2]) (by positivity)
  have hCoef8 : (8 : ℝ) ^ k * (1920 * C_N) ^ (2 * k) ≤ (8000 * C_N) ^ (2 * k) := by
    have h8 : (8 : ℝ) ^ k ≤ (3 : ℝ) ^ (2 * k) := by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
    calc (8 : ℝ) ^ k * (1920 * C_N) ^ (2 * k) ≤ (3 : ℝ) ^ (2 * k) * (1920 * C_N) ^ (2 * k) :=
          mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = (5760 * C_N) ^ (2 * k) := by rw [← mul_pow]; congr 1; ring
      _ ≤ (8000 * C_N) ^ (2 * k) := pow_le_pow_left₀ (by positivity) (by linarith only [hCNPos]) _
  have h16n2 : (16 : ℝ) * (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
    have h4 : 4 * (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4n
    have hSq := pow_le_pow_left₀ (by positivity) h4 2
    linarith only [hSq, show (4 * (n : ℝ)) ^ 2 = 16 * (n : ℝ) ^ 2 by ring]
  -- Assemble BOTH Part (1) (Full) and Part (2) (Tail outside `M_low(P₀)`):
  have hDomStep : ∀ (S_dom : Finset (ZMod N × ZMod N)) (C_maj : ℝ),
      (((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ S_dom ∩ M2Q, (4 : ℝ) ^ k * A ξ ^ k ≤
        C_maj * T_k + (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4 * T_k) →
      ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ S_dom, ‖B_hat ξ‖ ^ k ≤
        (C_maj + (10 ^ 13 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4) * T_k := by
    intro S_dom C_maj hMajDom
    have hSplitS : S_dom = (S_dom ∩ M2Q) ∪ (S_dom \ M2Q) := by ext ξ; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hDisjS : Disjoint (S_dom ∩ M2Q) (S_dom \ M2Q) := Finset.disjoint_left.mpr fun ξ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hSubMin : S_dom \ M2Q ⊆ M2Qᶜ := fun ξ hξ => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hξ).2
    have hAAll : ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ S_dom, (4 : ℝ) ^ k * A ξ ^ k ≤
        C_maj * T_k + 2 * (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4 * T_k := by
      rw [hSplitS, Finset.sum_union hDisjS, mul_add]
      have hMinLe : ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ S_dom \ M2Q, (4 : ℝ) ^ k * A ξ ^ k ≤
          (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4 * T_k :=
        le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hSubMin fun _ _ _ => by positivity) (by positivity)) hMinorA
      linarith only [hMajDom, hMinLe]
    have hSubUniv : ∀ g : ZMod N × ZMod N → ℝ, (∀ ξ, 0 ≤ g ξ) →
        ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ S_dom, g ξ ≤ ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, g ξ := fun g hg =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ξ _ _ => hg ξ) (by positivity)
    have hT2S := le_trans (hSubUniv (fun ξ => (4 : ℝ) ^ k * ((2 : ℝ) ^ k * B_f ξ ^ k * G_f ξ ^ k)) fun ξ => by
      have : 0 ≤ B_f ξ := le_trans (norm_nonneg _) (le_max_left _ _)
      have : 0 ≤ G_f ξ := le_trans (norm_nonneg _) (le_max_left _ _); positivity) hTerm2
    have hT3S := le_trans (hSubUniv (fun ξ => (4 : ℝ) ^ k * G_f ξ ^ (2 * k)) fun ξ => by
      have : 0 ≤ G_f ξ := le_trans (norm_nonneg _) (le_max_left _ _); positivity) hTerm3
    have hT4S := le_trans (hSubUniv (fun ξ => (4 : ℝ) ^ k * C_f ξ ^ k) fun ξ => by positivity) hTerm4
    have hExp : ∑ ξ ∈ S_dom, (4 : ℝ) ^ k * (A ξ ^ k + (2 : ℝ) ^ k * B_f ξ ^ k * G_f ξ ^ k + G_f ξ ^ (2 * k) + C_f ξ ^ k) =
        (∑ ξ ∈ S_dom, (4 : ℝ) ^ k * A ξ ^ k) + (∑ ξ ∈ S_dom, (4 : ℝ) ^ k * ((2 : ℝ) ^ k * B_f ξ ^ k * G_f ξ ^ k)) +
        (∑ ξ ∈ S_dom, (4 : ℝ) ^ k * G_f ξ ^ (2 * k)) + (∑ ξ ∈ S_dom, (4 : ℝ) ^ k * C_f ξ ^ k) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    calc ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ S_dom, ‖B_hat ξ‖ ^ k
        ≤ ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ S_dom, (4 : ℝ) ^ k * (A ξ ^ k + (2 : ℝ) ^ k * B_f ξ ^ k * G_f ξ ^ k + G_f ξ ^ (2 * k) + C_f ξ ^ k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => hPtB ξ) (by positivity)
      _ = ((1 : ℝ) / ((N : ℝ) ^ 2)) * (∑ ξ ∈ S_dom, (4 : ℝ) ^ k * A ξ ^ k) +
          ((1 : ℝ) / ((N : ℝ) ^ 2)) * (∑ ξ ∈ S_dom, (4 : ℝ) ^ k * ((2 : ℝ) ^ k * B_f ξ ^ k * G_f ξ ^ k)) +
          ((1 : ℝ) / ((N : ℝ) ^ 2)) * (∑ ξ ∈ S_dom, (4 : ℝ) ^ k * G_f ξ ^ (2 * k)) +
          ((1 : ℝ) / ((N : ℝ) ^ 2)) * (∑ ξ ∈ S_dom, (4 : ℝ) ^ k * C_f ξ ^ k) := by rw [hExp]; ring
      _ ≤ (C_maj + 7 * (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4) * T_k := by linarith only [hAAll, hT2S, hT3S, hT4S]
      _ ≤ (C_maj + (10 ^ 13 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4) * T_k := by
          have hNN : 0 ≤ (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4 * T_k := by positivity
          linarith only [hNN]
  constructor
  · -- Part (1): Full sum over `Finset.univ`!
    refine hDomStep Finset.univ (100 * (8000 * C_N) ^ (2 * k)) ?_
    rw [Finset.univ_inter]
    have hShiftSum : ∀ (φ : ℤ × ℤ → ℂ) (hφ : ∀ e, ‖φ e‖ ≤ 1) (sh : ℤ × ℤ),
        |(sh.1 : ℝ)| ≤ (K_sm : ℝ) → |(sh.2 : ℝ)| ≤ (K_sm : ℝ) →
        ∑ ξ ∈ M2Q, ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) (ξ - toTorus N sh)‖ ^ (2 * k) ≤
          50 * (1920 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k) := fun φ hφ sh h1 h2 => by
      have hSub : M2Q.image (fun ξ => ξ - toTorus N sh) ⊆ majorArcs2DParam N (2 * Q_n) (3 * Q_n) := fun η hη => by
        rcases Finset.mem_image.mp hη with ⟨ξ, hξ, rfl⟩
        have hξP : ξ ∈ majorArcs2DParam N (2 * Q_n) (2 * Q_n) := (majorArcs2D_eq_param (N := N) (2 * Q_n)) ▸ hξ
        have hM := shift_mem_majorArcs2DParam (Q_q := 2 * Q_n) (Q_b := 2 * Q_n) (K := Q_n) hξP (le_trans h1 hKsmLeQn) (le_trans h2 hKsmLeQn)
        simpa [show 2 * Q_n + Q_n = 3 * Q_n by ring] using hM
      have hInj : Set.InjOn (fun ξ : ZMod N × ZMod N => ξ - toTorus N sh) M2Q := fun a _ b _ h => sub_left_inj.mp h
      rw [← Finset.sum_image (f := fun η => ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) η‖ ^ (2 * k))
        (fun a ha b hb h => hInj ha hb h)]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity) (hMajorK φ hφ).1
    calc ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ M2Q, (4 : ℝ) ^ k * A ξ ^ k
        ≤ ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ M2Q, (8 : ℝ) ^ k * (B₁ ξ ^ (2 * k) + B₂ ξ ^ (2 * k) + (48 * (n : ℝ) ^ 4 / E_lo ^ 2) ^ k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => hPtA ξ) (by positivity)
      _ = ((1 : ℝ) / ((N : ℝ) ^ 2)) * ((8 : ℝ) ^ k * (∑ ξ ∈ M2Q, B₁ ξ ^ (2 * k)) + (8 : ℝ) ^ k * (∑ ξ ∈ M2Q, B₂ ξ ^ (2 * k))) +
          ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ _ξ ∈ M2Q, (8 : ℝ) ^ k * (48 * (n : ℝ) ^ 4 / E_lo ^ 2) ^ k := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ ≤ ((1 : ℝ) / (16 * (n : ℝ) ^ 2)) * (100 * (8000 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k)) +
          (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4 * T_k := by
          refine add_le_add ?_ hMajCol
          have hB12 : (8 : ℝ) ^ k * (∑ ξ ∈ M2Q, B₁ ξ ^ (2 * k)) + (8 : ℝ) ^ k * (∑ ξ ∈ M2Q, B₂ ξ ^ (2 * k)) ≤
              100 * (8000 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k) := by
            have h1 := mul_le_mul_of_nonneg_left (hShiftSum φ₁ hφ₁ r hr1 hr2) (show 0 ≤ (8 : ℝ) ^ k by positivity)
            have h2 := mul_le_mul_of_nonneg_left (hShiftSum φ₂ hφ₂ s hs1 hs2) (show 0 ≤ (8 : ℝ) ^ k by positivity)
            have h3 : (8 : ℝ) ^ k * (50 * (1920 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k)) ≤
                50 * (8000 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k) := by
              calc _ = 50 * ((8 : ℝ) ^ k * (1920 * C_N) ^ (2 * k)) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoef8 (by norm_num)) (by positivity)
            linarith only [h1, h2, h3]
          exact mul_le_mul (one_div_le_one_div_of_le (by positivity) h16n2) hB12 (by positivity) (by positivity)
      _ ≤ 100 * (8000 * C_N) ^ (2 * k) * T_k + (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4 * T_k := by
          have hEq : ((1 : ℝ) / (16 * (n : ℝ) ^ 2)) * (100 * (8000 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k)) =
              (100 / 16 : ℝ) * (8000 * C_N) ^ (2 * k) * T_k := by dsimp [T_k]; ring
          rw [hEq]; linarith only [show 0 ≤ (8000 * C_N) ^ (2 * k) * T_k by positivity]
  · -- Part (2): Tail sum over `(majorArcs2DLow N P₀)ᶜ`!
    refine hDomStep (majorArcs2DLow N P₀)ᶜ (400 * (8000 * C_N) ^ (2 * k) / (P₀ : ℝ)) ?_
    set D_tail := (majorArcs2DLow N P₀)ᶜ ∩ M2Q
    have hShiftTail : ∀ (φ : ℤ × ℤ → ℂ) (hφ : ∀ e, ‖φ e‖ ≤ 1) (sh : ℤ × ℤ),
        |(sh.1 : ℝ)| ≤ (K_sm : ℝ) → |(sh.2 : ℝ)| ≤ (K_sm : ℝ) →
        ∑ ξ ∈ D_tail, ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) (ξ - toTorus N sh)‖ ^ (2 * k) ≤
          (100 / ((P₀ / 2 : ℕ) : ℝ)) * (1920 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k) := fun φ hφ sh h1 h2 => by
      have hSub : D_tail.image (fun ξ => ξ - toTorus N sh) ⊆
          (majorArcs2DParam N (2 * Q_n) (3 * Q_n)) \ (majorArcs2DLow N (P₀ / 2)) := fun η hη => by
        rcases Finset.mem_image.mp hη with ⟨ξ, hξ, rfl⟩
        rcases Finset.mem_inter.mp hξ with ⟨hNotLow, hM2Q⟩
        refine Finset.mem_sdiff.mpr ⟨?_, shift_not_mem_majorArcs2DLow (Nat.cast_nonneg _) hP4 (Finset.mem_compl.mp hNotLow) h1 h2⟩
        have hξP : ξ ∈ majorArcs2DParam N (2 * Q_n) (2 * Q_n) := (majorArcs2D_eq_param (N := N) (2 * Q_n)) ▸ hM2Q
        have hM := shift_mem_majorArcs2DParam (Q_q := 2 * Q_n) (Q_b := 2 * Q_n) (K := Q_n) hξP (le_trans h1 hKsmLeQn) (le_trans h2 hKsmLeQn)
        simpa [show 2 * Q_n + Q_n = 3 * Q_n by ring] using hM
      have hInj : Set.InjOn (fun ξ : ZMod N × ZMod N => ξ - toTorus N sh) D_tail := fun a _ b _ h => sub_left_inj.mp h
      rw [← Finset.sum_image (f := fun η => ‖dft2D N (embedTorusC N n (K_leMod n E_lo E_max φ)) η‖ ^ (2 * k))
        (fun a ha b hb h => hInj ha hb h)]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity) (hMajorK φ hφ).2
    have hHalfP : (P₀ : ℝ) ≤ 3 * ((P₀ / 2 : ℕ) : ℝ) := by
      have h4 : 4 ≤ P₀ := by exact_mod_cast (by linarith only [hP4, Nat.cast_nonneg (α := ℝ) K_sm] : (4 : ℝ) ≤ (P₀ : ℝ))
      exact_mod_cast (by omega : P₀ ≤ 3 * (P₀ / 2))
    have hP0Pos : (0 : ℝ) < (P₀ : ℝ) := by linarith only [hP4, Nat.cast_nonneg (α := ℝ) K_sm]
    have hP0HalfPos : (0 : ℝ) < ((P₀ / 2 : ℕ) : ℝ) := by
      have h4 : 4 ≤ P₀ := by exact_mod_cast (by linarith only [hP4, Nat.cast_nonneg (α := ℝ) K_sm] : (4 : ℝ) ≤ (P₀ : ℝ))
      exact Nat.cast_pos.mpr (by omega)
    calc ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ D_tail, (4 : ℝ) ^ k * A ξ ^ k
        ≤ ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ D_tail, (8 : ℝ) ^ k * (B₁ ξ ^ (2 * k) + B₂ ξ ^ (2 * k) + (48 * (n : ℝ) ^ 4 / E_lo ^ 2) ^ k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => hPtA ξ) (by positivity)
      _ = ((1 : ℝ) / ((N : ℝ) ^ 2)) * ((8 : ℝ) ^ k * (∑ ξ ∈ D_tail, B₁ ξ ^ (2 * k)) + (8 : ℝ) ^ k * (∑ ξ ∈ D_tail, B₂ ξ ^ (2 * k))) +
          ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ _ξ ∈ D_tail, (8 : ℝ) ^ k * (48 * (n : ℝ) ^ 4 / E_lo ^ 2) ^ k := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ ≤ ((1 : ℝ) / (16 * (n : ℝ) ^ 2)) * ((200 / ((P₀ / 2 : ℕ) : ℝ)) * (8000 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k)) +
          (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4 * T_k := by
          refine add_le_add ?_ (le_trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => by positivity) (by positivity)) hMajCol)
          have hB12 : (8 : ℝ) ^ k * (∑ ξ ∈ D_tail, B₁ ξ ^ (2 * k)) + (8 : ℝ) ^ k * (∑ ξ ∈ D_tail, B₂ ξ ^ (2 * k)) ≤
              (200 / ((P₀ / 2 : ℕ) : ℝ)) * (8000 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k) := by
            have h1 := mul_le_mul_of_nonneg_left (hShiftTail φ₁ hφ₁ r hr1 hr2) (show 0 ≤ (8 : ℝ) ^ k by positivity)
            have h2 := mul_le_mul_of_nonneg_left (hShiftTail φ₂ hφ₂ s hs1 hs2) (show 0 ≤ (8 : ℝ) ^ k by positivity)
            have h3 : (8 : ℝ) ^ k * ((100 / ((P₀ / 2 : ℕ) : ℝ)) * (1920 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k)) ≤
                (100 / ((P₀ / 2 : ℕ) : ℝ)) * (8000 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k) := by
              calc _ = (100 / ((P₀ / 2 : ℕ) : ℝ)) * ((8 : ℝ) ^ k * (1920 * C_N) ^ (2 * k)) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoef8 (by positivity)) (by positivity)
            dsimp only [B₁, B₂, R_sh, S_sh]
            have h200 : 2 * ((100 / ((P₀ / 2 : ℕ) : ℝ)) * (8000 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k)) =
                (200 / ((P₀ / 2 : ℕ) : ℝ)) * (8000 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k) := by ring
            linarith only [h1, h2, h3, h200]
          exact mul_le_mul (one_div_le_one_div_of_le (by positivity) h16n2) hB12 (by positivity) (by positivity)
      _ ≤ 400 * (8000 * C_N) ^ (2 * k) / (P₀ : ℝ) * T_k + (10 ^ 12 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4 * T_k := by
          have hDivP : 200 / (16 * ((P₀ / 2 : ℕ) : ℝ)) ≤ 400 / (P₀ : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hP0Pos]; linarith only [hHalfP, hP0Pos]
          have hEq1 : ((1 : ℝ) / (16 * (n : ℝ) ^ 2)) * ((200 / ((P₀ / 2 : ℕ) : ℝ)) * (8000 * C_N) ^ (2 * k) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k)) =
              (200 / (16 * ((P₀ / 2 : ℕ) : ℝ))) * ((8000 * C_N) ^ (2 * k) * T_k) := by dsimp [T_k]; ring
          have hEq2 : 400 * (8000 * C_N) ^ (2 * k) / (P₀ : ℝ) * T_k = (400 / (P₀ : ℝ)) * ((8000 * C_N) ^ (2 * k) * T_k) := by ring
          rw [hEq1, hEq2]
          linarith only [mul_le_mul_of_nonneg_right hDivP (show 0 ≤ (8000 * C_N) ^ (2 * k) * T_k by positivity)]

/-- **LEMMA 3.8(i) COMPLETE UNCONDITIONAL `O(1)` BOUND (`iterConv_K2_O1_bound`)**:
    For ANY `k ≥ 4` (covering ALL even `2k ≥ 8` steps!), ANY `η₁ ∈ (0, 1/7)`, and `4 n ≤ N ≤ C_N n`,
    the unmodulated `k`-fold non-collinear convolution satisfies
    `‖(K^{(2)})^{*k}(w)‖ ≤ C_k * (n² (1 + ln n))^{2k} / n²` uniformly over ALL `w ∈ 𝕋_N²`! -/
theorem iterConv_K2_O1_bound {k : ℕ} (hk : 4 ≤ k) {η₁ C_N : ℝ}
    (hη0 : 0 < η₁) (hη7 : η₁ < 1 / 7) (hCN : 4 ≤ C_N) :
    ∃ (C_k : ℝ) (N₀ : ℕ), 0 < C_k ∧ 3 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ (N : ℕ) [NeZero N],
      4 * n ≤ N → (N : ℝ) ≤ C_N * (n : ℝ) →
      ∀ w : ZMod N × ZMod N,
        ‖iterConv2D N (embedTorus N n (convNoncolZ n (K0 n ((n : ℝ) ^ η₁)) (K0 n ((n : ℝ) ^ η₁)))) k w‖ ≤
          C_k * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k) / ((n : ℝ) ^ 2) := by
  set δ : ℝ := min (η₁ / 4) (1 / 10)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨N₀, hN03, hMain⟩ := single_block_pow_k_full_and_tail hk hη0 hη7 hδ0 le_rfl hCN 0 4 (by norm_num)
  set C_k : ℝ := 100 * (8000 * C_N) ^ (2 * k) + (10 ^ 13 : ℝ) * (200 : ℝ) ^ (2 * k) * δ ^ 4
  refine ⟨C_k, N₀, by positivity, hN03, fun n hnGe N hNeZ h4n hNCN w => ?_⟩
  have hSpec := (hMain n hnGe N h4n hNCN (fun _ => 1) (fun _ => 1) (fun _ => by simp) (fun _ => by simp)
    (0, 0) (0, 0) (by simp) (by simp) (by simp) (by simp)).1
  -- Identify `embedTorus N n (convNoncolZ n (K0 n E_lo) (K0 n E_lo))` with `embedTorusC N n (block2ModZ ... 0 0)`:
  have hEqEmb : embedTorus N n (convNoncolZ n (K0 n ((n : ℝ) ^ η₁)) (K0 n ((n : ℝ) ^ η₁))) =
      embedTorusC N n (block2ModZ N n (K0Mod n ((n : ℝ) ^ η₁) (fun _ => 1)) (K0Mod n ((n : ℝ) ^ η₁) (fun _ => 1))
        (toTorus N (0, 0)) (toTorus N (0, 0))) := by
    funext z
    rw [← embedTorusC_ofReal]
    unfold embedTorusC
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hEq
    · unfold convNoncolZ block2ModZ K0Mod
      have hChi0 : ∀ u : ℤ × ℤ, chi2D N (toTorus N (0, 0)) (toTorus N u) = 1 := fun u => by
        have : toTorus N (0, 0) = (0, 0) := by unfold toTorus; simp
        rw [this, chi2D_zero_left]
      have hSub : ∑ u ∈ intBox n, (if det2 u (v.1 - u.1, v.2 - u.2) ≠ 0 then K0 n ((n : ℝ) ^ η₁) u * K0 n ((n : ℝ) ^ η₁) (v.1 - u.1, v.2 - u.2) else 0) =
          ∑ u ∈ openBox n, (if det2 u (v.1 - u.1, v.2 - u.2) ≠ 0 then K0 n ((n : ℝ) ^ η₁) u * K0 n ((n : ℝ) ^ η₁) (v.1 - u.1, v.2 - u.2) else 0) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ huNot => ?_
        have h0 : K0 n ((n : ℝ) ^ η₁) u = 0 := K0_eq_zero_of_not_box fun hb => huNot (mem_openBox_iff.mpr hb)
        simp [h0]
      dsimp only
      rw [hSub, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> simp [hChi0]
    · rfl
  rw [hEqEmb]
  set fBlk := iterConv2D N (embedTorusC N n (block2ModZ N n (K0Mod n ((n : ℝ) ^ η₁) (fun _ => 1))
    (K0Mod n ((n : ℝ) ^ η₁) (fun _ => 1)) (toTorus N (0, 0)) (toTorus N (0, 0)))) k
  rw [fourier_inversion_2D (N := N) fBlk w, norm_mul]
  have hNormInv : ‖(1 : ℂ) / ((N : ℂ) ^ 2)‖ = (1 : ℝ) / ((N : ℝ) ^ 2) := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
  rw [hNormInv]
  have hInvLe : ‖∑ ξ : ZMod N × ZMod N,
      dft2D N (iterConv2D N (embedTorusC N n (block2ModZ N n (K0Mod n ((n : ℝ) ^ η₁) (fun _ => 1))
        (K0Mod n ((n : ℝ) ^ η₁) (fun _ => 1)) (toTorus N (0, 0)) (toTorus N (0, 0)))) k) ξ * chi2D N ξ w‖ ≤
      ∑ ξ : ZMod N × ZMod N,
        ‖dft2D N (embedTorusC N n (block2ModZ N n (K0Mod n ((n : ℝ) ^ η₁) (fun _ => 1))
          (K0Mod n ((n : ℝ) ^ η₁) (fun _ => 1)) (toTorus N (0, 0)) (toTorus N (0, 0)))) ξ‖ ^ k := by
    calc _ ≤ ∑ ξ : ZMod N × ZMod N, ‖dft2D N (iterConv2D N _ k) ξ * chi2D N ξ w‖ := norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun ξ _ => by rw [norm_mul, norm_chi2D, mul_one, dft2D_iterConv, norm_pow]
  calc _ ≤ ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N,
            ‖dft2D N (embedTorusC N n (block2ModZ N n (K0Mod n ((n : ℝ) ^ η₁) (fun _ => 1))
              (K0Mod n ((n : ℝ) ^ η₁) (fun _ => 1)) (toTorus N (0, 0)) (toTorus N (0, 0)))) ξ‖ ^ k :=
        mul_le_mul_of_nonneg_left hInvLe (by positivity)
    _ ≤ C_k * (((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k) / ((n : ℝ) ^ 2)) := hSpec
    _ = _ := by ring

/-- **LEMMA 3.8(ii) CORE SHIFTED 9-BLOCK MOD-`D₀` SMOOTHNESS ENGINE (`exists_D0_shifted_nine_block_mod_D0_diff_le`)**:
    Given ANY `η₁ ∈ (0, 1/7)`, ANY trigonometric degree bound `K_sm : ℕ`, `C_N ≥ 4`, ANY target tolerance
    `ε_mode > 0`, and ANY displacement envelope `c_shift * n^{1 - γ_shift}` (`γ_shift > 0`), constructs an
    explicit modulus `D₀ ≥ 1` (`D₀ = lcm(1..P₀)`) and threshold `N₀ ≥ 3` such that for EVERY `n ≥ N₀`,
    EVERY `N ∈ [4 n, C_N n]`, EVERY 9 pairs of unit-bounded ray-constant modulations `φ₁, φ₂`, EVERY 9
    shift pairs `|r m .i|, |s m .i| ≤ K_sm`, and EVERY `z, z' : ℤ × ℤ` with `z ≡ z' (mod D₀)` and
    `|z.i - z'.i| ≤ c_shift * n^{1 - γ_shift}`:
    ```
      ‖(1 / N²) ∑_ξ (∏_{m=0}^8 B̂_m(ξ)) * (χ_ξ(z) - χ_ξ(z'))‖ ≤ ε_mode * (n² (1 + ln n))^{18} / n²!
    ``` -/
theorem exists_D0_shifted_nine_block_mod_D0_diff_le
    {η₁ C_N ε_mode c_shift γ_shift : ℝ}
    (hη0 : 0 < η₁) (hη7 : η₁ < 1 / 7) (hCN : 4 ≤ C_N)
    (hε : 0 < ε_mode) (hcShift : 0 ≤ c_shift) (hγShift : 0 < γ_shift)
    (K_sm : ℕ) :
    ∃ (D₀ N₀ : ℕ), 1 ≤ D₀ ∧ 3 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ (N : ℕ) [NeZero N],
      4 * n ≤ N → (N : ℝ) ≤ C_N * (n : ℝ) →
      ∀ (φ₁ φ₂ : Fin 9 → ℤ × ℤ → ℂ),
        (∀ m e, ‖φ₁ m e‖ ≤ 1) → (∀ m e, ‖φ₂ m e‖ ≤ 1) →
      ∀ (r s : Fin 9 → ℤ × ℤ),
        (∀ m, |((r m).1 : ℝ)| ≤ (K_sm : ℝ) ∧ |((r m).2 : ℝ)| ≤ (K_sm : ℝ)) →
        (∀ m, |((s m).1 : ℝ)| ≤ (K_sm : ℝ) ∧ |((s m).2 : ℝ)| ≤ (K_sm : ℝ)) →
      ∀ (z z' : ℤ × ℤ),
        (D₀ : ℤ) ∣ z.1 - z'.1 → (D₀ : ℤ) ∣ z.2 - z'.2 →
        |((z.1 - z'.1 : ℤ) : ℝ)| ≤ c_shift * (n : ℝ) ^ (1 - γ_shift) →
        |((z.2 - z'.2 : ℤ) : ℝ)| ≤ c_shift * (n : ℝ) ^ (1 - γ_shift) →
      let B_hat := fun (m : Fin 9) (ξ : ZMod N × ZMod N) =>
        dft2D N (embedTorusC N n (block2ModZ N n
          (K0Mod n ((n : ℝ) ^ η₁) (φ₁ m)) (K0Mod n ((n : ℝ) ^ η₁) (φ₂ m))
          (toTorus N (r m)) (toTorus N (s m)))) ξ
      ‖((1 : ℂ) / ((N : ℂ) ^ 2)) *
        ∑ ξ : ZMod N × ZMod N,
          (∏ m : Fin 9, B_hat m ξ) * (chi2D N ξ (toTorus N z) - chi2D N ξ (toTorus N z'))‖ ≤
        ε_mode * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 18 / ((n : ℝ) ^ 2) := by
  set C_steep : ℝ := 18 * (10 ^ 13 : ℝ) * (200 : ℝ) ^ 18
  set δ : ℝ := min (η₁ / 4) (min (1 / 10) ((ε_mode / (4 * C_steep)) ^ ((1 : ℝ) / 4)))
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _))
  have hδLe : δ ≤ min (η₁ / 4) (1 / 10) := le_min (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hSteepSmall : C_steep * δ ^ 4 ≤ ε_mode / 4 := by
    have hδPow : δ ^ 4 ≤ ε_mode / (4 * C_steep) := by
      have h1 : δ ≤ (ε_mode / (4 * C_steep)) ^ ((1 : ℝ) / 4) := le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 := pow_le_pow_left₀ hδ0.le h1 4
      rw [← Real.rpow_natCast ((ε_mode / (4 * C_steep)) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul (by positivity),
          show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      exact h2
    calc C_steep * δ ^ 4 ≤ C_steep * (ε_mode / (4 * C_steep)) := mul_le_mul_of_nonneg_left hδPow (by positivity)
      _ = ε_mode / 4 := by field_simp [(by positivity : (0 : ℝ) < C_steep).ne']
  set C_tail : ℝ := 18 * 400 * (8000 * C_N) ^ 18
  set P₀ : ℕ := max (4 * K_sm + 4) (Nat.ceil (4 * C_tail / ε_mode) + 4)
  have hP4 : 4 * (K_sm : ℝ) + 4 ≤ (P₀ : ℝ) := by
    have h1 : 4 * K_sm + 4 ≤ P₀ := le_max_left _ _
    exact_mod_cast h1
  have hTailSmall : C_tail / (P₀ : ℝ) ≤ ε_mode / 4 := by
    have hPGe : 4 * C_tail / ε_mode ≤ (P₀ : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (by have := le_max_right (4 * K_sm + 4) (Nat.ceil (4 * C_tail / ε_mode) + 4); omega : Nat.ceil (4 * C_tail / ε_mode) ≤ P₀))
    have hPPos : (0 : ℝ) < (P₀ : ℝ) := by linarith [show (0 : ℝ) ≤ (K_sm : ℝ) by positivity]
    rw [div_le_iff₀ hPPos]
    have hMul := (div_le_iff₀ hε).mp hPGe
    linarith
  set D₀ : ℕ := D0OfP0 P₀
  obtain ⟨N₁, hN1_3, hSingle⟩ := single_block_pow_k_full_and_tail (k := 9) (by omega) hη0 hη7 hδ0 hδLe hCN K_sm P₀ hP4
  set C_full : ℝ := 9 * (100 * (8000 * C_N) ^ 18 + (10 ^ 13 : ℝ) * (200 : ℝ) ^ 18 * δ ^ 4)
  obtain ⟨N₂, hN2_3, hLowDecay⟩ := exists_N_log_pow_le_rpow
    (C := 4 * Real.pi * (P₀ : ℝ) ^ 2 * c_shift * C_full / ε_mode) (α := γ_shift) (by positivity) hγShift 0
  refine ⟨D₀, max N₁ N₂, D0OfP0_pos P₀, le_trans hN1_3 (le_max_left _ _),
    fun n hnGe N hNeZ h4n hNCN φ₁ φ₂ hφ₁ hφ₂ r s hr hs z z' hMod1 hMod2 hDist1 hDist2 => ?_⟩
  intro B_hat
  set T_9 : ℝ := ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 18 / ((n : ℝ) ^ 2)
  have hn1 : 1 ≤ n := by have := le_trans hN1_3 (le_trans (le_max_left _ _) hnGe); omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSingleM : ∀ m : Fin 9,
      (((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, ‖B_hat m ξ‖ ^ 9 ≤
        (100 * (8000 * C_N) ^ 18 + (10 ^ 13 : ℝ) * (200 : ℝ) ^ 18 * δ ^ 4) * T_9) ∧
      (((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ (majorArcs2DLow N P₀)ᶜ, ‖B_hat m ξ‖ ^ 9 ≤
        (400 * (8000 * C_N) ^ 18 / (P₀ : ℝ) + (10 ^ 13 : ℝ) * (200 : ℝ) ^ 18 * δ ^ 4) * T_9) := fun m =>
    hSingle n (le_trans (le_max_left _ _) hnGe) N h4n hNCN (φ₁ m) (φ₂ m) (hφ₁ m) (hφ₂ m)
      (r m) (s m) (hr m).1 (hr m).2 (hs m).1 (hs m).2
  have hNormInv : ‖(1 : ℂ) / ((N : ℂ) ^ 2)‖ = (1 : ℝ) / ((N : ℝ) ^ 2) := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
  rw [norm_mul, hNormInv]
  set gSum : ZMod N × ZMod N → ℂ := fun ξ =>
    (∏ m : Fin 9, B_hat m ξ) * (chi2D N ξ (toTorus N z) - chi2D N ξ (toTorus N z'))
  have hSplitSum : ∑ ξ : ZMod N × ZMod N, gSum ξ =
      (∑ ξ ∈ majorArcs2DLow N P₀, gSum ξ) + (∑ ξ ∈ (majorArcs2DLow N P₀)ᶜ, gSum ξ) :=
    (Finset.sum_add_sum_compl (majorArcs2DLow N P₀) gSum).symm
  change ((1 : ℝ) / ((N : ℝ) ^ 2)) * ‖∑ ξ : ZMod N × ZMod N, gSum ξ‖ ≤ _
  rw [hSplitSum]
  have hTri : ‖(∑ ξ ∈ majorArcs2DLow N P₀, gSum ξ) + (∑ ξ ∈ (majorArcs2DLow N P₀)ᶜ, gSum ξ)‖ ≤
      (∑ ξ ∈ majorArcs2DLow N P₀, ‖gSum ξ‖) + (∑ ξ ∈ (majorArcs2DLow N P₀)ᶜ, ‖gSum ξ‖) :=
    le_trans (norm_add_le _ _) (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
  -- Low-arc contribution `≤ (ε_mode / 4) * T_9`:
  have hLowPart : ((1 : ℝ) / ((N : ℝ) ^ 2)) *
      ∑ ξ ∈ majorArcs2DLow N P₀, ‖(∏ m : Fin 9, B_hat m ξ) * (chi2D N ξ (toTorus N z) - chi2D N ξ (toTorus N z'))‖ ≤
      (ε_mode / 4) * T_9 := by
    have hChiBd : ∀ ξ ∈ majorArcs2DLow N P₀,
        ‖chi2D N ξ (toTorus N z) - chi2D N ξ (toTorus N z')‖ ≤
          Real.pi * (P₀ : ℝ) ^ 2 * c_shift * (n : ℝ) ^ (-γ_shift) := fun ξ hξ => by
      have h1 := norm_chi2D_sub_le_on_majorArcs2DLow hξ (by positivity) hMod1 hMod2 hDist1 hDist2
      have h4nR : 4 * (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4n
      have hPow : (n : ℝ) ^ (1 - γ_shift) / (n : ℝ) = (n : ℝ) ^ (-γ_shift) := by
        rw [Real.rpow_sub hnPos, Real.rpow_one, Real.rpow_neg hnPos.le]
        field_simp [hnPos.ne', (Real.rpow_pos_of_pos hnPos γ_shift).ne']
      calc ‖chi2D N ξ (toTorus N z) - chi2D N ξ (toTorus N z')‖
          ≤ 4 * Real.pi * (P₀ : ℝ) ^ 2 * (c_shift * (n : ℝ) ^ (1 - γ_shift)) / (N : ℝ) := h1
        _ ≤ 4 * Real.pi * (P₀ : ℝ) ^ 2 * (c_shift * (n : ℝ) ^ (1 - γ_shift)) / (4 * (n : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h4nR
        _ = Real.pi * (P₀ : ℝ) ^ 2 * c_shift * ((n : ℝ) ^ (1 - γ_shift) / (n : ℝ)) := by ring
        _ = Real.pi * (P₀ : ℝ) ^ 2 * c_shift * (n : ℝ) ^ (-γ_shift) := by rw [hPow]
    have hDecay : Real.pi * (P₀ : ℝ) ^ 2 * c_shift * (n : ℝ) ^ (-γ_shift) * C_full ≤ ε_mode / 4 := by
      have hL := hLowDecay n (le_trans (le_max_right _ _) hnGe)
      rw [pow_zero, mul_one] at hL
      have hMul := (div_le_iff₀ hε).mp hL
      have hEq : Real.pi * (P₀ : ℝ) ^ 2 * c_shift * (n : ℝ) ^ (-γ_shift) * C_full =
          (Real.pi * (P₀ : ℝ) ^ 2 * c_shift * C_full) * ((n : ℝ) ^ γ_shift)⁻¹ := by rw [Real.rpow_neg hnPos.le]; ring
      rw [hEq, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
      linarith
    have hProdLe : ∀ ξ, ‖∏ m : Fin 9, B_hat m ξ‖ ≤ ∑ m : Fin 9, ‖B_hat m ξ‖ ^ 9 := fun ξ => by
      rw [norm_prod]; exact prod_fin_le_sum_pow (by omega) (fun m => ‖B_hat m ξ‖) (fun _ => norm_nonneg _)
    have hSumFull : ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, ∑ m : Fin 9, ‖B_hat m ξ‖ ^ 9 ≤ C_full * T_9 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      calc _ ≤ ∑ _m : Fin 9, (100 * (8000 * C_N) ^ 18 + (10 ^ 13 : ℝ) * (200 : ℝ) ^ 18 * δ ^ 4) * T_9 :=
            Finset.sum_le_sum fun m _ => (hSingleM m).1
        _ = C_full * T_9 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [C_full]; ring
    calc _ ≤ ((1 : ℝ) / ((N : ℝ) ^ 2)) *
              ∑ ξ ∈ majorArcs2DLow N P₀, (∑ m : Fin 9, ‖B_hat m ξ‖ ^ 9) * (Real.pi * (P₀ : ℝ) ^ 2 * c_shift * (n : ℝ) ^ (-γ_shift)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ hξ => ?_) (by positivity)
            rw [norm_mul]; exact mul_le_mul (hProdLe ξ) (hChiBd ξ hξ) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
      _ ≤ ((1 : ℝ) / ((N : ℝ) ^ 2)) *
              ∑ ξ : ZMod N × ZMod N, (∑ m : Fin 9, ‖B_hat m ξ‖ ^ 9) * (Real.pi * (P₀ : ℝ) ^ 2 * c_shift * (n : ℝ) ^ (-γ_shift)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
              mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
      _ = (Real.pi * (P₀ : ℝ) ^ 2 * c_shift * (n : ℝ) ^ (-γ_shift)) *
            (((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, ∑ m : Fin 9, ‖B_hat m ξ‖ ^ 9) := by
            rw [← Finset.sum_mul]; ring
      _ ≤ (Real.pi * (P₀ : ℝ) ^ 2 * c_shift * (n : ℝ) ^ (-γ_shift)) * (C_full * T_9) :=
            mul_le_mul_of_nonneg_left hSumFull (by positivity)
      _ = (Real.pi * (P₀ : ℝ) ^ 2 * c_shift * (n : ℝ) ^ (-γ_shift) * C_full) * T_9 := by ring
      _ ≤ (ε_mode / 4) * T_9 := mul_le_mul_of_nonneg_right hDecay (by dsimp [T_9]; positivity)
  -- Complement contribution `≤ (ε_mode / 2) * T_9`:
  have hCompPart : ((1 : ℝ) / ((N : ℝ) ^ 2)) *
      ∑ ξ ∈ (majorArcs2DLow N P₀)ᶜ, ‖(∏ m : Fin 9, B_hat m ξ) * (chi2D N ξ (toTorus N z) - chi2D N ξ (toTorus N z'))‖ ≤
      (ε_mode / 2) * T_9 := by
    have hChi2 : ∀ ξ, ‖chi2D N ξ (toTorus N z) - chi2D N ξ (toTorus N z')‖ ≤ 2 := fun ξ =>
      le_trans (norm_sub_le _ _) (by rw [norm_chi2D, norm_chi2D]; norm_num)
    have hProdLe : ∀ ξ, ‖∏ m : Fin 9, B_hat m ξ‖ ≤ ∑ m : Fin 9, ‖B_hat m ξ‖ ^ 9 := fun ξ => by
      rw [norm_prod]; exact prod_fin_le_sum_pow (by omega) (fun m => ‖B_hat m ξ‖) (fun _ => norm_nonneg _)
    have hSumComp : ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ (majorArcs2DLow N P₀)ᶜ, ∑ m : Fin 9, ‖B_hat m ξ‖ ^ 9 ≤
        (9 * (400 * (8000 * C_N) ^ 18 / (P₀ : ℝ) + (10 ^ 13 : ℝ) * (200 : ℝ) ^ 18 * δ ^ 4)) * T_9 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      calc _ ≤ ∑ _m : Fin 9, (400 * (8000 * C_N) ^ 18 / (P₀ : ℝ) + (10 ^ 13 : ℝ) * (200 : ℝ) ^ 18 * δ ^ 4) * T_9 :=
            Finset.sum_le_sum fun m _ => (hSingleM m).2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    calc _ ≤ ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ (majorArcs2DLow N P₀)ᶜ, (∑ m : Fin 9, ‖B_hat m ξ‖ ^ 9) * 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (by positivity)
            rw [norm_mul]; exact mul_le_mul (hProdLe ξ) (hChi2 ξ) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
      _ = 2 * (((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ ∈ (majorArcs2DLow N P₀)ᶜ, ∑ m : Fin 9, ‖B_hat m ξ‖ ^ 9) := by
            rw [← Finset.sum_mul]; ring
      _ ≤ 2 * ((9 * (400 * (8000 * C_N) ^ 18 / (P₀ : ℝ) + (10 ^ 13 : ℝ) * (200 : ℝ) ^ 18 * δ ^ 4)) * T_9) :=
            mul_le_mul_of_nonneg_left hSumComp zero_le_two
      _ = (C_tail / (P₀ : ℝ) + C_steep * δ ^ 4) * T_9 := by dsimp [C_tail, C_steep]; ring
      _ ≤ (ε_mode / 2) * T_9 := mul_le_mul_of_nonneg_right (by linarith) (by dsimp [T_9]; positivity)
  calc _ ≤ ((1 : ℝ) / ((N : ℝ) ^ 2)) *
            ((∑ ξ ∈ majorArcs2DLow N P₀, ‖gSum ξ‖) + (∑ ξ ∈ (majorArcs2DLow N P₀)ᶜ, ‖gSum ξ‖)) :=
        mul_le_mul_of_nonneg_left hTri (by positivity)
    _ = ((1 : ℝ) / ((N : ℝ) ^ 2)) * (∑ ξ ∈ majorArcs2DLow N P₀, ‖gSum ξ‖) +
        ((1 : ℝ) / ((N : ℝ) ^ 2)) * (∑ ξ ∈ (majorArcs2DLow N P₀)ᶜ, ‖gSum ξ‖) := mul_add _ _ _
    _ ≤ (ε_mode / 4) * T_9 + (ε_mode / 2) * T_9 := add_le_add hLowPart hCompPart
    _ ≤ ε_mode * T_9 := by have : 0 ≤ ε_mode * T_9 := by dsimp [T_9]; positivity
                           linarith
    _ = _ := by dsimp [T_9]; ring

end NoThreeInLine.Analytic
