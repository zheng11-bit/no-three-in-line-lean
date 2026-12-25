import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Defs
import NoThreeInLine.Geometry.LatticeHeight
import NoThreeInLine.Geometry.ConeAndFourCycle

/-!
# Discrete 2D Torus Fourier Analysis and Non-Collinear 2-Step Kernel Bounds (Lemma 3.8(i))

Formalizes the highest-risk analytic number theory component of Section 3.3 (**Lemma 3.8(i)**,
the exact site of the Round-2 collinear convolution blow-up bug):

1. **Exact 2D Discrete Fourier Analysis on `𝕋_N² = ZMod N × ZMod N`**:
   - Additive characters `e1D`, `chi2D`, orthogonality, `dft2D`, torus convolution `conv2D`;
   - Exact Fourier inversion (`fourier_inversion_2D`), convolution theorem (`dft2D_conv2D`),
     iterated convolution (`dft2D_iterConv`), exact Parseval `L²` identity (`parseval_2D`),
     exact `L⁴` Parseval identity (`parseval_L4_2D`), `L^∞ ≤ L¹` (`dft2D_Linfty_le_L1`),
     and frequency modulation (`dft2D_modulate`).
2. **Exact Non-Collinear 2-Step Kernel & Eq. (29) Fourier Decomposition**:
   - Proves **`parallel_same_rInfPrim`**: parallel nonzero integer vectors share the EXACT same
     primitive `ℓ^∞` height `rInfVec (primVec ·)`;
   - Proves **`convCol_K_le_K_gt_eq_zero`**: `K_≤ *_∥ K_> ≡ 0` identically;
   - Proves zero wrap-around embedding into `𝕋_N²` for `N ≥ 4n`, and **Eq. (29)**
     (`fourier_K2_exact`):
     `K̂^{(2)} = K̂_≤^{(2)} + 2 K̂_≤ K̂_> + K̂_>² - K̂_{>,∥}^{(2)}`.
3. **Elimination of the Collinear Blow-Up & All Five Estimates (a)–(e)**:
   - **(a)** Sharp shell `L¹` / `L^∞` bounds for `K_0`, `K_≤`, `K_>` (`L1_K_shell_le`);
   - **(b1)** Non-collinear `K^{(2)}(0) = 0`, pointwise `lem_four_cycle` bound
     (`K2_noncol_le_four_cycle`), and exact `L²` Parseval bound (`L2_K2_le_noncol_parseval`)
     of order `O(n^{6 + o(1)})` — ZERO `n^{7 - 7 η₁}` collinear blow-up!;
   - **(b2)** Exact collinear `L¹` / `L^∞` bound (`L1_K2_col_bound`):
     `‖K_{> E, ∥}^{(2)}‖_{L¹} ≤ 48 n⁴ / E²` (including the `w = 0` spike!), giving both
     `O(n^{4 - 2 η₁})` and `O(n^{2 + 2 δ₀})`;
   - **(c)** Steep `w = 0` spike bound + elementary `L³ ≤ L⁴` Hölder (`avg_cube_le_avg_fourth_rpow`);
   - **(d)–(e)** Exact 1D Dirichlet approximation (`dirichlet_approx_1d`) and **complete all-case
     monomial closure for `k ≥ 4`** (`monomial_closure_k_ge_4`) closing every `(a, b, c, d)`
     with `a + b + c + d = k ≥ 4`, plus `iterConv_K2_bound_from_monomials`.
-/

namespace NoThreeInLine.Analytic

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Geometry

/-! ### 1. Exact 1D & 2D Discrete Fourier Analysis on `ZMod N` and `𝕋_N²` -/

/-- Standard additive character `e(a / N) = exp(2πi · val(a) / N)` on `ZMod N`. -/
noncomputable def e1D (N : ℕ) (a : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) / (N : ℂ)))

lemma e1D_zero (N : ℕ) : e1D N 0 = 1 := by
  unfold e1D; simp

lemma norm_e1D (N : ℕ) (a : ZMod N) : ‖e1D N a‖ = 1 := by
  unfold e1D
  have hEq : (2 : ℂ) * Real.pi * Complex.I * ((a.val : ℂ) / (N : ℂ)) =
      ((2 * Real.pi * ((a.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hEq, Complex.norm_exp_ofReal_mul_I]

lemma e1D_of_nat_cast {N : ℕ} [NeZero N] (m : ℕ) :
    e1D N (m : ZMod N) = Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / (N : ℂ))) := by
  unfold e1D
  have hNpos : 0 < N := NeZero.pos N
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hMod : (m : ZMod N).val = m % N := by simp [ZMod.val_natCast]
  have hNat : m = m % N + N * (m / N) := (Nat.mod_add_div m N).symm
  have hDiff : (2 : ℂ) * Real.pi * Complex.I * ((m : ℂ) / (N : ℂ)) =
      2 * Real.pi * Complex.I * (((m : ZMod N).val : ℂ) / (N : ℂ)) +
      (((m / N : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hMod]
    have hC : (m : ℂ) = ((m % N : ℕ) : ℂ) + (N : ℂ) * ((m / N : ℕ) : ℂ) := by
      exact_mod_cast hNat
    rw [hC, Int.cast_natCast]
    field_simp [hNne]
  rw [hDiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma e1D_add {N : ℕ} [NeZero N] (a b : ZMod N) :
    e1D N (a + b) = e1D N a * e1D N b := by
  have hCast : a + b = ((a.val + b.val : ℕ) : ZMod N) := by
    simp
  rw [hCast, e1D_of_nat_cast]
  unfold e1D
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma e1D_neg {N : ℕ} [NeZero N] (a : ZMod N) :
    e1D N (-a) = star (e1D N a) := by
  have hProd : e1D N a * e1D N (-a) = 1 := by
    rw [← e1D_add, add_neg_cancel, e1D_zero]
  have hNorm : ‖e1D N a‖ = 1 := norm_e1D N a
  have hStar : e1D N a * star (e1D N a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hNorm]; norm_num
  have hNe : e1D N a ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hProd; exact zero_ne_one hProd
  exact mul_left_cancel₀ hNe (hProd.trans hStar.symm)

lemma e1D_ne_one_of_ne_zero {N : ℕ} [NeZero N] {a : ZMod N} (ha : a ≠ 0) :
    e1D N a ≠ 1 := by
  unfold e1D
  intro hEq
  rw [Complex.exp_eq_one_iff] at hEq
  rcases hEq with ⟨k, hk⟩
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have hRatio : ((a.val : ℂ) / (N : ℂ)) = (k : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc (2 : ℂ) * Real.pi * Complex.I * ((a.val : ℂ) / (N : ℂ))
        = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) := by ring
  have hReal : (a.val : ℝ) / (N : ℝ) = (k : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_intCast]
    exact hRatio
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hValPos : 0 < a.val := by
    by_contra h0
    have hv0 : a.val = 0 := by omega
    exact ha ((ZMod.val_eq_zero a).mp hv0)
  have hValLt : a.val < N := ZMod.val_lt a
  have hkGt : (0 : ℝ) < (k : ℝ) := by
    rw [← hReal]; exact div_pos (Nat.cast_pos.mpr hValPos) hNpos
  have hkLt : (k : ℝ) < 1 := by
    rw [← hReal, div_lt_one hNpos]; exact_mod_cast hValLt
  have hk1 : (0 : ℤ) < k := by exact_mod_cast hkGt
  have hk2 : k < 1 := by exact_mod_cast hkLt
  omega

/-- Exact 1D character orthogonality on `ZMod N`. -/
lemma sum_e1D_mul {N : ℕ} [NeZero N] (ξ : ZMod N) :
    ∑ w : ZMod N, e1D N (ξ * w) = if ξ = 0 then (N : ℂ) else 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [zero_mul, e1D_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · simp only [hξ, ↓reduceIte]
    set S := ∑ w : ZMod N, e1D N (ξ * w)
    have hShift : e1D N ξ * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      have h1 : ∀ w : ZMod N, e1D N ξ * e1D N (ξ * w) = e1D N (ξ * (w + 1)) := by
        intro w; rw [← e1D_add]; congr 1; ring
      simp_rw [h1]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun w => e1D N (ξ * w))
    have hNe : e1D N ξ - 1 ≠ 0 := sub_ne_zero.mpr (e1D_ne_one_of_ne_zero hξ)
    have hZero : (e1D N ξ - 1) * S = 0 := by rw [sub_mul, one_mul, hShift, sub_self]
    exact (mul_eq_zero.mp hZero).resolve_left hNe

/-- 2D torus additive character `χ_ξ(w) = e((ξ₁ w₁ + ξ₂ w₂) / N)`. -/
noncomputable def chi2D (N : ℕ) (ξ w : ZMod N × ZMod N) : ℂ :=
  e1D N (ξ.1 * w.1 + ξ.2 * w.2)

lemma chi2D_zero_left (N : ℕ) (w : ZMod N × ZMod N) : chi2D N (0, 0) w = 1 := by
  simp [chi2D, e1D_zero]

lemma chi2D_zero_right (N : ℕ) (ξ : ZMod N × ZMod N) : chi2D N ξ (0, 0) = 1 := by
  simp [chi2D, e1D_zero]

lemma norm_chi2D (N : ℕ) (ξ w : ZMod N × ZMod N) : ‖chi2D N ξ w‖ = 1 :=
  norm_e1D N _

lemma chi2D_comm (N : ℕ) (ξ w : ZMod N × ZMod N) : chi2D N ξ w = chi2D N w ξ := by
  unfold chi2D; congr 1; ring

lemma chi2D_add_right {N : ℕ} [NeZero N] (ξ w₁ w₂ : ZMod N × ZMod N) :
    chi2D N ξ (w₁ + w₂) = chi2D N ξ w₁ * chi2D N ξ w₂ := by
  unfold chi2D; rw [← e1D_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring

lemma chi2D_add_left {N : ℕ} [NeZero N] (ξ₁ ξ₂ w : ZMod N × ZMod N) :
    chi2D N (ξ₁ + ξ₂) w = chi2D N ξ₁ w * chi2D N ξ₂ w := by
  unfold chi2D; rw [← e1D_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring

lemma chi2D_neg_right {N : ℕ} [NeZero N] (ξ w : ZMod N × ZMod N) :
    chi2D N ξ (-w) = star (chi2D N ξ w) := by
  unfold chi2D
  have hEq : ξ.1 * (-w).1 + ξ.2 * (-w).2 = -(ξ.1 * w.1 + ξ.2 * w.2) := by
    simp only [Prod.fst_neg, Prod.snd_neg]; ring
  rw [hEq, e1D_neg]

lemma chi2D_sub_right {N : ℕ} [NeZero N] (ξ w₁ w₂ : ZMod N × ZMod N) :
    chi2D N ξ (w₁ - w₂) = chi2D N ξ w₁ * chi2D N ξ (-w₂) := by
  rw [sub_eq_add_neg, chi2D_add_right]

/-- Exact 2D character orthogonality on `𝕋_N²`. -/
lemma sum_chi2D_orthog {N : ℕ} [NeZero N] (ξ : ZMod N × ZMod N) :
    ∑ w : ZMod N × ZMod N, chi2D N ξ w = if ξ = (0, 0) then ((N : ℂ) ^ 2) else 0 := by
  have hFactor : ∑ w : ZMod N × ZMod N, chi2D N ξ w =
      (∑ w₁ : ZMod N, e1D N (ξ.1 * w₁)) * (∑ w₂ : ZMod N, e1D N (ξ.2 * w₂)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₂ _ => e1D_add (ξ.1 * w₁) (ξ.2 * w₂)
  rw [hFactor, sum_e1D_mul, sum_e1D_mul]
  by_cases h1 : ξ.1 = 0 <;> by_cases h2 : ξ.2 = 0
  · have hEq : ξ = (0, 0) := Prod.ext h1 h2
    simp [hEq, sq]
  · have hNe : ξ ≠ (0, 0) := fun h => h2 (congrArg Prod.snd h)
    simp [h1, h2, hNe]
  · have hNe : ξ ≠ (0, 0) := fun h => h1 (congrArg Prod.fst h)
    simp [h1, h2, hNe]
  · have hNe : ξ ≠ (0, 0) := fun h => h1 (congrArg Prod.fst h)
    simp [h1, h2, hNe]

/-- 2D discrete Fourier transform on `𝕋_N²`: `f̂(ξ) = ∑_w f(w) e(-ξ · w / N)`. -/
noncomputable def dft2D (N : ℕ) [NeZero N] (f : ZMod N × ZMod N → ℂ) (ξ : ZMod N × ZMod N) : ℂ :=
  ∑ w : ZMod N × ZMod N, f w * chi2D N ξ (-w)

/-- 2D torus convolution `(f * g)(w) = ∑_u f(u) g(w - u)`. -/
noncomputable def conv2D (N : ℕ) [NeZero N] (f g : ZMod N × ZMod N → ℂ) (w : ZMod N × ZMod N) : ℂ :=
  ∑ u : ZMod N × ZMod N, f u * g (w - u)

/-- `k`-fold torus convolution (`k ≥ 1`: `iterConv2D N f 1 = f`). -/
noncomputable def iterConv2D (N : ℕ) [NeZero N] (f : ZMod N × ZMod N → ℂ) : ℕ → (ZMod N × ZMod N → ℂ)
  | 0 => fun w => if w = (0, 0) then 1 else 0
  | 1 => f
  | k + 2 => conv2D N (iterConv2D N f (k + 1)) f

lemma dft2D_add (N : ℕ) [NeZero N] (f g : ZMod N × ZMod N → ℂ) (ξ : ZMod N × ZMod N) :
    dft2D N (fun w => f w + g w) ξ = dft2D N f ξ + dft2D N g ξ := by
  unfold dft2D; simp_rw [add_mul, Finset.sum_add_distrib]

lemma dft2D_sub (N : ℕ) [NeZero N] (f g : ZMod N × ZMod N → ℂ) (ξ : ZMod N × ZMod N) :
    dft2D N (fun w => f w - g w) ξ = dft2D N f ξ - dft2D N g ξ := by
  unfold dft2D; simp_rw [sub_mul, Finset.sum_sub_distrib]

lemma dft2D_smul (N : ℕ) [NeZero N] (c : ℂ) (f : ZMod N × ZMod N → ℂ) (ξ : ZMod N × ZMod N) :
    dft2D N (fun w => c * f w) ξ = c * dft2D N f ξ := by
  unfold dft2D; simp_rw [mul_assoc, ← Finset.mul_sum]

/-- Frequency-shift (modulation) identity for shifted 9-block Fourier inversion (Lemma 3.8(ii)):
    `dft2D N (fun w => f w * chi2D N s w) ξ = dft2D N f (ξ - s)`. -/
theorem dft2D_modulate {N : ℕ} [NeZero N] (f : ZMod N × ZMod N → ℂ)
    (s ξ : ZMod N × ZMod N) :
    dft2D N (fun w => f w * chi2D N s w) ξ = dft2D N f (ξ - s) := by
  unfold dft2D
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_assoc]
  congr 1
  have h1 : chi2D N s w = chi2D N (-s) (-w) := by
    unfold chi2D; congr 1; simp only [Prod.fst_neg, Prod.snd_neg]; ring
  rw [h1, mul_comm, ← chi2D_add_left, ← sub_eq_add_neg]

/-- `L^∞ ≤ L¹` bound for `dft2D`. -/
theorem dft2D_Linfty_le_L1 {N : ℕ} [NeZero N] (f : ZMod N × ZMod N → ℂ)
    (ξ : ZMod N × ZMod N) :
    ‖dft2D N f ξ‖ ≤ ∑ w : ZMod N × ZMod N, ‖f w‖ := by
  unfold dft2D
  calc ‖∑ w : ZMod N × ZMod N, f w * chi2D N ξ (-w)‖
      ≤ ∑ w : ZMod N × ZMod N, ‖f w * chi2D N ξ (-w)‖ := norm_sum_le _ _
    _ = ∑ w : ZMod N × ZMod N, ‖f w‖ := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [norm_mul, norm_chi2D, mul_one]

/-- **Exact 2D Fourier Inversion on `𝕋_N²`**. -/
theorem fourier_inversion_2D {N : ℕ} [NeZero N]
    (f : ZMod N × ZMod N → ℂ) (w : ZMod N × ZMod N) :
    f w = (1 / ((N : ℂ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, dft2D N f ξ * chi2D N ξ w := by
  have hNne : ((N : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hSum : ∑ ξ : ZMod N × ZMod N, dft2D N f ξ * chi2D N ξ w = ((N : ℂ) ^ 2) * f w := by
    unfold dft2D
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hInner : ∀ u : ZMod N × ZMod N,
        ∑ ξ : ZMod N × ZMod N, f u * chi2D N ξ (-u) * chi2D N ξ w =
        f u * (if w - u = (0, 0) then ((N : ℂ) ^ 2) else 0) := by
      intro u
      have h1 : ∀ ξ : ZMod N × ZMod N,
          f u * chi2D N ξ (-u) * chi2D N ξ w = f u * chi2D N (w - u) ξ := by
        intro ξ
        have hSym : chi2D N ξ (-u) * chi2D N ξ w = chi2D N (w - u) ξ := by
          rw [mul_comm, ← chi2D_sub_right, chi2D_comm]
        rw [mul_assoc, hSym]
      simp_rw [h1, ← Finset.mul_sum, sum_chi2D_orthog]
    simp_rw [hInner]
    rw [Finset.sum_eq_single w]
    · have hw0 : w - w = (0, 0) := by ext <;> simp
      rw [hw0]; simp [mul_comm]
    · intro u _ huw
      have hne : w - u ≠ (0, 0) := sub_ne_zero.mpr (Ne.symm huw)
      simp [hne]
    · intro hw; exact absurd (Finset.mem_univ w) hw
  rw [hSum, one_div, inv_mul_cancel_left₀ hNne]

/-- **Exact 2D Torus Convolution Theorem**: `(f * g)^ = f̂ · ĝ`. -/
theorem dft2D_conv2D {N : ℕ} [NeZero N]
    (f g : ZMod N × ZMod N → ℂ) (ξ : ZMod N × ZMod N) :
    dft2D N (conv2D N f g) ξ = dft2D N f ξ * dft2D N g ξ := by
  have hL : dft2D N (conv2D N f g) ξ =
      ∑ u : ZMod N × ZMod N, ∑ w : ZMod N × ZMod N, f u * g (w - u) * chi2D N ξ (-w) := by
    unfold dft2D conv2D
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hL]
  unfold dft2D
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  have hShift : ∑ w : ZMod N × ZMod N, f u * g (w - u) * chi2D N ξ (-w) =
      ∑ v : ZMod N × ZMod N, f u * g v * chi2D N ξ (-(v + u)) := by
    have := Equiv.sum_comp (Equiv.addRight u)
      (fun w => f u * g (w - u) * chi2D N ξ (-w))
    rw [← this]
    refine Finset.sum_congr rfl fun v _ => by simp
  rw [hShift]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hChi : chi2D N ξ (-(v + u)) = chi2D N ξ (-u) * chi2D N ξ (-v) := by
    rw [neg_add, chi2D_add_right, mul_comm]
  rw [hChi]; ring

/-- **Iterated Convolution Theorem**: `(f^{*k})^ = (f̂)^k`. -/
theorem dft2D_iterConv {N : ℕ} [NeZero N]
    (f : ZMod N × ZMod N → ℂ) (k : ℕ) (ξ : ZMod N × ZMod N) :
    dft2D N (iterConv2D N f k) ξ = (dft2D N f ξ) ^ k := by
  induction k with
  | zero =>
    unfold iterConv2D dft2D
    rw [Finset.sum_eq_single (0, 0)]
    · simp [chi2D_zero_right]
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ m ih =>
    cases m with
    | zero => simp [iterConv2D]
    | succ m' =>
      show dft2D N (conv2D N (iterConv2D N f (m' + 1)) f) ξ = (dft2D N f ξ) ^ (m' + 1 + 1)
      rw [dft2D_conv2D, ih]; ring

/-- **Exact 2D Parseval `L²` Identity**: `(1 / N²) ∑_ξ ‖f̂(ξ)‖² = ∑_w ‖f(w)‖²`. -/
theorem parseval_2D {N : ℕ} [NeZero N] (f : ZMod N × ZMod N → ℂ) :
    ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, ‖dft2D N f ξ‖ ^ 2 =
      ∑ w : ZMod N × ZMod N, ‖f w‖ ^ 2 := by
  have hC : ∑ ξ : ZMod N × ZMod N, dft2D N f ξ * star (dft2D N f ξ) =
      ((N : ℂ) ^ 2) * ∑ w : ZMod N × ZMod N, f w * star (f w) := by
    have hExpand : ∀ ξ, dft2D N f ξ * star (dft2D N f ξ) =
        ∑ u : ZMod N × ZMod N, ∑ v : ZMod N × ZMod N,
          f u * star (f v) * chi2D N (v - u) ξ := by
      intro ξ
      unfold dft2D
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [star_mul, ← chi2D_neg_right, neg_neg]
      have hChi : chi2D N ξ (-u) * chi2D N ξ v = chi2D N (v - u) ξ := by
        rw [mul_comm, ← chi2D_sub_right, chi2D_comm]
      calc f u * chi2D N ξ (-u) * (chi2D N ξ v * star (f v))
          = f u * star (f v) * (chi2D N ξ (-u) * chi2D N ξ v) := by ring
        _ = f u * star (f v) * chi2D N (v - u) ξ := by rw [hChi]
    simp_rw [hExpand]
    rw [Finset.sum_comm]
    have hOuter : ∀ u : ZMod N × ZMod N,
        ∑ ξ : ZMod N × ZMod N, ∑ v : ZMod N × ZMod N,
          f u * star (f v) * chi2D N (v - u) ξ =
        ((N : ℂ) ^ 2) * (f u * star (f u)) := by
      intro u
      rw [Finset.sum_comm]
      have hIn : ∀ v : ZMod N × ZMod N,
          ∑ ξ : ZMod N × ZMod N, f u * star (f v) * chi2D N (v - u) ξ =
          f u * star (f v) * (if v - u = (0, 0) then ((N : ℂ) ^ 2) else 0) := by
        intro v; rw [← Finset.mul_sum, sum_chi2D_orthog]
      simp_rw [hIn]
      rw [Finset.sum_eq_single u]
      · have hu0 : u - u = (0, 0) := by ext <;> simp
        rw [hu0]; simp [mul_comm]
      · intro v _ hvu
        have hne : v - u ≠ (0, 0) := sub_ne_zero.mpr hvu
        simp [hne]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    simp_rw [hOuter, ← Finset.mul_sum]
  have hRe := congrArg Complex.re hC
  have hMulConjRe : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := by
    intro z
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hL : (∑ ξ : ZMod N × ZMod N, dft2D N f ξ * star (dft2D N f ξ)).re =
      ∑ ξ : ZMod N × ZMod N, ‖dft2D N f ξ‖ ^ 2 := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun ξ _ => hMulConjRe _
  have hR : (((N : ℂ) ^ 2) * ∑ w : ZMod N × ZMod N, f w * star (f w)).re =
      ((N : ℝ) ^ 2) * ∑ w : ZMod N × ZMod N, ‖f w‖ ^ 2 := by
    have hNcast : ((N : ℂ) ^ 2) = (((N : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hNcast, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    exact Finset.sum_congr rfl fun w _ => hMulConjRe _
  rw [hL, hR] at hRe
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : 0 < N := NeZero.pos N; positivity
  rw [one_div, inv_mul_eq_div, div_eq_iff hNpos.ne']
  linarith

/-- **Exact `L⁴` Parseval Identity**: `(1 / N²) ∑_ξ ‖f̂(ξ)‖⁴ = ∑_w ‖(f * f)(w)‖²`. -/
theorem parseval_L4_2D {N : ℕ} [NeZero N] (f : ZMod N × ZMod N → ℂ) :
    ((1 : ℝ) / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, ‖dft2D N f ξ‖ ^ 4 =
      ∑ w : ZMod N × ZMod N, ‖conv2D N f f w‖ ^ 2 := by
  have h := parseval_2D (N := N) (conv2D N f f)
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [dft2D_conv2D, norm_mul]
  ring

/-! ### 2. Non-Collinear 2-Step Kernel & Exact Eq. (29) Fourier Decomposition -/

/-- Exact one-step height kernel on `(-n, n)²`:
    `K₀(w) = n / r_∞(primVec w)` when `w ≠ 0`, `‖w‖_∞ < n`, and `r_∞(primVec w) > E_lo`. -/
noncomputable def K0 (n : ℕ) (E_lo : ℝ) (w : ℤ × ℤ) : ℝ :=
  if E_lo < (rInfVec (primVec w) : ℝ) ∧ w ≠ (0, 0) ∧ w.1.natAbs < n ∧ w.2.natAbs < n then
    (n : ℝ) / (rInfVec (primVec w) : ℝ)
  else 0

/-- Low-height part `K_≤` (`r_∞(primVec w) ≤ E_max`). -/
noncomputable def K_le (n : ℕ) (E_lo E_max : ℝ) (w : ℤ × ℤ) : ℝ :=
  if (rInfVec (primVec w) : ℝ) ≤ E_max then K0 n E_lo w else 0

/-- Steep part `K_>` (`r_∞(primVec w) > E_max`). -/
noncomputable def K_gt (n : ℕ) (E_lo E_max : ℝ) (w : ℤ × ℤ) : ℝ :=
  if E_max < (rInfVec (primVec w) : ℝ) then K0 n E_lo w else 0

lemma K0_nonneg (n : ℕ) (E_lo : ℝ) (w : ℤ × ℤ) : 0 ≤ K0 n E_lo w := by
  unfold K0; split_ifs <;> positivity

lemma K_le_nonneg (n : ℕ) (E_lo E_max : ℝ) (w : ℤ × ℤ) : 0 ≤ K_le n E_lo E_max w := by
  unfold K_le; split_ifs; exact K0_nonneg n E_lo w; exact le_rfl

lemma K_gt_nonneg (n : ℕ) (E_lo E_max : ℝ) (w : ℤ × ℤ) : 0 ≤ K_gt n E_lo E_max w := by
  unfold K_gt; split_ifs; exact K0_nonneg n E_lo w; exact le_rfl

lemma K0_eq_K_le_add_K_gt (n : ℕ) (E_lo E_max : ℝ) (w : ℤ × ℤ) :
    K0 n E_lo w = K_le n E_lo E_max w + K_gt n E_lo E_max w := by
  unfold K_le K_gt
  by_cases h : (rInfVec (primVec w) : ℝ) ≤ E_max
  · have h2 : ¬ (E_max < (rInfVec (primVec w) : ℝ)) := not_lt.mpr h
    simp [h, h2]
  · have h2 : E_max < (rInfVec (primVec w) : ℝ) := lt_of_not_ge h
    simp [h, h2]

lemma K0_eq_zero_of_not_box {n : ℕ} {E_lo : ℝ} {w : ℤ × ℤ}
    (hw : ¬ (w.1.natAbs < n ∧ w.2.natAbs < n)) : K0 n E_lo w = 0 := by
  unfold K0
  split_ifs with h
  · exact absurd ⟨h.2.2.1, h.2.2.2⟩ hw
  · rfl

lemma K_le_eq_zero_of_not_box {n : ℕ} {E_lo E_max : ℝ} {w : ℤ × ℤ}
    (hw : ¬ (w.1.natAbs < n ∧ w.2.natAbs < n)) : K_le n E_lo E_max w = 0 := by
  unfold K_le; rw [K0_eq_zero_of_not_box hw]; simp

lemma K_gt_eq_zero_of_not_box {n : ℕ} {E_lo E_max : ℝ} {w : ℤ × ℤ}
    (hw : ¬ (w.1.natAbs < n ∧ w.2.natAbs < n)) : K_gt n E_lo E_max w = 0 := by
  unfold K_gt; rw [K0_eq_zero_of_not_box hw]; simp

/-- **Key Parallel Height Invariance**:
    Two parallel nonzero integer vectors `u, v` (`det2 u v = 0`) have the EXACT same
    primitive `ℓ^∞` height `rInfVec (primVec u) = rInfVec (primVec v)`! -/
theorem parallel_same_rInfPrim {u v : ℤ × ℤ} (hu : u ≠ (0, 0)) (hv : v ≠ (0, 0))
    (hPar : det2 u v = 0) :
    rInfVec (primVec u) = rInfVec (primVec v) := by
  set eu := primVec u
  set ev := primVec v
  have hPrimU : IsPrimitiveVec eu := isPrimitiveVec_primVec hu
  have hPrimV : IsPrimitiveVec ev := isPrimitiveVec_primVec hv
  have hgu : gcdVec u ≠ 0 := (gcdVec_pos_of_ne_zero hu).ne'
  have hgv : gcdVec v ≠ 0 := (gcdVec_pos_of_ne_zero hv).ne'
  have hEqU := mul_primVec_eq u
  have hEqV := mul_primVec_eq v
  have hu1 : u.1 = (gcdVec u : ℤ) * eu.1 := (congrArg Prod.fst hEqU).symm
  have hu2 : u.2 = (gcdVec u : ℤ) * eu.2 := (congrArg Prod.snd hEqU).symm
  have hv1 : v.1 = (gcdVec v : ℤ) * ev.1 := (congrArg Prod.fst hEqV).symm
  have hv2 : v.2 = (gcdVec v : ℤ) * ev.2 := (congrArg Prod.snd hEqV).symm
  have hDetPrim : det2 eu ev = 0 := by
    have hMul : ((gcdVec u : ℤ) * (gcdVec v : ℤ)) * det2 eu ev = 0 := by
      have : ((gcdVec u : ℤ) * (gcdVec v : ℤ)) * det2 eu ev = det2 u v := by
        unfold det2; rw [hu1, hu2, hv1, hv2]; ring
      rw [this, hPar]
    have hNe : (gcdVec u : ℤ) * (gcdVec v : ℤ) ≠ 0 :=
      mul_ne_zero (Int.natCast_ne_zero.mpr hgu) (Int.natCast_ne_zero.mpr hgv)
    exact (mul_eq_zero.mp hMul).resolve_left hNe
  have hCross : eu.1.natAbs * ev.2.natAbs = eu.2.natAbs * ev.1.natAbs := by
    have hZ : eu.1 * ev.2 = eu.2 * ev.1 := sub_eq_zero.mp hDetPrim
    have hAbs := congrArg Int.natAbs hZ
    simpa [Int.natAbs_mul] using hAbs
  have hCopU : Nat.Coprime eu.1.natAbs eu.2.natAbs := hPrimU
  have hCopV : Nat.Coprime ev.1.natAbs ev.2.natAbs := hPrimV
  have hd1 : eu.1.natAbs ∣ ev.1.natAbs :=
    hCopU.dvd_of_dvd_mul_left (by rw [← hCross]; exact dvd_mul_right _ _)
  have hd2 : ev.1.natAbs ∣ eu.1.natAbs :=
    hCopV.dvd_of_dvd_mul_left (by rw [mul_comm, hCross]; exact dvd_mul_left _ _)
  have hd3 : eu.2.natAbs ∣ ev.2.natAbs :=
    hCopU.symm.dvd_of_dvd_mul_left (by rw [hCross]; exact dvd_mul_right _ _)
  have hd4 : ev.2.natAbs ∣ eu.2.natAbs :=
    hCopV.symm.dvd_of_dvd_mul_left (by rw [mul_comm, ← hCross]; exact dvd_mul_left _ _)
  have h1 : eu.1.natAbs = ev.1.natAbs := Nat.dvd_antisymm hd1 hd2
  have h2 : eu.2.natAbs = ev.2.natAbs := Nat.dvd_antisymm hd3 hd4
  unfold rInfVec
  rw [h1, h2]

/-- Standard integer box convolution on `intBox n`. -/
noncomputable def convZ (n : ℕ) (f g : ℤ × ℤ → ℝ) (w : ℤ × ℤ) : ℝ :=
  ∑ u ∈ intBox n, f u * g (w.1 - u.1, w.2 - u.2)

/-- Non-collinear integer convolution `(f *_{∦} g)(w) = ∑_{det(u, w-u) ≠ 0} f(u) g(w-u)`. -/
noncomputable def convNoncolZ (n : ℕ) (f g : ℤ × ℤ → ℝ) (w : ℤ × ℤ) : ℝ :=
  ∑ u ∈ intBox n, if det2 u (w.1 - u.1, w.2 - u.2) ≠ 0 then f u * g (w.1 - u.1, w.2 - u.2) else 0

/-- Collinear integer convolution `(f *_∥ g)(w) = ∑_{det(u, w-u) = 0} f(u) g(w-u)`. -/
noncomputable def convColZ (n : ℕ) (f g : ℤ × ℤ → ℝ) (w : ℤ × ℤ) : ℝ :=
  ∑ u ∈ intBox n, if det2 u (w.1 - u.1, w.2 - u.2) = 0 then f u * g (w.1 - u.1, w.2 - u.2) else 0

lemma convZ_eq_noncol_add_col (n : ℕ) (f g : ℤ × ℤ → ℝ) (w : ℤ × ℤ) :
    convZ n f g w = convNoncolZ n f g w + convColZ n f g w := by
  unfold convZ convNoncolZ convColZ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : det2 u (w.1 - u.1, w.2 - u.2) = 0 <;> simp [h]

/-- **Crucial Cross-Collinear Vanishing (`K_≤ *_∥ K_> ≡ 0`)**:
    Because parallel nonzero vectors have identical primitive `ℓ^∞` height, NO pair `(u, w-u)`
    can simultaneously satisfy `K_≤(u) ≠ 0`, `K_>(w-u) ≠ 0`, and `u ∥ (w - u)`! -/
theorem convCol_K_le_K_gt_eq_zero (n : ℕ) (E_lo E_max : ℝ) (w : ℤ × ℤ) :
    convColZ n (K_le n E_lo E_max) (K_gt n E_lo E_max) w = 0 := by
  unfold convColZ
  refine Finset.sum_eq_zero fun u _ => ?_
  split_ifs with hPar
  · by_cases hu : K_le n E_lo E_max u = 0
    · rw [hu, zero_mul]
    · by_cases hv : K_gt n E_lo E_max (w.1 - u.1, w.2 - u.2) = 0
      · rw [hv, mul_zero]
      · exfalso
        have huLe : (rInfVec (primVec u) : ℝ) ≤ E_max := by
          unfold K_le at hu; split_ifs at hu with h; exact h; exact absurd rfl hu
        have hvGt : E_max < (rInfVec (primVec (w.1 - u.1, w.2 - u.2)) : ℝ) := by
          unfold K_gt at hv; split_ifs at hv with h; exact h; exact absurd rfl hv
        have huNe : u ≠ (0, 0) := by
          simp only [K_le, K0] at hu; split_ifs at hu <;> simp_all
        have hvNe : (w.1 - u.1, w.2 - u.2) ≠ (0, 0) := by
          simp only [K_gt, K0] at hv; split_ifs at hv <;> simp_all
        have hSame := parallel_same_rInfPrim huNe hvNe hPar
        rw [hSame] at huLe
        linarith
  · rfl

theorem convCol_K_gt_K_le_eq_zero (n : ℕ) (E_lo E_max : ℝ) (w : ℤ × ℤ) :
    convColZ n (K_gt n E_lo E_max) (K_le n E_lo E_max) w = 0 := by
  unfold convColZ
  refine Finset.sum_eq_zero fun u _ => ?_
  split_ifs with hPar
  · by_cases hu : K_gt n E_lo E_max u = 0
    · rw [hu, zero_mul]
    · by_cases hv : K_le n E_lo E_max (w.1 - u.1, w.2 - u.2) = 0
      · rw [hv, mul_zero]
      · exfalso
        have huGt : E_max < (rInfVec (primVec u) : ℝ) := by
          unfold K_gt at hu; split_ifs at hu with h; exact h; exact absurd rfl hu
        have hvLe : (rInfVec (primVec (w.1 - u.1, w.2 - u.2)) : ℝ) ≤ E_max := by
          unfold K_le at hv; split_ifs at hv with h; exact h; exact absurd rfl hv
        have huNe : u ≠ (0, 0) := by
          simp only [K_gt, K0] at hu; split_ifs at hu <;> simp_all
        have hvNe : (w.1 - u.1, w.2 - u.2) ≠ (0, 0) := by
          simp only [K_le, K0] at hv; split_ifs at hv <;> simp_all
        have hSame := parallel_same_rInfPrim huNe hvNe hPar
        rw [hSame] at huGt
        linarith
  · rfl

/-- Exact physical-space identity for the non-collinear 2-step kernel:
    `K^{(2)} = K_≤^{(2)} + K_≤ * K_> + K_> * K_≤ + K_> * K_> - K_{>, ∥}^{(2)}`. -/
theorem K2_noncol_physical_decomp (n : ℕ) (E_lo E_max : ℝ) (w : ℤ × ℤ) :
    convNoncolZ n (K0 n E_lo) (K0 n E_lo) w =
      convNoncolZ n (K_le n E_lo E_max) (K_le n E_lo E_max) w +
      convZ n (K_le n E_lo E_max) (K_gt n E_lo E_max) w +
      convZ n (K_gt n E_lo E_max) (K_le n E_lo E_max) w +
      convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) w -
      convColZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) w := by
  have h1 : convNoncolZ n (K_le n E_lo E_max) (K_gt n E_lo E_max) w =
      convZ n (K_le n E_lo E_max) (K_gt n E_lo E_max) w := by
    have := convZ_eq_noncol_add_col n (K_le n E_lo E_max) (K_gt n E_lo E_max) w
    rw [convCol_K_le_K_gt_eq_zero] at this; linarith
  have h2 : convNoncolZ n (K_gt n E_lo E_max) (K_le n E_lo E_max) w =
      convZ n (K_gt n E_lo E_max) (K_le n E_lo E_max) w := by
    have := convZ_eq_noncol_add_col n (K_gt n E_lo E_max) (K_le n E_lo E_max) w
    rw [convCol_K_gt_K_le_eq_zero] at this; linarith
  have h3 : convNoncolZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) w =
      convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) w -
      convColZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) w := by
    have := convZ_eq_noncol_add_col n (K_gt n E_lo E_max) (K_gt n E_lo E_max) w
    linarith
  rw [← h1, ← h2, add_sub_assoc, ← h3]
  unfold convNoncolZ
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [K0_eq_K_le_add_K_gt n E_lo E_max u,
        K0_eq_K_le_add_K_gt n E_lo E_max (w.1 - u.1, w.2 - u.2)]
    ring
  · ring

/-! ### 3. Zero Wrap-Around Embedding into `𝕋_N²` (`N ≥ 4n`) and Eq. (29) -/

/-- Canonical projection `ℤ × ℤ → 𝕋_N²`. -/
def toTorus (N : ℕ) (w : ℤ × ℤ) : ZMod N × ZMod N :=
  ((w.1 : ZMod N), (w.2 : ZMod N))

lemma toTorus_add (N : ℕ) (u v : ℤ × ℤ) :
    toTorus N (u.1 + v.1, u.2 + v.2) = toTorus N u + toTorus N v := by
  unfold toTorus; ext <;> simp

lemma toTorus_sub (N : ℕ) (u v : ℤ × ℤ) :
    toTorus N (u.1 - v.1, u.2 - v.2) = toTorus N u - toTorus N v := by
  unfold toTorus; ext <;> simp

/-- Injectivity of `toTorus N` on `(-2n, 2n)²` whenever `N ≥ 4n`. -/
lemma toTorus_injOn_open2n {N n : ℕ} (hN : 4 * n ≤ N) :
    Set.InjOn (toTorus N) {w : ℤ × ℤ | w.1.natAbs < 2 * n ∧ w.2.natAbs < 2 * n} := by
  intro u hu v hv hEq
  rcases hu with ⟨hu1, hu2⟩
  rcases hv with ⟨hv1, hv2⟩
  have h1 : (u.1 : ZMod N) = (v.1 : ZMod N) := congrArg Prod.fst hEq
  have h2 : (u.2 : ZMod N) = (v.2 : ZMod N) := congrArg Prod.snd hEq
  have hd1 : (N : ℤ) ∣ u.1 - v.1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr h1
  have hd2 : (N : ℤ) ∣ u.2 - v.2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr h2
  have habs1 : (u.1 - v.1).natAbs < N := by
    have : (u.1 - v.1).natAbs ≤ u.1.natAbs + v.1.natAbs := Int.natAbs_sub_le u.1 v.1
    omega
  have habs2 : (u.2 - v.2).natAbs < N := by
    have : (u.2 - v.2).natAbs ≤ u.2.natAbs + v.2.natAbs := Int.natAbs_sub_le u.2 v.2
    omega
  have hNat1 : N ∣ (u.1 - v.1).natAbs := Int.natCast_dvd.mp hd1
  have hNat2 : N ∣ (u.2 - v.2).natAbs := Int.natCast_dvd.mp hd2
  have hz1 : (u.1 - v.1).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hNat1 habs1
  have hz2 : (u.2 - v.2).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hNat2 habs2
  exact Prod.ext (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz1))
                 (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz2))

/-- Open integer box `(-R, R)²` as a `Finset`. -/
def openBox (R : ℕ) : Finset (ℤ × ℤ) :=
  (intBox R).filter (fun w => w.1.natAbs < R ∧ w.2.natAbs < R)

lemma mem_openBox_iff {R : ℕ} {w : ℤ × ℤ} :
    w ∈ openBox R ↔ w.1.natAbs < R ∧ w.2.natAbs < R := by
  simp only [openBox, Finset.mem_filter, intBox, Finset.mem_product, Finset.mem_Icc]
  omega

/-- Zero wrap-around embedding of a real function supported on `(-2n, 2n)²` into `𝕋_N² → ℂ`. -/
noncomputable def embedTorus (N n : ℕ) (f : ℤ × ℤ → ℝ) (z : ZMod N × ZMod N) : ℂ :=
  ∑ w ∈ openBox (2 * n), if toTorus N w = z then (f w : ℂ) else 0

lemma embedTorus_add (N n : ℕ) (f g : ℤ × ℤ → ℝ) (z : ZMod N × ZMod N) :
    embedTorus N n (fun w => f w + g w) z = embedTorus N n f z + embedTorus N n g z := by
  unfold embedTorus
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

lemma embedTorus_sub (N n : ℕ) (f g : ℤ × ℤ → ℝ) (z : ZMod N × ZMod N) :
    embedTorus N n (fun w => f w - g w) z = embedTorus N n f z - embedTorus N n g z := by
  unfold embedTorus
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

lemma embedTorus_toTorus {N n : ℕ} (hN : 4 * n ≤ N) (f : ℤ × ℤ → ℝ)
    {w : ℤ × ℤ} (hw : w ∈ openBox (2 * n)) :
    embedTorus N n f (toTorus N w) = (f w : ℂ) := by
  unfold embedTorus
  rw [Finset.sum_eq_single w]
  · simp
  · intro u hu huw
    have hNe : toTorus N u ≠ toTorus N w := by
      intro hEq
      exact huw (toTorus_injOn_open2n hN (mem_openBox_iff.mp hu) (mem_openBox_iff.mp hw) hEq)
    simp [hNe]
  · intro h; exact absurd hw h

/-- **Zero Wrap-Around Torus Convolution Identity**:
    For any `f, g : ℤ × ℤ → ℝ` supported inside `(-n, n)²` and `N ≥ 4n`,
    `conv2D N (embedTorus N n f) (embedTorus N n g) = embedTorus N n (convZ n f g)`! -/
theorem conv2D_embedTorus_eq {N n : ℕ} [NeZero N] (_hN : 4 * n ≤ N)
    (f g : ℤ × ℤ → ℝ)
    (hf : ∀ w, ¬ (w.1.natAbs < n ∧ w.2.natAbs < n) → f w = 0)
    (hg : ∀ w, ¬ (w.1.natAbs < n ∧ w.2.natAbs < n) → g w = 0)
    (z : ZMod N × ZMod N) :
    conv2D N (embedTorus N n f) (embedTorus N n g) z =
      embedTorus N n (convZ n f g) z := by
  unfold conv2D
  -- Expand embedTorus on both sides as sums over `openBox n`
  have hEmbF : ∀ x, embedTorus N n f x =
      ∑ u ∈ openBox n, if toTorus N u = x then (f u : ℂ) else 0 := by
    intro x
    unfold embedTorus
    symm
    refine Finset.sum_subset (by
      intro u hu; rw [mem_openBox_iff] at hu ⊢; omega) ?_
    intro u _ huNot
    have h0 : f u = 0 := hf u (fun h => huNot (mem_openBox_iff.mpr h))
    simp [h0]
  have hEmbG : ∀ x, embedTorus N n g x =
      ∑ v ∈ openBox n, if toTorus N v = x then (g v : ℂ) else 0 := by
    intro x
    unfold embedTorus
    symm
    refine Finset.sum_subset (by
      intro v hv; rw [mem_openBox_iff] at hv ⊢; omega) ?_
    intro v _ hvNot
    have h0 : g v = 0 := hg v (fun h => hvNot (mem_openBox_iff.mpr h))
    simp [h0]
  simp_rw [hEmbF, hEmbG]
  have hLHS :
      ∑ x : ZMod N × ZMod N,
        (∑ u ∈ openBox n, if toTorus N u = x then (f u : ℂ) else 0) *
        (∑ v ∈ openBox n, if toTorus N v = z - x then (g v : ℂ) else 0) =
      ∑ u ∈ openBox n, ∑ v ∈ openBox n,
        if toTorus N (u.1 + v.1, u.2 + v.2) = z then ((f u * g v : ℝ) : ℂ) else 0 := by
    have hExpand : ∀ x : ZMod N × ZMod N,
        (∑ u ∈ openBox n, if toTorus N u = x then (f u : ℂ) else 0) *
        (∑ v ∈ openBox n, if toTorus N v = z - x then (g v : ℂ) else 0) =
        ∑ u ∈ openBox n, ∑ v ∈ openBox n,
          (if toTorus N u = x ∧ toTorus N v = z - x then ((f u * g v : ℝ) : ℂ) else 0) := by
      intro x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp_all
    simp_rw [hExpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single (toTorus N u)]
    · have hIff : (toTorus N u = toTorus N u ∧ toTorus N v = z - toTorus N u) ↔
          toTorus N (u.1 + v.1, u.2 + v.2) = z := by
        rw [toTorus_add, eq_sub_iff_add_eq, add_comm]
        simp
      split_ifs <;> simp_all
    · intro x _ hxu
      simp [Ne.symm hxu]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hLHS]
  -- Now compare with `embedTorus N n (convZ n f g) z`
  unfold embedTorus
  have hRHS :
      ∑ w ∈ openBox (2 * n), (if toTorus N w = z then (convZ n f g w : ℂ) else 0) =
      ∑ u ∈ openBox n, ∑ w ∈ openBox (2 * n),
        if toTorus N w = z then ((f u * g (w.1 - u.1, w.2 - u.2) : ℝ) : ℂ) else 0 := by
    have hConvOpen : ∀ w, (convZ n f g w : ℂ) =
        ∑ u ∈ openBox n, ((f u * g (w.1 - u.1, w.2 - u.2) : ℝ) : ℂ) := by
      intro w
      unfold convZ
      rw [Complex.ofReal_sum]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro u hu huNot
      have h0 : f u = 0 := hf u (fun h => huNot (mem_openBox_iff.mpr h))
      simp [h0]
    simp_rw [hConvOpen]
    have hPush : ∀ w ∈ openBox (2 * n),
        (if toTorus N w = z then ∑ u ∈ openBox n, ((f u * g (w.1 - u.1, w.2 - u.2) : ℝ) : ℂ) else 0) =
        ∑ u ∈ openBox n, if toTorus N w = z then ((f u * g (w.1 - u.1, w.2 - u.2) : ℝ) : ℂ) else 0 := by
      intro w _; split_ifs <;> simp
    rw [Finset.sum_congr rfl hPush, Finset.sum_comm]
  rw [hRHS]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huB := mem_openBox_iff.mp hu
  symm
  -- Biject `v ∈ openBox n` with `w = u + v ∈ openBox (2 * n)` (for terms where `g(w - u) ≠ 0`)
  let img := (openBox n).image (fun v : ℤ × ℤ => (u.1 + v.1, u.2 + v.2))
  have hImgSub : img ⊆ openBox (2 * n) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    have hvB := mem_openBox_iff.mp hv
    rw [mem_openBox_iff]
    have h1 : (u.1 + v.1).natAbs ≤ u.1.natAbs + v.1.natAbs := Int.natAbs_add_le _ _
    have h2 : (u.2 + v.2).natAbs ≤ u.2.natAbs + v.2.natAbs := Int.natAbs_add_le _ _
    omega
  have hRestrict :
      ∑ w ∈ openBox (2 * n), (if toTorus N w = z then ((f u * g (w.1 - u.1, w.2 - u.2) : ℝ) : ℂ) else 0) =
      ∑ w ∈ img, (if toTorus N w = z then ((f u * g (w.1 - u.1, w.2 - u.2) : ℝ) : ℂ) else 0) := by
    symm
    refine Finset.sum_subset hImgSub ?_
    intro w _ hwNot
    have hg0 : g (w.1 - u.1, w.2 - u.2) = 0 := by
      apply hg
      intro hMem
      apply hwNot
      refine Finset.mem_image.mpr ⟨(w.1 - u.1, w.2 - u.2), mem_openBox_iff.mpr hMem, ?_⟩
      ext <;> ring
    simp [hg0]
  rw [hRestrict]
  rw [Finset.sum_image (by
    intro v₁ _ v₂ _ hEq
    have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
    exact Prod.ext (by linarith) (by linarith))]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hSub : ((u.1 + v.1) - u.1, (u.2 + v.2) - u.2) = v := by ext <;> ring
  rw [hSub]

/-- **Eq. (29) Exact 2D Torus Fourier Decomposition of the Non-Collinear 2-Step Kernel**:
    For every `N ≥ 4n` and every frequency `ξ ∈ 𝕋_N²`:
    ```
      K̂^{(2)}(ξ) = K̂_≤^{(2)}(ξ) + 2 · K̂_≤(ξ) · K̂_>(ξ) + K̂_>(ξ)² - K̂_{>,∥}^{(2)}(ξ).
    ``` -/
theorem fourier_K2_exact {N n : ℕ} [NeZero N] (hN : 4 * n ≤ N)
    (E_lo E_max : ℝ) (ξ : ZMod N × ZMod N) :
    dft2D N (embedTorus N n (convNoncolZ n (K0 n E_lo) (K0 n E_lo))) ξ =
      dft2D N (embedTorus N n (convNoncolZ n (K_le n E_lo E_max) (K_le n E_lo E_max))) ξ +
      2 * dft2D N (embedTorus N n (K_le n E_lo E_max)) ξ *
          dft2D N (embedTorus N n (K_gt n E_lo E_max)) ξ +
      (dft2D N (embedTorus N n (K_gt n E_lo E_max)) ξ) ^ 2 -
      dft2D N (embedTorus N n (convColZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max))) ξ := by
  have hPt : embedTorus N n (convNoncolZ n (K0 n E_lo) (K0 n E_lo)) =
      fun z =>
        embedTorus N n (convNoncolZ n (K_le n E_lo E_max) (K_le n E_lo E_max)) z +
        embedTorus N n (convZ n (K_le n E_lo E_max) (K_gt n E_lo E_max)) z +
        embedTorus N n (convZ n (K_gt n E_lo E_max) (K_le n E_lo E_max)) z +
        embedTorus N n (convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max)) z -
        embedTorus N n (convColZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max)) z := by
    funext z
    have hFun : convNoncolZ n (K0 n E_lo) (K0 n E_lo) =
        fun w =>
          convNoncolZ n (K_le n E_lo E_max) (K_le n E_lo E_max) w +
          convZ n (K_le n E_lo E_max) (K_gt n E_lo E_max) w +
          convZ n (K_gt n E_lo E_max) (K_le n E_lo E_max) w +
          convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) w -
          convColZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max) w :=
      funext (K2_noncol_physical_decomp n E_lo E_max)
    rw [hFun, embedTorus_sub, embedTorus_add, embedTorus_add, embedTorus_add]
  rw [hPt, dft2D_sub, dft2D_add, dft2D_add, dft2D_add]
  have hConv1 : embedTorus N n (convZ n (K_le n E_lo E_max) (K_gt n E_lo E_max)) =
      conv2D N (embedTorus N n (K_le n E_lo E_max)) (embedTorus N n (K_gt n E_lo E_max)) :=
    funext fun z => (conv2D_embedTorus_eq hN _ _
      (fun _ h => K_le_eq_zero_of_not_box h) (fun _ h => K_gt_eq_zero_of_not_box h) z).symm
  have hConv2 : embedTorus N n (convZ n (K_gt n E_lo E_max) (K_le n E_lo E_max)) =
      conv2D N (embedTorus N n (K_gt n E_lo E_max)) (embedTorus N n (K_le n E_lo E_max)) :=
    funext fun z => (conv2D_embedTorus_eq hN _ _
      (fun _ h => K_gt_eq_zero_of_not_box h) (fun _ h => K_le_eq_zero_of_not_box h) z).symm
  have hConv3 : embedTorus N n (convZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max)) =
      conv2D N (embedTorus N n (K_gt n E_lo E_max)) (embedTorus N n (K_gt n E_lo E_max)) :=
    funext fun z => (conv2D_embedTorus_eq hN _ _
      (fun _ h => K_gt_eq_zero_of_not_box h) (fun _ h => K_gt_eq_zero_of_not_box h) z).symm
  rw [hConv1, hConv2, hConv3, dft2D_conv2D, dft2D_conv2D, dft2D_conv2D]
  ring

/-! ### 4. Estimates (a) & (b): Sharp `L¹`, Non-Collinear `L²` Parseval, and Collinear `L¹` Bounds -/

/-- Exact `L²` sum identity on `𝕋_N²` for a real function supported in `(-2n, 2n)²`. -/
lemma sum_normSq_embedTorus {N n : ℕ} [NeZero N] (hN : 4 * n ≤ N) (f : ℤ × ℤ → ℝ) :
    ∑ z : ZMod N × ZMod N, ‖embedTorus N n f z‖ ^ 2 = ∑ w ∈ openBox (2 * n), (f w) ^ 2 := by
  let img := (openBox (2 * n)).image (toTorus N)
  have hZero : ∀ z : ZMod N × ZMod N, z ∉ img → embedTorus N n f z = 0 := by
    intro z hz
    unfold embedTorus
    refine Finset.sum_eq_zero fun w hw => ?_
    have hNe : toTorus N w ≠ z := fun hEq => hz (Finset.mem_image.mpr ⟨w, hw, hEq⟩)
    simp [hNe]
  have hRestrict : ∑ z : ZMod N × ZMod N, ‖embedTorus N n f z‖ ^ 2 =
      ∑ z ∈ img, ‖embedTorus N n f z‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro z _ hz; rw [hZero z hz]; simp
  rw [hRestrict]
  rw [Finset.sum_image (by
    intro u hu v hv hEq
    exact toTorus_injOn_open2n hN (mem_openBox_iff.mp hu) (mem_openBox_iff.mp hv) hEq)]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [embedTorus_toTorus hN f hw, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Exact `L¹` sum identity on `𝕋_N²` for a nonnegative real function supported in `(-2n, 2n)²`. -/
lemma sum_norm_embedTorus {N n : ℕ} [NeZero N] (hN : 4 * n ≤ N) (f : ℤ × ℤ → ℝ)
    (hf : ∀ w, 0 ≤ f w) :
    ∑ z : ZMod N × ZMod N, ‖embedTorus N n f z‖ = ∑ w ∈ openBox (2 * n), f w := by
  let img := (openBox (2 * n)).image (toTorus N)
  have hZero : ∀ z : ZMod N × ZMod N, z ∉ img → embedTorus N n f z = 0 := by
    intro z hz
    unfold embedTorus
    refine Finset.sum_eq_zero fun w hw => ?_
    have hNe : toTorus N w ≠ z := fun hEq => hz (Finset.mem_image.mpr ⟨w, hw, hEq⟩)
    simp [hNe]
  have hRestrict : ∑ z : ZMod N × ZMod N, ‖embedTorus N n f z‖ =
      ∑ z ∈ img, ‖embedTorus N n f z‖ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro z _ hz; rw [hZero z hz]; simp
  rw [hRestrict]
  rw [Finset.sum_image (by
    intro u hu v hv hEq
    exact toTorus_injOn_open2n hN (mem_openBox_iff.mp hu) (mem_openBox_iff.mp hv) hEq)]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [embedTorus_toTorus hN f hw, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf w)]

/-- Elementary helper: for any primitive `e` with `rInfVec e = r ≥ 1`, the number of `u ∈ openBox n`
    with `primVec u = e` is at most `n / r` (real bound `≤ (n : ℝ) / r`). -/
lemma card_primVec_eq_openBox_le (n r : ℕ) (hr : 1 ≤ r) (e : ℤ × ℤ) (he : rInfVec e = r) :
    (((openBox n).filter (fun u => u ≠ (0, 0) ∧ primVec u = e)).card : ℝ) ≤
      (n : ℝ) / (r : ℝ) := by
  set S := (openBox n).filter (fun u => u ≠ (0, 0) ∧ primVec u = e)
  have hInj : Set.InjOn gcdVec S := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have h1 := (Finset.mem_filter.mp hu₁).2.2
    have h2 := (Finset.mem_filter.mp hu₂).2.2
    rw [← mul_primVec_eq u₁, ← mul_primVec_eq u₂, hEq, h1, h2]
  have hSub : S.image gcdVec ⊆ Finset.Icc 1 (n / r) := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
    have huF := Finset.mem_filter.mp hu
    have huB := mem_openBox_iff.mp huF.1
    have hgPos : 1 ≤ gcdVec u := gcdVec_pos_of_ne_zero huF.2.1
    have hEq := mul_primVec_eq u
    have h1 : u.1.natAbs = gcdVec u * e.1.natAbs := by
      have := congrArg (fun p : ℤ × ℤ => p.1.natAbs) hEq.symm
      rw [huF.2.2] at this; simpa [Int.natAbs_mul] using this
    have h2 : u.2.natAbs = gcdVec u * e.2.natAbs := by
      have := congrArg (fun p : ℤ × ℤ => p.2.natAbs) hEq.symm
      rw [huF.2.2] at this; simpa [Int.natAbs_mul] using this
    have hInf : rInfVec u = gcdVec u * r := by
      unfold rInfVec; rw [h1, h2, Nat.mul_max_mul_left]; exact congrArg (gcdVec u * ·) he
    have hInfLt : gcdVec u * r ≤ n := by
      rw [← hInf]; unfold rInfVec; omega
    exact Finset.mem_Icc.mpr ⟨hgPos, (Nat.le_div_iff_mul_le (by omega)).mpr hInfLt⟩
  have hCardNat : S.card ≤ n / r := by
    calc S.card = (S.image gcdVec).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ (Finset.Icc 1 (n / r)).card := Finset.card_le_card hSub
      _ = n / r := by simp
  have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (S.card : ℝ) ≤ ((n / r : ℕ) : ℝ) := by exact_mod_cast hCardNat
    _ ≤ (n : ℝ) / (r : ℝ) := Nat.cast_div_le

/-- **Estimate (a) Sharp Shell `L¹` Bound**:
    Summing `K₀(u)` over all `u ∈ openBox n` with `r_min ≤ rInfVec (primVec u) ≤ r_max` (`1 ≤ r_min`)
    yields at most `12 * n² * ∑_{r ∈ Icc r_min r_max} (1 / r)`.
    In particular:
    - for `r_min = 1, r_max = n`: `‖K₀‖_{L¹} ≤ 12 * n² * (1 + ln n)`;
    - for `r_min = ⌈E_max⌉, r_max = n`: `‖K_>‖_{L¹} ≤ 12 * n² * (1 / r_min + ln(n / r_min))`
      (giving the exact `O(δ₀ n² ln n)` steep saving when `E_max = n^{1 - δ₀}`!). -/
theorem L1_K_shell_le (n r_min r_max : ℕ) (hMin : 1 ≤ r_min) (E_lo : ℝ) :
    ∑ u ∈ (openBox n).filter (fun u => r_min ≤ rInfVec (primVec u) ∧ rInfVec (primVec u) ≤ r_max),
      K0 n E_lo u ≤
    12 * (n : ℝ) ^ 2 * ∑ r ∈ Finset.Icc r_min r_max, (1 : ℝ) / (r : ℝ) := by
  set S := (openBox n).filter (fun u => r_min ≤ rInfVec (primVec u) ∧ rInfVec (primVec u) ≤ r_max)
  have hPartR : S = (Finset.Icc r_min r_max).biUnion
      (fun r => S.filter (fun u => rInfVec (primVec u) = r)) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · intro hu
      have hB := (Finset.mem_filter.mp hu).2
      exact ⟨rInfVec (primVec u), hB, hu, rfl⟩
    · rintro ⟨_, _, hu, _⟩; exact hu
  have hDisjR : (Finset.Icc r_min r_max : Set ℕ).PairwiseDisjoint
      (fun r => S.filter (fun u => rInfVec (primVec u) = r)) := by
    intro r₁ _ r₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  conv_lhs => rw [hPartR]
  rw [Finset.sum_biUnion hDisjR, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  have hr1 : 1 ≤ r := le_trans hMin (Finset.mem_Icc.mp hr).1
  have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  set Sr := S.filter (fun u => rInfVec (primVec u) = r)
  set Er := (intBox r).filter (fun e => rInfVec e = r)
  have hSrSub : Sr.filter (fun u => u ≠ (0, 0)) ⊆
      Er.biUnion (fun e => (openBox n).filter (fun u => u ≠ (0, 0) ∧ primVec u = e)) := by
    intro u hu
    have huF := Finset.mem_filter.mp hu
    have huS := Finset.mem_filter.mp huF.1
    have huO := (Finset.mem_filter.mp huS.1).1
    have hre : rInfVec (primVec u) = r := huS.2
    refine Finset.mem_biUnion.mpr ⟨primVec u, ?_, Finset.mem_filter.mpr ⟨huO, huF.2, rfl⟩⟩
    refine Finset.mem_filter.mpr ⟨?_, hre⟩
    simp only [intBox, Finset.mem_product, Finset.mem_Icc]
    unfold rInfVec at hre
    have h1 : (primVec u).1.natAbs ≤ r := by omega
    have h2 : (primVec u).2.natAbs ≤ r := by omega
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hSumZero : ∑ u ∈ Sr, K0 n E_lo u = ∑ u ∈ Sr.filter (fun u => u ≠ (0, 0)), K0 n E_lo u := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro u _ hu0
    have hEq0 : u = (0, 0) := by
      by_contra hne; exact hu0 (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
    subst hEq0; unfold K0; simp
  rw [hSumZero]
  have hEach : ∀ u ∈ Sr.filter (fun u => u ≠ (0, 0)), K0 n E_lo u ≤ (n : ℝ) / (r : ℝ) := by
    intro u hu
    have hre : rInfVec (primVec u) = r := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    unfold K0
    split_ifs
    · rw [hre]
    · positivity
  calc ∑ u ∈ Sr.filter (fun u => u ≠ (0, 0)), K0 n E_lo u
      ≤ ∑ _u ∈ Sr.filter (fun u => u ≠ (0, 0)), (n : ℝ) / (r : ℝ) := Finset.sum_le_sum hEach
    _ = ((Sr.filter (fun u => u ≠ (0, 0))).card : ℝ) * ((n : ℝ) / (r : ℝ)) := by simp
    _ ≤ (∑ e ∈ Er, (((openBox n).filter (fun u => u ≠ (0, 0) ∧ primVec u = e)).card : ℝ)) *
          ((n : ℝ) / (r : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hNat : (Sr.filter (fun u => u ≠ (0, 0))).card ≤
            ∑ e ∈ Er, ((openBox n).filter (fun u => u ≠ (0, 0) ∧ primVec u = e)).card :=
          le_trans (Finset.card_le_card hSrSub) Finset.card_biUnion_le
        exact_mod_cast hNat
    _ ≤ (∑ _e ∈ Er, (n : ℝ) / (r : ℝ)) * ((n : ℝ) / (r : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Finset.sum_le_sum fun e he => card_primVec_eq_openBox_le n r hr1 e (Finset.mem_filter.mp he).2
    _ = (Er.card : ℝ) * ((n : ℝ) / (r : ℝ)) * ((n : ℝ) / (r : ℝ)) := by simp
    _ ≤ (12 * (r : ℝ)) * ((n : ℝ) / (r : ℝ)) * ((n : ℝ) / (r : ℝ)) := by
        have hEr : (Er.card : ℝ) ≤ 12 * (r : ℝ) := by
          exact_mod_cast card_rInfVec_eq_le r hr1
        nlinarith [show (0 : ℝ) ≤ ((n : ℝ) / (r : ℝ)) * ((n : ℝ) / (r : ℝ)) by positivity]
    _ = 12 * (n : ℝ) ^ 2 * ((1 : ℝ) / (r : ℝ)) := by
        field_simp [hrPos.ne']

/-- **Estimate (b1) Part 1**: The non-collinear 2-step kernel vanishes identically at `w = (0, 0)`! -/
theorem K2_noncol_zero_eq_zero (n : ℕ) (E_lo : ℝ) :
    convNoncolZ n (K0 n E_lo) (K0 n E_lo) (0, 0) = 0 := by
  unfold convNoncolZ
  refine Finset.sum_eq_zero fun u _ => ?_
  have hDet : det2 u (-u.1, -u.2) = 0 := by unfold det2; ring
  simp [hDet]

/-- **Estimate (b1) Part 2 (Pointwise Non-Collinear 4-Cycle Bound)**:
    For EVERY `w ∈ (-2n, 2n)² \ {(0, 0)}`, shifting into `gridBox (4 * n)` and invoking
    `Geometry.lem_four_cycle` gives
    `K^{(2)}(w) ≤ 250 * n² * K² * tauMax (4 * (4 * n)²)` (ZERO collinear blow-up!). -/
theorem K2_noncol_le_four_cycle (n K : ℕ) (hn : 1 ≤ n) (hK : 2 * (4 * n) ≤ 2 ^ K)
    (E_lo : ℝ) (w : ℤ × ℤ) (hw : w ∈ openBox (2 * n)) :
    convNoncolZ n (K0 n E_lo) (K0 n E_lo) w ≤
      250 * (n : ℝ) ^ 2 * (K : ℝ) ^ 2 * (tauMax (4 * (4 * n) ^ 2) : ℝ) := by
  let shift : ℤ × ℤ := (2 * (n : ℤ), 2 * (n : ℤ))
  let v0 : ℤ × ℤ := shift
  let u0 : ℤ × ℤ := (shift.1 + w.1, shift.2 + w.2)
  have hv0 : v0 ∈ gridBox (4 * n) := by
    simp only [v0, shift, gridBox, Finset.mem_product, Finset.mem_Ico]; omega
  have hu0 : u0 ∈ gridBox (4 * n) := by
    have hwB := mem_openBox_iff.mp hw
    simp only [u0, shift, gridBox, Finset.mem_product, Finset.mem_Ico]; omega
  let S := (intBox n).filter (fun u => det2 u (w.1 - u.1, w.2 - u.2) ≠ 0 ∧
    u.1.natAbs < n ∧ u.2.natAbs < n ∧ (w.1 - u.1).natAbs < n ∧ (w.2 - u.2).natAbs < n)
  have hRewrite : convNoncolZ n (K0 n E_lo) (K0 n E_lo) w =
      ∑ u ∈ S, K0 n E_lo u * K0 n E_lo (w.1 - u.1, w.2 - u.2) := by
    unfold convNoncolZ
    symm
    have hSum1 : ∑ u ∈ S, K0 n E_lo u * K0 n E_lo (w.1 - u.1, w.2 - u.2) =
        ∑ u ∈ S, if det2 u (w.1 - u.1, w.2 - u.2) ≠ 0 then
          K0 n E_lo u * K0 n E_lo (w.1 - u.1, w.2 - u.2) else 0 :=
      Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_filter.mp hu).2.1]
    rw [hSum1]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro u hu huNot
    split_ifs with hDet
    · by_cases hB1 : u.1.natAbs < n ∧ u.2.natAbs < n
      · have hB2 : ¬ ((w.1 - u.1).natAbs < n ∧ (w.2 - u.2).natAbs < n) := by
          intro h2; exact huNot (Finset.mem_filter.mpr ⟨hu, hDet, hB1.1, hB1.2, h2.1, h2.2⟩)
        rw [K0_eq_zero_of_not_box (w := (w.1 - u.1, w.2 - u.2)) hB2, mul_zero]
      · rw [K0_eq_zero_of_not_box hB1, zero_mul]
    · rfl
  rw [hRewrite]
  -- Map `u ↦ z = shift + u ∈ gridBox (4 * n) \ L(v0, u0)`
  have hTermLe : ∀ u ∈ S,
      K0 n E_lo u * K0 n E_lo (w.1 - u.1, w.2 - u.2) ≤
      2 * (n : ℝ) ^ 2 * ((1 : ℝ) / (rPair v0 (shift.1 + u.1, shift.2 + u.2) *
                                    rPair u0 (shift.1 + u.1, shift.2 + u.2))) := by
    intro u hu
    by_cases h1 : K0 n E_lo u = 0
    · rw [h1, zero_mul]
      have : 0 ≤ (1 : ℝ) / (rPair v0 (shift.1 + u.1, shift.2 + u.2) *
          rPair u0 (shift.1 + u.1, shift.2 + u.2)) :=
        div_nonneg zero_le_one (mul_nonneg (rPair_nonneg _ _) (rPair_nonneg _ _))
      positivity
    · by_cases h2 : K0 n E_lo (w.1 - u.1, w.2 - u.2) = 0
      · rw [h2, mul_zero]
        have : 0 ≤ (1 : ℝ) / (rPair v0 (shift.1 + u.1, shift.2 + u.2) *
            rPair u0 (shift.1 + u.1, shift.2 + u.2)) :=
          div_nonneg zero_le_one (mul_nonneg (rPair_nonneg _ _) (rPair_nonneg _ _))
        positivity
      · have huNe : u ≠ (0, 0) := by
          unfold K0 at h1; split_ifs at h1 with hc; exact hc.2.1; exact absurd rfl h1
        have hvNe : (w.1 - u.1, w.2 - u.2) ≠ (0, 0) := by
          unfold K0 at h2; split_ifs at h2 with hc; exact hc.2.1; exact absurd rfl h2
        have hK1 : K0 n E_lo u = (n : ℝ) / (rInfVec (primVec u) : ℝ) := by
          unfold K0 at h1 ⊢; split_ifs at h1 ⊢; rfl; exact absurd rfl h1
        have hK2 : K0 n E_lo (w.1 - u.1, w.2 - u.2) =
            (n : ℝ) / (rInfVec (primVec (w.1 - u.1, w.2 - u.2)) : ℝ) := by
          unfold K0 at h2 ⊢; split_ifs at h2 ⊢; rfl; exact absurd rfl h2
        rw [hK1, hK2]
        have hr1Pos : (0 : ℝ) < (rInfVec (primVec u) : ℝ) := by
          have hP := isPrimitiveVec_primVec huNe
          have hge : 1 ≤ rInfVec (primVec u) := by
            unfold IsPrimitiveVec at hP; unfold rInfVec
            by_contra h0
            have ha : (primVec u).1.natAbs = 0 := by omega
            have hb : (primVec u).2.natAbs = 0 := by omega
            rw [ha, hb] at hP; simp at hP
          exact_mod_cast (by omega : 0 < rInfVec (primVec u))
        have hr2Pos : (0 : ℝ) < (rInfVec (primVec (w.1 - u.1, w.2 - u.2)) : ℝ) := by
          have hP := isPrimitiveVec_primVec hvNe
          have hge : 1 ≤ rInfVec (primVec (w.1 - u.1, w.2 - u.2)) := by
            unfold IsPrimitiveVec at hP; unfold rInfVec
            by_contra h0
            have ha : (primVec (w.1 - u.1, w.2 - u.2)).1.natAbs = 0 := by omega
            have hb : (primVec (w.1 - u.1, w.2 - u.2)).2.natAbs = 0 := by omega
            rw [ha, hb] at hP; simp at hP
          exact_mod_cast (by omega : 0 < rInfVec (primVec (w.1 - u.1, w.2 - u.2)))
        have hDiff1 : ((shift.1 + u.1) - v0.1, (shift.2 + u.2) - v0.2) = u := by
          dsimp only [v0]; ext <;> ring
        have hDiff2 : ((shift.1 + u.1) - u0.1, (shift.2 + u.2) - u0.2) =
            (-(w.1 - u.1), -(w.2 - u.2)) := by
          dsimp only [u0]; ext <;> ring
        have hPair1 : rPair v0 (shift.1 + u.1, shift.2 + u.2) ≤
            Real.sqrt 2 * (rInfVec (primVec u) : ℝ) := by
          unfold rPair; rw [hDiff1]; exact rEuclid_le_sqrt_two_mul_rInfVec _
        have hPair2 : rPair u0 (shift.1 + u.1, shift.2 + u.2) ≤
            Real.sqrt 2 * (rInfVec (primVec (w.1 - u.1, w.2 - u.2)) : ℝ) := by
          unfold rPair; rw [hDiff2]
          have hNeg : rEuclid (primVec (-(w.1 - u.1), -(w.2 - u.2))) =
              rEuclid (primVec (w.1 - u.1, w.2 - u.2)) := by
            have hG : gcdVec (-(w.1 - u.1), -(w.2 - u.2)) = gcdVec (w.1 - u.1, w.2 - u.2) := by
              unfold gcdVec
              dsimp only
              rw [Int.natAbs_neg, Int.natAbs_neg]
            have hP : primVec (-(w.1 - u.1), -(w.2 - u.2)) =
                (-(primVec (w.1 - u.1, w.2 - u.2)).1, -(primVec (w.1 - u.1, w.2 - u.2)).2) := by
              have hEq1 := mul_primVec_eq (-(w.1 - u.1), -(w.2 - u.2))
              have hEq2 := mul_primVec_eq (w.1 - u.1, w.2 - u.2)
              have hgNe : (gcdVec (w.1 - u.1, w.2 - u.2) : ℤ) ≠ 0 :=
                Int.natCast_ne_zero.mpr (gcdVec_pos_of_ne_zero hvNe).ne'
              rw [hG] at hEq1
              apply Prod.ext
              · apply mul_left_cancel₀ hgNe
                have a1 := congrArg Prod.fst hEq1
                have a2 := congrArg Prod.fst hEq2
                dsimp only at a1 a2; linarith
              · apply mul_left_cancel₀ hgNe
                have b1 := congrArg Prod.snd hEq1
                have b2 := congrArg Prod.snd hEq2
                dsimp only at b1 b2; linarith
            rw [hP, rEuclid_neg]
          rw [hNeg]; exact rEuclid_le_sqrt_two_mul_rInfVec _
        have hp1Pos : 0 < rPair v0 (shift.1 + u.1, shift.2 + u.2) := by
          unfold rPair; rw [hDiff1]
          apply rEuclid_pos_of_ne_zero
          intro h0; have := mul_primVec_eq u; rw [h0] at this; simp at this; exact huNe this.symm
        have hp2Pos : 0 < rPair u0 (shift.1 + u.1, shift.2 + u.2) := by
          unfold rPair; rw [hDiff2]
          apply rEuclid_pos_of_ne_zero
          intro h0; have := mul_primVec_eq (-(w.1 - u.1), -(w.2 - u.2))
          rw [h0] at this; simp at this
          rcases this with ⟨ha, hb⟩
          apply hvNe; ext <;> linarith
        have hProdLe : rPair v0 (shift.1 + u.1, shift.2 + u.2) *
            rPair u0 (shift.1 + u.1, shift.2 + u.2) ≤
            2 * ((rInfVec (primVec u) : ℝ) * (rInfVec (primVec (w.1 - u.1, w.2 - u.2)) : ℝ)) := by
          calc rPair v0 (shift.1 + u.1, shift.2 + u.2) * rPair u0 (shift.1 + u.1, shift.2 + u.2)
              ≤ (Real.sqrt 2 * (rInfVec (primVec u) : ℝ)) *
                (Real.sqrt 2 * (rInfVec (primVec (w.1 - u.1, w.2 - u.2)) : ℝ)) :=
                  mul_le_mul hPair1 hPair2 hp2Pos.le (by positivity)
            _ = (Real.sqrt 2) ^ 2 * ((rInfVec (primVec u) : ℝ) *
                  (rInfVec (primVec (w.1 - u.1, w.2 - u.2)) : ℝ)) := by ring
            _ = 2 * ((rInfVec (primVec u) : ℝ) * (rInfVec (primVec (w.1 - u.1, w.2 - u.2)) : ℝ)) := by
                  rw [Real.sq_sqrt (by norm_num)]
        have hInv : (1 : ℝ) / ((rInfVec (primVec u) : ℝ) *
              (rInfVec (primVec (w.1 - u.1, w.2 - u.2)) : ℝ)) ≤
            2 * ((1 : ℝ) / (rPair v0 (shift.1 + u.1, shift.2 + u.2) *
              rPair u0 (shift.1 + u.1, shift.2 + u.2))) := by
          rw [div_le_iff₀ (mul_pos hr1Pos hr2Pos)]
          have hMulPos : 0 < rPair v0 (shift.1 + u.1, shift.2 + u.2) *
              rPair u0 (shift.1 + u.1, shift.2 + u.2) := mul_pos hp1Pos hp2Pos
          calc (1 : ℝ) ≤ 2 * ((rInfVec (primVec u) : ℝ) *
                  (rInfVec (primVec (w.1 - u.1, w.2 - u.2)) : ℝ)) /
                (rPair v0 (shift.1 + u.1, shift.2 + u.2) *
                  rPair u0 (shift.1 + u.1, shift.2 + u.2)) := by
                rw [le_div_iff₀ hMulPos]; linarith
            _ = 2 * (1 / (rPair v0 (shift.1 + u.1, shift.2 + u.2) *
                  rPair u0 (shift.1 + u.1, shift.2 + u.2))) *
                ((rInfVec (primVec u) : ℝ) * (rInfVec (primVec (w.1 - u.1, w.2 - u.2)) : ℝ)) := by
                ring
        calc (n : ℝ) / (rInfVec (primVec u) : ℝ) *
              ((n : ℝ) / (rInfVec (primVec (w.1 - u.1, w.2 - u.2)) : ℝ))
            = (n : ℝ) ^ 2 * ((1 : ℝ) / ((rInfVec (primVec u) : ℝ) *
                (rInfVec (primVec (w.1 - u.1, w.2 - u.2)) : ℝ))) := by ring
          _ ≤ (n : ℝ) ^ 2 * (2 * ((1 : ℝ) / (rPair v0 (shift.1 + u.1, shift.2 + u.2) *
                rPair u0 (shift.1 + u.1, shift.2 + u.2)))) :=
                mul_le_mul_of_nonneg_left hInv (by positivity)
          _ = 2 * (n : ℝ) ^ 2 * ((1 : ℝ) / (rPair v0 (shift.1 + u.1, shift.2 + u.2) *
                rPair u0 (shift.1 + u.1, shift.2 + u.2))) := by ring
  let img := S.image (fun u : ℤ × ℤ => (shift.1 + u.1, shift.2 + u.2))
  have hImgSub : img ⊆ (gridBox (4 * n)).filter (fun z => ¬ Collinear v0 u0 z) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
    have huF := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · simp only [shift, gridBox, Finset.mem_product, Finset.mem_Ico]; omega
    · intro hCol
      apply huF.2.1
      unfold Collinear at hCol
      unfold det2
      dsimp only [v0, u0] at hCol
      linarith
  have h4c := lem_four_cycle (4 * n) K (by omega) hK v0 u0 hv0 hu0
  calc ∑ u ∈ S, K0 n E_lo u * K0 n E_lo (w.1 - u.1, w.2 - u.2)
      ≤ ∑ u ∈ S, 2 * (n : ℝ) ^ 2 * ((1 : ℝ) / (rPair v0 (shift.1 + u.1, shift.2 + u.2) *
            rPair u0 (shift.1 + u.1, shift.2 + u.2))) := Finset.sum_le_sum hTermLe
    _ = 2 * (n : ℝ) ^ 2 * ∑ u ∈ S, (1 : ℝ) / (rPair v0 (shift.1 + u.1, shift.2 + u.2) *
            rPair u0 (shift.1 + u.1, shift.2 + u.2)) := (Finset.mul_sum _ _ _).symm
    _ = 2 * (n : ℝ) ^ 2 * ∑ z ∈ img, (1 : ℝ) / (rPair v0 z * rPair u0 z) := by
        congr 1
        rw [Finset.sum_image (by
          intro a _ b _ hEq
          have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
          exact Prod.ext (by linarith) (by linarith))]
    _ ≤ 2 * (n : ℝ) ^ 2 * ∑ z ∈ (gridBox (4 * n)).filter (fun z => ¬ Collinear v0 u0 z),
          (1 : ℝ) / (rPair v0 z * rPair u0 z) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg hImgSub fun z _ _ =>
          div_nonneg zero_le_one (mul_nonneg (rPair_nonneg _ _) (rPair_nonneg _ _))
    _ ≤ 2 * (n : ℝ) ^ 2 * (125 * (K : ℝ) ^ 2 * (tauMax (4 * (4 * n) ^ 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left h4c (by positivity)
    _ = 250 * (n : ℝ) ^ 2 * (K : ℝ) ^ 2 * (tauMax (4 * (4 * n) ^ 2) : ℝ) := by ring

/-- **Estimate (b1) Part 3 (Exact Non-Collinear `L²` Parseval Bound — Fixes Round-2 Bug #2!)**:
    For every `N ≥ 4n`, the `L²` Parseval average of `K̂_≤^{(2)}` on `𝕋_N²` satisfies
    ```
      (1 / N²) ∑_ξ ‖K̂_≤^{(2)}(ξ)‖² ≤ (4 n)² * (250 * n² * K² * tauMax (4 * (4 n)²))²
                                   = O(n^{6 + o(1)})
    ```
    with ZERO `n^{7 - 7 η₁}` collinear blow-up! -/
theorem L2_K2_le_noncol_parseval {N n K : ℕ} [NeZero N] (hn : 1 ≤ n)
    (hN : 4 * n ≤ N) (hK : 2 * (4 * n) ≤ 2 ^ K) (E_lo E_max : ℝ) :
    ((1 : ℝ) / ((N : ℝ) ^ 2)) *
      ∑ ξ : ZMod N × ZMod N,
        ‖dft2D N (embedTorus N n (convNoncolZ n (K_le n E_lo E_max) (K_le n E_lo E_max))) ξ‖ ^ 2 ≤
      (16 * (n : ℝ) ^ 2) * (250 * (n : ℝ) ^ 2 * (K : ℝ) ^ 2 * (tauMax (4 * (4 * n) ^ 2) : ℝ)) ^ 2 := by
  rw [parseval_2D, sum_normSq_embedTorus hN]
  set B : ℝ := 250 * (n : ℝ) ^ 2 * (K : ℝ) ^ 2 * (tauMax (4 * (4 * n) ^ 2) : ℝ)
  have hBnn : 0 ≤ B := by positivity
  have hPt : ∀ w ∈ openBox (2 * n),
      (convNoncolZ n (K_le n E_lo E_max) (K_le n E_lo E_max) w) ^ 2 ≤ B ^ 2 := by
    intro w hw
    have hNonneg : 0 ≤ convNoncolZ n (K_le n E_lo E_max) (K_le n E_lo E_max) w := by
      unfold convNoncolZ
      exact Finset.sum_nonneg fun u _ => by
        split_ifs; exact mul_nonneg (K_le_nonneg _ _ _ _) (K_le_nonneg _ _ _ _); exact le_rfl
    have hLe0 : convNoncolZ n (K_le n E_lo E_max) (K_le n E_lo E_max) w ≤
        convNoncolZ n (K0 n E_lo) (K0 n E_lo) w := by
      unfold convNoncolZ
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs
      · have h1 : K_le n E_lo E_max u ≤ K0 n E_lo u := by
          unfold K_le; split_ifs; exact le_rfl; exact K0_nonneg _ _ _
        have h2 : K_le n E_lo E_max (w.1 - u.1, w.2 - u.2) ≤ K0 n E_lo (w.1 - u.1, w.2 - u.2) := by
          unfold K_le; split_ifs; exact le_rfl; exact K0_nonneg _ _ _
        exact mul_le_mul h1 h2 (K_le_nonneg _ _ _ _) (K0_nonneg _ _ _)
      · exact le_rfl
    have hLeB : convNoncolZ n (K_le n E_lo E_max) (K_le n E_lo E_max) w ≤ B :=
      le_trans hLe0 (K2_noncol_le_four_cycle n K hn hK E_lo w hw)
    nlinarith
  have hCard : ((openBox (2 * n)).card : ℝ) ≤ 16 * (n : ℝ) ^ 2 := by
    have hSub : openBox (2 * n) ⊆
        Finset.Icc (-(2 * (n : ℤ)) + 1) (2 * (n : ℤ) - 1) ×ˢ
        Finset.Icc (-(2 * (n : ℤ)) + 1) (2 * (n : ℤ) - 1) := by
      intro w hw
      have hwB := mem_openBox_iff.mp hw
      simp only [Finset.mem_product, Finset.mem_Icc]; omega
    have hNat : (openBox (2 * n)).card ≤ (4 * n - 1) ^ 2 := by
      calc (openBox (2 * n)).card
          ≤ (Finset.Icc (-(2 * (n : ℤ)) + 1) (2 * (n : ℤ) - 1) ×ˢ
             Finset.Icc (-(2 * (n : ℤ)) + 1) (2 * (n : ℤ) - 1)).card := Finset.card_le_card hSub
        _ = ((2 * (n : ℤ) - 1 + 1 - (-(2 * (n : ℤ)) + 1)).toNat) ^ 2 := by
            simp only [Finset.card_product, Int.card_Icc]; ring
        _ = (4 * n - 1) ^ 2 := by congr 1; omega
    have hNat2 : (4 * n - 1) ^ 2 ≤ 16 * n ^ 2 := by
      have : 4 * n - 1 ≤ 4 * n := Nat.sub_le _ _
      calc (4 * n - 1) ^ 2 ≤ (4 * n) ^ 2 := Nat.pow_le_pow_left this 2
        _ = 16 * n ^ 2 := by ring
    exact_mod_cast le_trans hNat hNat2
  calc ∑ w ∈ openBox (2 * n), (convNoncolZ n (K_le n E_lo E_max) (K_le n E_lo E_max) w) ^ 2
      ≤ ∑ _w ∈ openBox (2 * n), B ^ 2 := Finset.sum_le_sum hPt
    _ = ((openBox (2 * n)).card : ℝ) * B ^ 2 := by simp
    _ ≤ (16 * (n : ℝ) ^ 2) * B ^ 2 := mul_le_mul_of_nonneg_right hCard (by positivity)

/-- Elementary inverse-cube tail bound: `∑_{r ∈ Icc R M} (1 / r³) ≤ 2 / R²` for `R ≥ 1`. -/
lemma sum_inv_cube_le (R M : ℕ) (hR : 1 ≤ R) :
    ∑ r ∈ Finset.Icc R M, (1 : ℝ) / ((r : ℝ) ^ 3) ≤ 2 / ((R : ℝ) ^ 2) := by
  by_cases hRM : R ≤ M
  · have hStep : ∀ r ∈ Finset.Icc (R + 1) M,
        (1 : ℝ) / ((r : ℝ) ^ 3) ≤
        (1 : ℝ) / ((r - 1 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / ((r : ℝ) ^ 2) := by
      intro r hr
      have hr2 : 2 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
      have hrPos : (0 : ℝ) < (r : ℝ) := by positivity
      have hr1Pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hCast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      rw [hCast]
      have hr1P : 0 < (r : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr2]
      rw [div_sub_div _ _ (pow_ne_zero 2 hr1P.ne') (pow_ne_zero 2 hrPos.ne'),
          div_le_div_iff₀ (pow_pos hrPos 3) (mul_pos (pow_pos hr1P 2) (pow_pos hrPos 2))]
      have hrGe2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      nlinarith [sq_nonneg ((r : ℝ) - 2)]
    have hSplit : Finset.Icc R M = insert R (Finset.Icc (R + 1) M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hSplit, Finset.sum_insert (by simp)]
    have hTele : ∀ k : ℕ, ∑ r ∈ Finset.Icc (R + 1) (R + k),
        ((1 : ℝ) / ((r - 1 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / ((r : ℝ) ^ 2)) =
        (1 : ℝ) / ((R : ℝ) ^ 2) - (1 : ℝ) / (((R + k : ℕ) : ℝ) ^ 2) := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        have hIns : Finset.Icc (R + 1) (R + (m + 1)) =
            insert (R + m + 1) (Finset.Icc (R + 1) (R + m)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIns, Finset.sum_insert (by simp), ih]
        have hSub : R + m + 1 - 1 = R + m := by omega
        have hEq : R + (m + 1) = R + m + 1 := by omega
        rw [hSub, hEq]; ring
    have hTail : ∑ r ∈ Finset.Icc (R + 1) M, (1 : ℝ) / ((r : ℝ) ^ 3) ≤ 1 / ((R : ℝ) ^ 2) := by
      calc ∑ r ∈ Finset.Icc (R + 1) M, (1 : ℝ) / ((r : ℝ) ^ 3)
          ≤ ∑ r ∈ Finset.Icc (R + 1) M,
              ((1 : ℝ) / ((r - 1 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / ((r : ℝ) ^ 2)) :=
            Finset.sum_le_sum hStep
        _ = (1 : ℝ) / ((R : ℝ) ^ 2) - (1 : ℝ) / ((M : ℝ) ^ 2) := by
            have hM : M = R + (M - R) := by omega
            conv_lhs => rw [hM]
            rw [hTele (M - R), ← hM]
        _ ≤ (1 : ℝ) / ((R : ℝ) ^ 2) := by
            have : 0 ≤ (1 : ℝ) / ((M : ℝ) ^ 2) := by positivity
            linarith
    have hFirst : (1 : ℝ) / ((R : ℝ) ^ 3) ≤ (1 : ℝ) / ((R : ℝ) ^ 2) := by
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
      exact one_div_le_one_div_of_le (pow_pos hRpos 2) (by nlinarith)
    linarith [show (1 : ℝ) / ((R : ℝ) ^ 2) + 1 / ((R : ℝ) ^ 2) = 2 / ((R : ℝ) ^ 2) by ring]
  · have hEmpty : Finset.Icc R M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hEmpty]; simp; positivity

/-- **Estimate (b2) Exact Collinear `L¹` / `L^∞` Bound (Including the `w = 0` Spike!)**:
    For any cutoff `E_cut ≥ 1`, the collinear convolution of `K₀(n, E_cut)` satisfies
    ```
      ∑_{w ∈ (-2n, 2n)²} (K₀ *_∥ K₀)(w) ≤ 48 * n⁴ / (⌈E_cut⌉)² ≤ 48 * n⁴ / E_cut²
    ```
    giving BOTH `‖K̂_{≤, ∥}^{(2)}‖_∞ ≤ 48 n^{4 - 2 η₁}` AND `‖K̂_{>, ∥}^{(2)}‖_∞ ≤ 48 n^{2 + 2 δ₀}`! -/
theorem L1_K2_col_bound (n : ℕ) (hn : 1 ≤ n) {E_cut : ℝ} (hE : 1 ≤ E_cut) :
    ∑ w ∈ openBox (2 * n), convColZ n (K0 n E_cut) (K0 n E_cut) w ≤
      48 * (n : ℝ) ^ 4 / E_cut ^ 2 := by
  -- First rewrite ∑_w ∑_u 1_{u ∥ (w-u)} K0(u) K0(w-u) = ∑_{u ∈ openBox n} ∑_{v ∈ openBox n, u ∥ v} K0(u) K0(v)
  have hDouble :
      ∑ w ∈ openBox (2 * n), convColZ n (K0 n E_cut) (K0 n E_cut) w =
      ∑ u ∈ openBox n, ∑ v ∈ openBox n,
        if det2 u v = 0 then K0 n E_cut u * K0 n E_cut v else 0 := by
    unfold convColZ
    have hPush : ∀ w ∈ openBox (2 * n),
        (∑ u ∈ intBox n, if det2 u (w.1 - u.1, w.2 - u.2) = 0 then
          K0 n E_cut u * K0 n E_cut (w.1 - u.1, w.2 - u.2) else 0) =
        ∑ u ∈ openBox n, if det2 u (w.1 - u.1, w.2 - u.2) = 0 then
          K0 n E_cut u * K0 n E_cut (w.1 - u.1, w.2 - u.2) else 0 := by
      intro w _
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro u _ huNot
      split_ifs
      · rw [K0_eq_zero_of_not_box (fun h => huNot (mem_openBox_iff.mpr h)), zero_mul]
      · rfl
    rw [Finset.sum_congr rfl hPush, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huB := mem_openBox_iff.mp hu
    let img := (openBox n).image (fun v : ℤ × ℤ => (u.1 + v.1, u.2 + v.2))
    have hImgSub : img ⊆ openBox (2 * n) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      have hvB := mem_openBox_iff.mp hv
      rw [mem_openBox_iff]
      have h1 := Int.natAbs_add_le u.1 v.1; have h2 := Int.natAbs_add_le u.2 v.2
      omega
    have hRes :
        ∑ w ∈ openBox (2 * n), (if det2 u (w.1 - u.1, w.2 - u.2) = 0 then
          K0 n E_cut u * K0 n E_cut (w.1 - u.1, w.2 - u.2) else 0) =
        ∑ w ∈ img, (if det2 u (w.1 - u.1, w.2 - u.2) = 0 then
          K0 n E_cut u * K0 n E_cut (w.1 - u.1, w.2 - u.2) else 0) := by
      symm
      refine Finset.sum_subset hImgSub ?_
      intro w _ hwNot
      split_ifs
      · have h0 : K0 n E_cut (w.1 - u.1, w.2 - u.2) = 0 := by
          apply K0_eq_zero_of_not_box
          intro hMem; apply hwNot
          exact Finset.mem_image.mpr ⟨(w.1 - u.1, w.2 - u.2), mem_openBox_iff.mpr hMem, by ext <;> ring⟩
        rw [h0, mul_zero]
      · rfl
    rw [hRes, Finset.sum_image (by
      intro a _ b _ hEq
      have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
      exact Prod.ext (by linarith) (by linarith))]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hSub : ((u.1 + v.1) - u.1, (u.2 + v.2) - u.2) = v := by ext <;> ring
    rw [hSub]
  rw [hDouble]
  set R_lo : ℕ := Nat.ceil E_cut
  have hRlo1 : 1 ≤ R_lo := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  -- For each `u ∈ openBox n` with `K0(u) > 0`, `primVec u = e` with `r = rInfVec e ∈ [R_lo, n]`.
  -- Any `v ∈ openBox n` with `det2 u v = 0` and `K0(v) > 0` has `primVec v ∈ {e, -e}`!
  have hInner : ∀ u ∈ openBox n,
      (∑ v ∈ openBox n, if det2 u v = 0 then K0 n E_cut u * K0 n E_cut v else 0) ≤
      if R_lo ≤ rInfVec (primVec u) ∧ rInfVec (primVec u) ≤ n ∧ u ≠ (0, 0) then
        2 * (n : ℝ) ^ 3 / ((rInfVec (primVec u) : ℝ) ^ 3)
      else 0 := by
    intro u hu
    by_cases hu0 : K0 n E_cut u = 0
    · simp only [hu0, zero_mul, ite_self, Finset.sum_const_zero]
      split_ifs <;> positivity
    · have huCond : E_cut < (rInfVec (primVec u) : ℝ) ∧ u ≠ (0, 0) ∧
          u.1.natAbs < n ∧ u.2.natAbs < n := by
        unfold K0 at hu0; split_ifs at hu0 with h; exact h; exact absurd rfl hu0
      set e := primVec u
      set r := rInfVec e
      have hrGe : R_lo ≤ r := Nat.ceil_le.mpr huCond.1.le
      have hrLe : r ≤ n := by
        have hEq := mul_primVec_eq u
        have hg : 1 ≤ gcdVec u := gcdVec_pos_of_ne_zero huCond.2.1
        have h1 : u.1.natAbs = gcdVec u * e.1.natAbs := by
          have := congrArg (fun p : ℤ × ℤ => p.1.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
        have h2 : u.2.natAbs = gcdVec u * e.2.natAbs := by
          have := congrArg (fun p : ℤ × ℤ => p.2.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
        have : gcdVec u * r = rInfVec u := by
          dsimp only [r]; unfold rInfVec; rw [h1, h2, Nat.mul_max_mul_left]
        have hInfLt : rInfVec u < n := by unfold rInfVec; omega
        have : r ≤ gcdVec u * r := Nat.le_mul_of_pos_left r hg
        omega
      have hr1 : 1 ≤ r := le_trans hRlo1 hrGe
      have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hCondIf : R_lo ≤ rInfVec (primVec u) ∧ rInfVec (primVec u) ≤ n ∧ u ≠ (0, 0) :=
        ⟨hrGe, hrLe, huCond.2.1⟩
      have hIfEq : (if R_lo ≤ rInfVec (primVec u) ∧ rInfVec (primVec u) ≤ n ∧ u ≠ (0, 0) then
          2 * (n : ℝ) ^ 3 / ((rInfVec (primVec u) : ℝ) ^ 3) else 0) =
          2 * (n : ℝ) ^ 3 / ((r : ℝ) ^ 3) := by
        split_ifs
        rfl
      rw [hIfEq]
      have hKu : K0 n E_cut u = (n : ℝ) / (r : ℝ) := by
        unfold K0
        split_ifs with h
        · rfl
        · exact absurd huCond h
      set nege : ℤ × ℤ := (-e.1, -e.2)
      set Sv := (openBox n).filter (fun v => v ≠ (0, 0) ∧ (primVec v = e ∨ primVec v = nege))
      have hSubV : ∑ v ∈ openBox n, (if det2 u v = 0 then K0 n E_cut u * K0 n E_cut v else 0) ≤
          ∑ v ∈ Sv, ((n : ℝ) / (r : ℝ)) * ((n : ℝ) / (r : ℝ)) := by
        have hEqS : ∑ v ∈ openBox n, (if det2 u v = 0 then K0 n E_cut u * K0 n E_cut v else 0) =
            ∑ v ∈ Sv, (if det2 u v = 0 then K0 n E_cut u * K0 n E_cut v else 0) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro v hv hvNot
          split_ifs with hPar
          · by_cases hv0 : K0 n E_cut v = 0
            · rw [hv0, mul_zero]
            · exfalso
              have hvNe : v ≠ (0, 0) := by
                unfold K0 at hv0; split_ifs at hv0 with h; exact h.2.1; exact absurd rfl hv0
              -- Since `det2 u v = 0`, `primVec v = e` or `primVec v = nege`
              have hPrimEq : primVec v = e ∨ primVec v = nege := by
                set ev := primVec v
                have hDetP : det2 e ev = 0 := by
                  have hEqU := mul_primVec_eq u; have hEqV := mul_primVec_eq v
                  have hu1 : u.1 = (gcdVec u : ℤ) * e.1 := (congrArg Prod.fst hEqU).symm
                  have hu2 : u.2 = (gcdVec u : ℤ) * e.2 := (congrArg Prod.snd hEqU).symm
                  have hv1 : v.1 = (gcdVec v : ℤ) * ev.1 := (congrArg Prod.fst hEqV).symm
                  have hv2 : v.2 = (gcdVec v : ℤ) * ev.2 := (congrArg Prod.snd hEqV).symm
                  have hMul : ((gcdVec u : ℤ) * (gcdVec v : ℤ)) * det2 e ev = 0 := by
                    have : ((gcdVec u : ℤ) * (gcdVec v : ℤ)) * det2 e ev = det2 u v := by
                      unfold det2; rw [hu1, hu2, hv1, hv2]; ring
                    rw [this, hPar]
                  exact (mul_eq_zero.mp hMul).resolve_left
                    (mul_ne_zero (Int.natCast_ne_zero.mpr (gcdVec_pos_of_ne_zero huCond.2.1).ne')
                                 (Int.natCast_ne_zero.mpr (gcdVec_pos_of_ne_zero hvNe).ne'))
                have hCross : e.1.natAbs * ev.2.natAbs = e.2.natAbs * ev.1.natAbs := by
                  have := congrArg Int.natAbs (sub_eq_zero.mp hDetP)
                  simpa [Int.natAbs_mul] using this
                have hCopU : Nat.Coprime e.1.natAbs e.2.natAbs := isPrimitiveVec_primVec huCond.2.1
                have hCopV : Nat.Coprime ev.1.natAbs ev.2.natAbs := isPrimitiveVec_primVec hvNe
                have h1 : ev.1.natAbs = e.1.natAbs := Nat.dvd_antisymm
                  (hCopV.dvd_of_dvd_mul_left (by rw [mul_comm, hCross]; exact dvd_mul_left _ _))
                  (hCopU.dvd_of_dvd_mul_left (by rw [← hCross]; exact dvd_mul_right _ _))
                have h2 : ev.2.natAbs = e.2.natAbs := Nat.dvd_antisymm
                  (hCopV.symm.dvd_of_dvd_mul_left (by rw [mul_comm, ← hCross]; exact dvd_mul_left _ _))
                  (hCopU.symm.dvd_of_dvd_mul_left (by rw [hCross]; exact dvd_mul_right _ _))
                have hs1 : ev.1 = e.1 ∨ ev.1 = -e.1 := Int.natAbs_eq_natAbs_iff.mp h1
                have hs2 : ev.2 = e.2 ∨ ev.2 = -e.2 := Int.natAbs_eq_natAbs_iff.mp h2
                have hEqDet : e.1 * ev.2 = e.2 * ev.1 := sub_eq_zero.mp hDetP
                rcases hs1 with h1p | h1n <;> rcases hs2 with h2p | h2n
                · exact Or.inl (Prod.ext h1p h2p)
                · by_cases he1 : e.1 = 0
                  · right; exact Prod.ext (by dsimp only [nege]; rw [h1p, he1]; simp) h2n
                  · by_cases he2 : e.2 = 0
                    · left; exact Prod.ext h1p (by rw [h2n, he2]; simp)
                    · exfalso; rw [h1p, h2n] at hEqDet
                      have : 2 * (e.1 * e.2) = 0 := by linarith
                      have : e.1 * e.2 = 0 := by linarith
                      rcases mul_eq_zero.mp this with h | h
                      · exact he1 h
                      · exact he2 h
                · by_cases he1 : e.1 = 0
                  · left; exact Prod.ext (by rw [h1n, he1]; simp) h2p
                  · by_cases he2 : e.2 = 0
                    · right; exact Prod.ext h1n (by dsimp only [nege]; rw [h2p, he2]; simp)
                    · exfalso; rw [h1n, h2p] at hEqDet
                      have : 2 * (e.1 * e.2) = 0 := by linarith
                      have : e.1 * e.2 = 0 := by linarith
                      rcases mul_eq_zero.mp this with h | h
                      · exact he1 h
                      · exact he2 h
                · exact Or.inr (Prod.ext h1n h2n)
              exact hvNot (Finset.mem_filter.mpr ⟨hv, hvNe, hPrimEq⟩)
          · rfl
        rw [hEqS]
        refine Finset.sum_le_sum fun v hv => ?_
        split_ifs with hPar
        · rw [hKu]
          have hKv : K0 n E_cut v ≤ (n : ℝ) / (r : ℝ) := by
            have hSame : rInfVec (primVec v) = r := by
              rcases (Finset.mem_filter.mp hv).2.2 with hEq | hEq
              · rw [hEq]
              · rw [hEq]; dsimp only [nege, r]; unfold rInfVec; simp
            unfold K0; split_ifs; rw [hSame]; positivity
          exact mul_le_mul_of_nonneg_left hKv (by positivity)
        · positivity
      have hCardSv : (Sv.card : ℝ) ≤ 2 * ((n : ℝ) / (r : ℝ)) := by
        have hSubU : Sv ⊆
            (openBox n).filter (fun v => v ≠ (0, 0) ∧ primVec v = e) ∪
            (openBox n).filter (fun v => v ≠ (0, 0) ∧ primVec v = nege) := by
          intro v hv
          have hvF := Finset.mem_filter.mp hv
          rcases hvF.2.2 with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvF.1, hvF.2.1, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvF.1, hvF.2.1, h⟩)
        have hNat : Sv.card ≤
            ((openBox n).filter (fun v => v ≠ (0, 0) ∧ primVec v = e)).card +
            ((openBox n).filter (fun v => v ≠ (0, 0) ∧ primVec v = nege)).card :=
          le_trans (Finset.card_le_card hSubU) (Finset.card_union_le _ _)
        have hCast : (Sv.card : ℝ) ≤
            (((openBox n).filter (fun v => v ≠ (0, 0) ∧ primVec v = e)).card : ℝ) +
            (((openBox n).filter (fun v => v ≠ (0, 0) ∧ primVec v = nege)).card : ℝ) := by
          exact_mod_cast hNat
        have hB1 := card_primVec_eq_openBox_le n r hr1 e rfl
        have hB2 := card_primVec_eq_openBox_le n r hr1 nege (by dsimp only [nege, r]; unfold rInfVec; simp)
        linarith
      calc ∑ v ∈ openBox n, (if det2 u v = 0 then K0 n E_cut u * K0 n E_cut v else 0)
          ≤ ∑ _v ∈ Sv, ((n : ℝ) / (r : ℝ)) * ((n : ℝ) / (r : ℝ)) := hSubV
        _ = (Sv.card : ℝ) * (((n : ℝ) / (r : ℝ)) * ((n : ℝ) / (r : ℝ))) := by simp
        _ ≤ (2 * ((n : ℝ) / (r : ℝ))) * (((n : ℝ) / (r : ℝ)) * ((n : ℝ) / (r : ℝ))) :=
            mul_le_mul_of_nonneg_right hCardSv (by positivity)
        _ = 2 * (n : ℝ) ^ 3 / ((r : ℝ) ^ 3) := by ring
  -- Now sum over `u ∈ openBox n` stratified by `r = rInfVec (primVec u) ∈ [R_lo, n]`
  set U := (openBox n).filter (fun u => R_lo ≤ rInfVec (primVec u) ∧ rInfVec (primVec u) ≤ n ∧ u ≠ (0, 0))
  have hOuter :
      ∑ u ∈ openBox n,
        (if R_lo ≤ rInfVec (primVec u) ∧ rInfVec (primVec u) ≤ n ∧ u ≠ (0, 0) then
          2 * (n : ℝ) ^ 3 / ((rInfVec (primVec u) : ℝ) ^ 3) else 0) =
      ∑ u ∈ U, 2 * (n : ℝ) ^ 3 / ((rInfVec (primVec u) : ℝ) ^ 3) := by
    rw [Finset.sum_filter]
  have hPartU : U = (Finset.Icc R_lo n).biUnion (fun r => U.filter (fun u => rInfVec (primVec u) = r)) := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · intro hu; exact ⟨rInfVec (primVec u), ⟨(Finset.mem_filter.mp hu).2.1, (Finset.mem_filter.mp hu).2.2.1⟩, hu, rfl⟩
    · rintro ⟨_, _, hu, _⟩; exact hu
  have hDisjU : (Finset.Icc R_lo n : Set ℕ).PairwiseDisjoint
      (fun r => U.filter (fun u => rInfVec (primVec u) = r)) := by
    intro r₁ _ r₂ _ hne; show Disjoint _ _; rw [Finset.disjoint_left]
    intro u h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  calc ∑ u ∈ openBox n, ∑ v ∈ openBox n, (if det2 u v = 0 then K0 n E_cut u * K0 n E_cut v else 0)
      ≤ ∑ u ∈ U, 2 * (n : ℝ) ^ 3 / ((rInfVec (primVec u) : ℝ) ^ 3) := by
        rw [← hOuter]; exact Finset.sum_le_sum hInner
    _ = ∑ r ∈ Finset.Icc R_lo n,
          ∑ u ∈ U.filter (fun u => rInfVec (primVec u) = r),
            2 * (n : ℝ) ^ 3 / ((rInfVec (primVec u) : ℝ) ^ 3) := by
        conv_lhs => rw [hPartU]; exact Finset.sum_biUnion hDisjU
    _ ≤ ∑ r ∈ Finset.Icc R_lo n, (24 * (n : ℝ) ^ 4) * ((1 : ℝ) / ((r : ℝ) ^ 3)) := by
        apply Finset.sum_le_sum
        intro r hr
        have hr1 : 1 ≤ r := le_trans hRlo1 (Finset.mem_Icc.mp hr).1
        have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
        set Ur := U.filter (fun u => rInfVec (primVec u) = r)
        set Er := (intBox r).filter (fun e => rInfVec e = r)
        have hUrSub : Ur ⊆ Er.biUnion (fun e => (openBox n).filter (fun u => u ≠ (0, 0) ∧ primVec u = e)) := by
          intro u hu
          have huF := Finset.mem_filter.mp hu
          have huU := Finset.mem_filter.mp huF.1
          have hre : rInfVec (primVec u) = r := huF.2
          refine Finset.mem_biUnion.mpr ⟨primVec u, Finset.mem_filter.mpr ⟨?_, hre⟩,
            Finset.mem_filter.mpr ⟨huU.1, huU.2.2.2, rfl⟩⟩
          simp only [intBox, Finset.mem_product, Finset.mem_Icc]
          unfold rInfVec at hre
          have h1 : (primVec u).1.natAbs ≤ r := by omega
          have h2 : (primVec u).2.natAbs ≤ r := by omega
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        have hCardUr : (Ur.card : ℝ) ≤ 12 * (n : ℝ) := by
          have hNat : Ur.card ≤ ∑ e ∈ Er, ((openBox n).filter (fun u => u ≠ (0, 0) ∧ primVec u = e)).card :=
            le_trans (Finset.card_le_card hUrSub) Finset.card_biUnion_le
          have hCast : (Ur.card : ℝ) ≤
              ∑ e ∈ Er, (((openBox n).filter (fun u => u ≠ (0, 0) ∧ primVec u = e)).card : ℝ) := by
            exact_mod_cast hNat
          calc (Ur.card : ℝ)
              ≤ ∑ _e ∈ Er, (n : ℝ) / (r : ℝ) := le_trans hCast (Finset.sum_le_sum fun e he =>
                  card_primVec_eq_openBox_le n r hr1 e (Finset.mem_filter.mp he).2)
            _ = (Er.card : ℝ) * ((n : ℝ) / (r : ℝ)) := by simp
            _ ≤ (12 * (r : ℝ)) * ((n : ℝ) / (r : ℝ)) := by
                have hEr : (Er.card : ℝ) ≤ 12 * (r : ℝ) := by exact_mod_cast card_rInfVec_eq_le r hr1
                exact mul_le_mul_of_nonneg_right hEr (by positivity)
            _ = 12 * (n : ℝ) := by field_simp [hrPos.ne']
        calc ∑ u ∈ Ur, 2 * (n : ℝ) ^ 3 / ((rInfVec (primVec u) : ℝ) ^ 3)
            = ∑ _u ∈ Ur, 2 * (n : ℝ) ^ 3 / ((r : ℝ) ^ 3) :=
                Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
          _ = (Ur.card : ℝ) * (2 * (n : ℝ) ^ 3 / ((r : ℝ) ^ 3)) := by simp
          _ ≤ (12 * (n : ℝ)) * (2 * (n : ℝ) ^ 3 / ((r : ℝ) ^ 3)) :=
                mul_le_mul_of_nonneg_right hCardUr (by positivity)
          _ = (24 * (n : ℝ) ^ 4) * ((1 : ℝ) / ((r : ℝ) ^ 3)) := by ring
    _ = (24 * (n : ℝ) ^ 4) * ∑ r ∈ Finset.Icc R_lo n, (1 : ℝ) / ((r : ℝ) ^ 3) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (24 * (n : ℝ) ^ 4) * (2 / ((R_lo : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_inv_cube_le R_lo n hRlo1) (by positivity)
    _ ≤ (24 * (n : ℝ) ^ 4) * (2 / E_cut ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hER : E_cut ≤ (R_lo : ℝ) := Nat.le_ceil E_cut
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    _ = 48 * (n : ℝ) ^ 4 / E_cut ^ 2 := by ring

/-! ### 5. Elementary `L³ ≤ L⁴` Hölder, 1D Dirichlet Approximation, and All-Case Monomial Closure -/

/-- Elementary Cauchy–Schwarz inequality on any `Finset` (self-contained, zero boilerplate). -/
lemma finset_cauchy_schwarz {α : Type*} (s : Finset α) (f g : α → ℝ) :
    (∑ x ∈ s, f x * g x) ^ 2 ≤ (∑ x ∈ s, f x ^ 2) * (∑ x ∈ s, g x ^ 2) := by
  have hNonneg : ∀ t : ℝ, 0 ≤ ∑ x ∈ s, (t * f x + g x) ^ 2 :=
    fun t => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hQuad : ∀ t : ℝ,
      0 ≤ (∑ x ∈ s, f x ^ 2) * t ^ 2 + 2 * (∑ x ∈ s, f x * g x) * t + (∑ x ∈ s, g x ^ 2) := by
    intro t
    have hEq : ∑ x ∈ s, (t * f x + g x) ^ 2 =
        (∑ x ∈ s, f x ^ 2) * t ^ 2 + 2 * (∑ x ∈ s, f x * g x) * t + (∑ x ∈ s, g x ^ 2) := by
      have : ∀ x, (t * f x + g x) ^ 2 = t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 := by
        intro x; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    linarith [hNonneg t]
  by_cases hA : ∑ x ∈ s, f x ^ 2 = 0
  · have hAll : ∀ x ∈ s, f x = 0 := by
      intro x hx
      have hSq : f x ^ 2 = 0 := by
        have hLe : f x ^ 2 ≤ ∑ y ∈ s, f y ^ 2 :=
          Finset.single_le_sum (f := fun y => f y ^ 2) (fun y _ => sq_nonneg _) hx
        nlinarith [sq_nonneg (f x)]
      exact sq_eq_zero_iff.mp hSq
    have hProd : ∑ x ∈ s, f x * g x = 0 := Finset.sum_eq_zero fun x hx => by rw [hAll x hx, zero_mul]
    rw [hProd, hA]; simp
  · have hApos : 0 < ∑ x ∈ s, f x ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun x _ => sq_nonneg _) (Ne.symm hA)
    have hSpec := hQuad (-(∑ x ∈ s, f x * g x) / (∑ x ∈ s, f x ^ 2))
    have hMul : 0 ≤ (∑ x ∈ s, f x ^ 2) *
        ((∑ x ∈ s, f x ^ 2) * (-(∑ x ∈ s, f x * g x) / (∑ x ∈ s, f x ^ 2)) ^ 2 +
         2 * (∑ x ∈ s, f x * g x) * (-(∑ x ∈ s, f x * g x) / (∑ x ∈ s, f x ^ 2)) +
         (∑ x ∈ s, g x ^ 2)) := mul_nonneg hApos.le hSpec
    have hSimp : (∑ x ∈ s, f x ^ 2) *
        ((∑ x ∈ s, f x ^ 2) * (-(∑ x ∈ s, f x * g x) / (∑ x ∈ s, f x ^ 2)) ^ 2 +
         2 * (∑ x ∈ s, f x * g x) * (-(∑ x ∈ s, f x * g x) / (∑ x ∈ s, f x ^ 2)) +
         (∑ x ∈ s, g x ^ 2)) =
        (∑ x ∈ s, f x ^ 2) * (∑ x ∈ s, g x ^ 2) - (∑ x ∈ s, f x * g x) ^ 2 := by
      field_simp [hApos.ne']; ring
    linarith

/-- **Elementary `L³ ≤ L⁴` Hölder Inequality** (needed for the `(a,b,c,d) = (0,3,0,1)` case!):
    For any `f ≥ 0` on a nonempty finite set `s`,
    `(s.card⁻¹ * ∑ x ∈ s, f x ^ 3) ^ 4 ≤ (s.card⁻¹ * ∑ x ∈ s, f x ^ 4) ^ 3`,
    and hence `s.card⁻¹ * ∑ x ∈ s, f x ^ 3 ≤ (s.card⁻¹ * ∑ x ∈ s, f x ^ 4) ^ (3/4 : ℝ)`! -/
theorem avg_cube_pow_four_le_avg_fourth_pow_three {α : Type*} (s : Finset α)
    (hs : s.Nonempty) (f : α → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    (((1 : ℝ) / (s.card : ℝ)) * ∑ x ∈ s, f x ^ 3) ^ 4 ≤
      (((1 : ℝ) / (s.card : ℝ)) * ∑ x ∈ s, f x ^ 4) ^ 3 := by
  have hCardPos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hCS1 : (∑ x ∈ s, f x ^ 3) ^ 2 ≤ (∑ x ∈ s, f x ^ 2) * (∑ x ∈ s, f x ^ 4) := by
    have h := finset_cauchy_schwarz s (fun x => f x) (fun x => f x ^ 2)
    have hL : ∑ x ∈ s, f x * f x ^ 2 = ∑ x ∈ s, f x ^ 3 := Finset.sum_congr rfl fun x _ => by ring
    have hR : ∑ x ∈ s, (f x ^ 2) ^ 2 = ∑ x ∈ s, f x ^ 4 := Finset.sum_congr rfl fun x _ => by ring
    rw [hL, hR] at h; exact h
  have hCS2 : (∑ x ∈ s, f x ^ 2) ^ 2 ≤ (s.card : ℝ) * (∑ x ∈ s, f x ^ 4) := by
    have h := finset_cauchy_schwarz s (fun _ => (1 : ℝ)) (fun x => f x ^ 2)
    have hL : ∑ x ∈ s, (1 : ℝ) * f x ^ 2 = ∑ x ∈ s, f x ^ 2 := Finset.sum_congr rfl fun x _ => one_mul _
    have h1 : ∑ _x ∈ s, (1 : ℝ) ^ 2 = (s.card : ℝ) := by simp
    have hR : ∑ x ∈ s, (f x ^ 2) ^ 2 = ∑ x ∈ s, f x ^ 4 := Finset.sum_congr rfl fun x _ => by ring
    rw [hL, h1, hR] at h; exact h
  have hS3nn : 0 ≤ ∑ x ∈ s, f x ^ 3 := Finset.sum_nonneg fun x hx => pow_nonneg (hf x hx) 3
  have hS4nn : 0 ≤ ∑ x ∈ s, f x ^ 4 := Finset.sum_nonneg fun x _ => by positivity
  have hS2nn : 0 ≤ ∑ x ∈ s, f x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hPow4 : (∑ x ∈ s, f x ^ 3) ^ 4 ≤ (s.card : ℝ) * (∑ x ∈ s, f x ^ 4) ^ 3 := by
    calc (∑ x ∈ s, f x ^ 3) ^ 4
        = ((∑ x ∈ s, f x ^ 3) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ x ∈ s, f x ^ 2) * (∑ x ∈ s, f x ^ 4)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hCS1 2
      _ = (∑ x ∈ s, f x ^ 2) ^ 2 * (∑ x ∈ s, f x ^ 4) ^ 2 := by ring
      _ ≤ ((s.card : ℝ) * (∑ x ∈ s, f x ^ 4)) * (∑ x ∈ s, f x ^ 4) ^ 2 :=
          mul_le_mul_of_nonneg_right hCS2 (sq_nonneg _)
      _ = (s.card : ℝ) * (∑ x ∈ s, f x ^ 4) ^ 3 := by ring
  have hDiv : (∑ x ∈ s, f x ^ 3) ^ 4 / (s.card : ℝ) ^ 4 ≤
      (∑ x ∈ s, f x ^ 4) ^ 3 / (s.card : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ (pow_pos hCardPos 4) (pow_pos hCardPos 3)]
    have hEq1 : (s.card : ℝ) * (∑ x ∈ s, f x ^ 4) ^ 3 * (s.card : ℝ) ^ 3 =
        (∑ x ∈ s, f x ^ 4) ^ 3 * (s.card : ℝ) ^ 4 := by ring
    nlinarith [pow_pos hCardPos 3]
  have hL : (((1 : ℝ) / (s.card : ℝ)) * ∑ x ∈ s, f x ^ 3) ^ 4 =
      (∑ x ∈ s, f x ^ 3) ^ 4 / (s.card : ℝ) ^ 4 := by ring
  have hR : (((1 : ℝ) / (s.card : ℝ)) * ∑ x ∈ s, f x ^ 4) ^ 3 =
      (∑ x ∈ s, f x ^ 4) ^ 3 / (s.card : ℝ) ^ 3 := by ring
  rw [hL, hR]; exact hDiv

theorem avg_cube_le_avg_fourth_rpow {α : Type*} (s : Finset α)
    (hs : s.Nonempty) (f : α → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    ((1 : ℝ) / (s.card : ℝ)) * ∑ x ∈ s, f x ^ 3 ≤
      (((1 : ℝ) / (s.card : ℝ)) * ∑ x ∈ s, f x ^ 4) ^ ((3 : ℝ) / 4) := by
  set A := ((1 : ℝ) / (s.card : ℝ)) * ∑ x ∈ s, f x ^ 3
  set B := ((1 : ℝ) / (s.card : ℝ)) * ∑ x ∈ s, f x ^ 4
  have hAnn : 0 ≤ A := mul_nonneg (by positivity) (Finset.sum_nonneg fun x hx => pow_nonneg (hf x hx) 3)
  have hBnn : 0 ≤ B := mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => by positivity)
  have h4 : A ^ 4 ≤ B ^ 3 := avg_cube_pow_four_le_avg_fourth_pow_three s hs f hf
  have hPow : (A ^ 4) ^ ((1 : ℝ) / 4) ≤ (B ^ 3) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (pow_nonneg hAnn 4) h4 (by norm_num)
  have hL : (A ^ 4) ^ ((1 : ℝ) / 4) = A := by
    rw [← Real.rpow_natCast A 4, ← Real.rpow_mul hAnn]; norm_num
  have hR : (B ^ 3) ^ ((1 : ℝ) / 4) = B ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast B 3, ← Real.rpow_mul hBnn]; norm_num
  rw [hL, hR] at hPow
  exact hPow

/-- **Exact 1D Dirichlet Approximation Theorem** (used in Estimate (e) Vaughan minor-arc bound):
    For every `α : ℝ` and every integer `L ≥ 1`, there exist `a : ℤ` and `q : ℕ` with
    `1 ≤ q ≤ L`, `Nat.Coprime a.natAbs q`, and `|α - a / q| ≤ 1 / (q * L)`. -/
theorem dirichlet_approx_1d (α : ℝ) (L : ℕ) (hL : 1 ≤ L) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ L ∧ Nat.Coprime a.natAbs q ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (L : ℝ)) := by
  -- Pigeonhole on `{0, 1, ..., L}` (`L + 1` points) into `L` bins `[j / L, (j + 1) / L)`
  let bin : Fin (L + 1) → Fin L := fun k =>
    let x := Int.fract ((k.1 : ℝ) * α)
    have hx0 : 0 ≤ x := Int.fract_nonneg _
    have hx1 : x < 1 := Int.fract_lt_one _
    have hLt : Nat.floor ((L : ℝ) * x) < L := by
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      exact (Nat.floor_lt (by positivity)).mpr (by nlinarith)
    ⟨Nat.floor ((L : ℝ) * x), hLt⟩
  have hNotInj : ¬ Function.Injective bin := by
    intro hInj
    have hCard := Fintype.card_le_of_injective bin hInj
    simp only [Fintype.card_fin] at hCard; omega
  unfold Function.Injective at hNotInj
  push Not at hNotInj
  rcases hNotInj with ⟨k₁, k₂, hEqBin, hNe⟩
  -- WLOG `k₁.1 < k₂.1`
  have hPair : ∃ m₁ m₂ : ℕ, m₁ < m₂ ∧ m₂ ≤ L ∧
      |Int.fract ((m₂ : ℝ) * α) - Int.fract ((m₁ : ℝ) * α)| ≤ 1 / (L : ℝ) := by
    have hBound : ∀ i j : Fin (L + 1), bin i = bin j →
        |Int.fract ((j.1 : ℝ) * α) - Int.fract ((i.1 : ℝ) * α)| ≤ 1 / (L : ℝ) := by
      intro i j hB
      have hFl : Nat.floor ((L : ℝ) * Int.fract ((i.1 : ℝ) * α)) =
          Nat.floor ((L : ℝ) * Int.fract ((j.1 : ℝ) * α)) := congrArg Fin.val hB
      set m := Nat.floor ((L : ℝ) * Int.fract ((i.1 : ℝ) * α))
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      have hi1 : (m : ℝ) ≤ (L : ℝ) * Int.fract ((i.1 : ℝ) * α) :=
        Nat.floor_le (mul_nonneg hLpos.le (Int.fract_nonneg _))
      have hi2 : (L : ℝ) * Int.fract ((i.1 : ℝ) * α) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hj1 : (m : ℝ) ≤ (L : ℝ) * Int.fract ((j.1 : ℝ) * α) := by
        rw [hFl]; exact Nat.floor_le (mul_nonneg hLpos.le (Int.fract_nonneg _))
      have hj2 : (L : ℝ) * Int.fract ((j.1 : ℝ) * α) < (m : ℝ) + 1 := by
        rw [hFl]; exact Nat.lt_floor_add_one _
      rw [abs_le]
      constructor
      · have h1 : -(1 : ℝ) ≤ (Int.fract ((j.1 : ℝ) * α) - Int.fract ((i.1 : ℝ) * α)) * (L : ℝ) := by
          linarith
        have h2 := (div_le_iff₀ hLpos).mpr h1
        linarith [show -(1 : ℝ) / (L : ℝ) = -(1 / (L : ℝ)) by ring]
      · have : (L : ℝ) * (Int.fract ((j.1 : ℝ) * α) - Int.fract ((i.1 : ℝ) * α)) ≤ 1 := by linarith
        rw [le_div_iff₀ hLpos]; linarith
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hNe) with hlt | hgt
    · exact ⟨k₁.1, k₂.1, hlt, Nat.lt_succ_iff.mp k₂.2, hBound k₁ k₂ hEqBin⟩
    · exact ⟨k₂.1, k₁.1, hgt, Nat.lt_succ_iff.mp k₁.2, hBound k₂ k₁ hEqBin.symm⟩
  rcases hPair with ⟨m₁, m₂, hlt, hm₂, hDist⟩
  set q0 : ℕ := m₂ - m₁
  set a0 : ℤ := ⌊(m₂ : ℝ) * α⌋ - ⌊(m₁ : ℝ) * α⌋
  have hq0Pos : 1 ≤ q0 := by omega
  have hq0Le : q0 ≤ L := by omega
  have hDiffEq : (q0 : ℝ) * α - (a0 : ℝ) =
      Int.fract ((m₂ : ℝ) * α) - Int.fract ((m₁ : ℝ) * α) := by
    have hqCast : (q0 : ℝ) = (m₂ : ℝ) - (m₁ : ℝ) := by rw [Nat.cast_sub (by omega : m₁ ≤ m₂)]
    have haCast : (a0 : ℝ) = (⌊(m₂ : ℝ) * α⌋ : ℝ) - (⌊(m₁ : ℝ) * α⌋ : ℝ) := by
      dsimp only [a0]; push_cast; rfl
    rw [hqCast, haCast, Int.fract, Int.fract]; ring
  have hAbs0 : |(q0 : ℝ) * α - (a0 : ℝ)| ≤ 1 / (L : ℝ) := by rw [hDiffEq]; exact hDist
  -- Reduce `a0 / q0` to lowest terms by `g = Nat.gcd a0.natAbs q0 ≥ 1`
  set g : ℕ := Nat.gcd a0.natAbs q0
  have hgPos : 1 ≤ g := Nat.pos_of_ne_zero (by
    intro h0; have : q0 = 0 := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
  set q : ℕ := q0 / g
  set a : ℤ := a0 / (g : ℤ)
  have hqMul : g * q = q0 := Nat.mul_div_cancel' (Nat.gcd_dvd_right a0.natAbs q0)
  have haMul : (g : ℤ) * a = a0 := Int.mul_ediv_cancel'
    (Int.natCast_dvd.mpr (Nat.gcd_dvd_left a0.natAbs q0))
  have hqPos : 1 ≤ q := by
    by_contra h0
    have hqz : q = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [hqz, mul_zero] at hqMul; omega
  have hqLe : q ≤ L := le_trans (Nat.div_le_self q0 g) hq0Le
  have hCop : Nat.Coprime a.natAbs q := by
    have haAbs : g * a.natAbs = a0.natAbs := by
      have := congrArg Int.natAbs haMul
      simpa [Int.natAbs_mul] using this
    have hGcd : g * Nat.gcd a.natAbs q = g := by
      rw [← Nat.gcd_mul_left, haAbs, hqMul]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by linarith)
  refine ⟨a, q, hqPos, hqLe, hCop, ?_⟩
  have hqRpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq0Rpos : (0 : ℝ) < (q0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgRpos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRatioEq : (a : ℝ) / (q : ℝ) = (a0 : ℝ) / (q0 : ℝ) := by
    have hqC : (q0 : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hqMul.symm
    have haC : (a0 : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast haMul.symm
    rw [hqC, haC]; field_simp [hgRpos.ne', hqRpos.ne']
  rw [hRatioEq]
  have hEqAbs : |α - (a0 : ℝ) / (q0 : ℝ)| = |(q0 : ℝ) * α - (a0 : ℝ)| / (q0 : ℝ) := by
    have hAlg : α - (a0 : ℝ) / (q0 : ℝ) = ((q0 : ℝ) * α - (a0 : ℝ)) / (q0 : ℝ) := by
      field_simp [hq0Rpos.ne']
    rw [hAlg, abs_div, abs_of_pos hq0Rpos]
  rw [hEqAbs]
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  calc |(q0 : ℝ) * α - (a0 : ℝ)| / (q0 : ℝ)
      ≤ (1 / (L : ℝ)) / (q0 : ℝ) := div_le_div_of_nonneg_right hAbs0 hq0Rpos.le
    _ = 1 / ((q0 : ℝ) * (L : ℝ)) := by ring
    _ ≤ 1 / ((q : ℝ) * (L : ℝ)) := by
        apply one_div_le_one_div_of_le (mul_pos hqRpos hLpos)
        have : (q : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast Nat.div_le_self q0 g
        exact mul_le_mul_of_nonneg_right this hLpos.le

/-- **Complete All-Case Monomial Closure for Lemma 3.8(i) (`k ≥ 4`)**:
    Given ANY four nonnegative frequency profiles `A, B, G, C` on a finite torus `𝕋`
    (representing `|K̂_≤^{(2)}|, |K̂_≤|, |K̂_>|, |K̂_{>,∥}^{(2)}|`) partitioned into major arcs `M`
    and minor arcs `m = Mᶜ`, satisfying abstract estimates (a)–(e) at scale `S > 0`,
    EVERY monomial `A^a * B^b * G^{b + 2c} * C^d` with `a + b + c + d = k ≥ 4` satisfies an
    explicit closed-form `L¹(𝕋)` bound covering ALL 4 branches:
    1. `d ≥ 2`: pure `L^∞` bound;
    2. `d = 1`: all 4 subcases (`b + 2c ≥ 4` via `L⁴(G)`, `a ≥ 2` via `L²(A)`, `a = 1 ∧ b + 2c ∈ {2, 3}`
       via Cauchy–Schwarz on `A · G²`, and `(a, b, c) = (0, 3, 0)` via `L³ ≤ L⁴` Hölder!);
    3. `d = 0 ∧ b + 2c ≥ 4`: `L⁴(G)` + `L^∞`;
    4. `d = 0 ∧ b + 2c ≤ 3`: split into `M` (major arc) + `m` (minor arc subcases `a ≥ 2` and `(b, c) = (3, 0)`). -/
theorem monomial_closure_k_ge_4 {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : Finset ι) (A B G C : ι → ℝ)
    (hAnn : ∀ ξ, 0 ≤ A ξ) (hBnn : ∀ ξ, 0 ≤ B ξ)
    (hGnn : ∀ ξ, 0 ≤ G ξ) (hCnn : ∀ ξ, 0 ≤ C ξ)
    {M_A M_B M_G M_C L2_A L4_G m_A m_B Maj : ℝ}
    (hMA : 0 ≤ M_A) (hMB : 0 ≤ M_B) (hMG : 0 ≤ M_G) (hMC : 0 ≤ M_C)
    (hL2 : 0 ≤ L2_A) (_hL4 : 0 ≤ L4_G) (hmA : 0 ≤ m_A) (hmB : 0 ≤ m_B) (_hMaj0 : 0 ≤ Maj)
    -- (a)-(b) L^∞ bounds
    (hA_inf : ∀ ξ, A ξ ≤ M_A) (hB_inf : ∀ ξ, B ξ ≤ M_B)
    (hG_inf : ∀ ξ, G ξ ≤ M_G) (hC_inf : ∀ ξ, C ξ ≤ M_C)
    -- (b1) L²(A) and (c) L⁴(G) averages
    (hA_L2 : ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, A ξ ^ 2 ≤ L2_A)
    (hG_L4 : ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, G ξ ^ 4 ≤ L4_G)
    -- (e) Minor-arc L^∞ savings on `Mᶜ`
    (hA_min : ∀ ξ, ξ ∉ M → A ξ ≤ m_A)
    (hB_min : ∀ ξ, ξ ∉ M → B ξ ≤ m_B)
    (a b c d : ℕ) (hk : 4 ≤ a + b + c + d)
    -- (d) Major-arc bound for the `(d = 0, b + 2c ≤ 3)` branch
    (hMaj : d = 0 → b + 2 * c ≤ 3 →
      ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ ∈ M, A ξ ^ a * B ξ ^ b * G ξ ^ (b + 2 * c) ≤ Maj) :
    ((1 : ℝ) / (Fintype.card ι : ℝ)) *
      ∑ ξ : ι, A ξ ^ a * B ξ ^ b * G ξ ^ (b + 2 * c) * C ξ ^ d ≤
    if 2 ≤ d then
      M_A ^ a * M_B ^ b * M_G ^ (b + 2 * c) * M_C ^ d
    else if d = 1 then
      if 4 ≤ b + 2 * c then
        M_A ^ a * M_B ^ b * M_G ^ (b + 2 * c - 4) * M_C * L4_G
      else if 2 ≤ a then
        M_A ^ (a - 2) * M_B ^ b * M_G ^ (b + 2 * c) * M_C * L2_A
      else if a = 1 ∧ 2 ≤ b + 2 * c then
        M_B ^ b * M_G ^ (b + 2 * c - 2) * M_C * Real.sqrt (L2_A * L4_G)
      else
        -- Necessarily `(a, b, c) = (0, 3, 0)` (when `k = 4`)!
        M_B ^ b * M_C * (L4_G ^ ((3 : ℝ) / 4))
    else if 4 ≤ b + 2 * c then
      M_A ^ a * M_B ^ b * M_G ^ (b + 2 * c - 4) * L4_G
    else if 2 ≤ a then
      Maj + (if 3 ≤ a then m_A * M_A ^ (a - 3) * M_B ^ b * M_G ^ (b + 2 * c) * L2_A
             else m_B * M_B ^ (b - 1) * M_G ^ (b + 2 * c) * L2_A)
    else
      -- Necessarily `d = 0, a = 1, b = 3, c = 0`!
      Maj + m_B ^ 3 * M_G * Real.sqrt (L2_A * L4_G) := by
  have hCardPos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hAvgConst : ∀ K : ℝ, ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ _ξ : ι, K = K := by
    intro K; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hCardPos.ne']
  have hAvgCS : ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, A ξ * G ξ ^ 2 ≤ Real.sqrt (L2_A * L4_G) := by
    have hCS := finset_cauchy_schwarz (Finset.univ : Finset ι) A (fun ξ => G ξ ^ 2)
    have hG4 : ∑ ξ : ι, (G ξ ^ 2) ^ 2 = ∑ ξ : ι, G ξ ^ 4 := Finset.sum_congr rfl fun ξ _ => by ring
    rw [hG4] at hCS
    have hSq : (((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, A ξ * G ξ ^ 2) ^ 2 ≤ L2_A * L4_G := by
      calc (((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, A ξ * G ξ ^ 2) ^ 2
          = ((1 : ℝ) / (Fintype.card ι : ℝ)) ^ 2 * (∑ ξ : ι, A ξ * G ξ ^ 2) ^ 2 := by ring
        _ ≤ ((1 : ℝ) / (Fintype.card ι : ℝ)) ^ 2 * ((∑ ξ : ι, A ξ ^ 2) * (∑ ξ : ι, G ξ ^ 4)) :=
            mul_le_mul_of_nonneg_left hCS (by positivity)
        _ = (((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, A ξ ^ 2) *
            (((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, G ξ ^ 4) := by ring
        _ ≤ L2_A * L4_G :=
            mul_le_mul hA_L2 hG_L4 (mul_nonneg (by positivity) (Finset.sum_nonneg fun ξ _ => by positivity)) hL2
    exact Real.le_sqrt_of_sq_le hSq
  -- Helper for pulling out L^∞ factors
  have hPowLe : ∀ (f : ι → ℝ) (Mf : ℝ) (e : ℕ) (ξ : ι),
      0 ≤ f ξ → f ξ ≤ Mf → f ξ ^ e ≤ Mf ^ e :=
    fun _ _ e _ h0 hle => pow_le_pow_left₀ h0 hle e
  split_ifs with hd2 hd1 hbc4 ha2 ha1bc hbc4' ha2' ha3
  -- Branch 1: `d ≥ 2`
  · calc ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, A ξ ^ a * B ξ ^ b * G ξ ^ (b + 2 * c) * C ξ ^ d
        ≤ ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ _ξ : ι, M_A ^ a * M_B ^ b * M_G ^ (b + 2 * c) * M_C ^ d := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun ξ _ => ?_
          have h1 := hPowLe A M_A a ξ (hAnn ξ) (hA_inf ξ)
          have h2 := hPowLe B M_B b ξ (hBnn ξ) (hB_inf ξ)
          have h3 := hPowLe G M_G (b + 2 * c) ξ (hGnn ξ) (hG_inf ξ)
          have h4 := hPowLe C M_C d ξ (hCnn ξ) (hC_inf ξ)
          have h12 := mul_le_mul h1 h2 (pow_nonneg (hBnn ξ) b) (pow_nonneg hMA a)
          have h123 := mul_le_mul h12 h3 (pow_nonneg (hGnn ξ) _) (mul_nonneg (pow_nonneg hMA a) (pow_nonneg hMB b))
          exact mul_le_mul h123 h4 (pow_nonneg (hCnn ξ) d) (by positivity)
      _ = M_A ^ a * M_B ^ b * M_G ^ (b + 2 * c) * M_C ^ d := hAvgConst _
  -- Branch 2a: `d = 1, b + 2c ≥ 4`
  · subst hd1
    have hSplitG : ∀ ξ, G ξ ^ (b + 2 * c) = G ξ ^ (b + 2 * c - 4) * G ξ ^ 4 := by
      intro ξ; rw [← pow_add, Nat.sub_add_cancel hbc4]
    calc ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, A ξ ^ a * B ξ ^ b * G ξ ^ (b + 2 * c) * C ξ ^ 1
        ≤ ((1 : ℝ) / (Fintype.card ι : ℝ)) *
            ∑ ξ : ι, (M_A ^ a * M_B ^ b * M_G ^ (b + 2 * c - 4) * M_C) * G ξ ^ 4 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun ξ _ => ?_
          rw [hSplitG ξ, pow_one]
          have h1 := hPowLe A M_A a ξ (hAnn ξ) (hA_inf ξ)
          have h2 := hPowLe B M_B b ξ (hBnn ξ) (hB_inf ξ)
          have h3 := hPowLe G M_G (b + 2 * c - 4) ξ (hGnn ξ) (hG_inf ξ)
          have h4 := hC_inf ξ
          have h12 := mul_le_mul h1 h2 (pow_nonneg (hBnn ξ) b) (pow_nonneg hMA a)
          have h123 := mul_le_mul h12 h3 (pow_nonneg (hGnn ξ) _) (by positivity)
          have h1234 := mul_le_mul h123 h4 (hCnn ξ) (by positivity)
          calc A ξ ^ a * B ξ ^ b * (G ξ ^ (b + 2 * c - 4) * G ξ ^ 4) * C ξ
              = (A ξ ^ a * B ξ ^ b * G ξ ^ (b + 2 * c - 4) * C ξ) * G ξ ^ 4 := by ring
            _ ≤ (M_A ^ a * M_B ^ b * M_G ^ (b + 2 * c - 4) * M_C) * G ξ ^ 4 :=
                mul_le_mul_of_nonneg_right h1234 (by positivity)
      _ = (M_A ^ a * M_B ^ b * M_G ^ (b + 2 * c - 4) * M_C) *
            (((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, G ξ ^ 4) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ M_A ^ a * M_B ^ b * M_G ^ (b + 2 * c - 4) * M_C * L4_G :=
          mul_le_mul_of_nonneg_left hG_L4 (by positivity)
  -- Branch 2b: `d = 1, b + 2c < 4, a ≥ 2`
  · subst hd1
    have hSplitA : ∀ ξ, A ξ ^ a = A ξ ^ (a - 2) * A ξ ^ 2 := by
      intro ξ; rw [← pow_add, Nat.sub_add_cancel ha2]
    calc ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, A ξ ^ a * B ξ ^ b * G ξ ^ (b + 2 * c) * C ξ ^ 1
        ≤ ((1 : ℝ) / (Fintype.card ι : ℝ)) *
            ∑ ξ : ι, (M_A ^ (a - 2) * M_B ^ b * M_G ^ (b + 2 * c) * M_C) * A ξ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun ξ _ => ?_
          rw [hSplitA ξ, pow_one]
          have h1 := hPowLe A M_A (a - 2) ξ (hAnn ξ) (hA_inf ξ)
          have h2 := hPowLe B M_B b ξ (hBnn ξ) (hB_inf ξ)
          have h3 := hPowLe G M_G (b + 2 * c) ξ (hGnn ξ) (hG_inf ξ)
          have h4 := hC_inf ξ
          have h12 := mul_le_mul h1 h2 (pow_nonneg (hBnn ξ) b) (pow_nonneg hMA _)
          have h123 := mul_le_mul h12 h3 (pow_nonneg (hGnn ξ) _) (by positivity)
          have h1234 := mul_le_mul h123 h4 (hCnn ξ) (by positivity)
          calc A ξ ^ (a - 2) * A ξ ^ 2 * B ξ ^ b * G ξ ^ (b + 2 * c) * C ξ
              = (A ξ ^ (a - 2) * B ξ ^ b * G ξ ^ (b + 2 * c) * C ξ) * A ξ ^ 2 := by ring
            _ ≤ (M_A ^ (a - 2) * M_B ^ b * M_G ^ (b + 2 * c) * M_C) * A ξ ^ 2 :=
                mul_le_mul_of_nonneg_right h1234 (sq_nonneg _)
      _ = (M_A ^ (a - 2) * M_B ^ b * M_G ^ (b + 2 * c) * M_C) *
            (((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, A ξ ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ M_A ^ (a - 2) * M_B ^ b * M_G ^ (b + 2 * c) * M_C * L2_A :=
          mul_le_mul_of_nonneg_left hA_L2 (by positivity)
  -- Branch 2c: `d = 1, a = 1, b + 2c ∈ {2, 3}` (Cauchy–Schwarz on `A · G²`)
  · subst hd1
    rcases ha1bc with ⟨ha1, hbc2⟩
    subst ha1
    have hSplitG : ∀ ξ, G ξ ^ (b + 2 * c) = G ξ ^ (b + 2 * c - 2) * G ξ ^ 2 := by
      intro ξ; rw [← pow_add, Nat.sub_add_cancel hbc2]
    calc ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, A ξ ^ 1 * B ξ ^ b * G ξ ^ (b + 2 * c) * C ξ ^ 1
        ≤ ((1 : ℝ) / (Fintype.card ι : ℝ)) *
            ∑ ξ : ι, (M_B ^ b * M_G ^ (b + 2 * c - 2) * M_C) * (A ξ * G ξ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun ξ _ => ?_
          rw [hSplitG ξ, pow_one, pow_one]
          have h2 := hPowLe B M_B b ξ (hBnn ξ) (hB_inf ξ)
          have h3 := hPowLe G M_G (b + 2 * c - 2) ξ (hGnn ξ) (hG_inf ξ)
          have h4 := hC_inf ξ
          have h23 := mul_le_mul h2 h3 (pow_nonneg (hGnn ξ) _) (pow_nonneg hMB b)
          have h234 := mul_le_mul h23 h4 (hCnn ξ) (by positivity)
          calc A ξ * B ξ ^ b * (G ξ ^ (b + 2 * c - 2) * G ξ ^ 2) * C ξ
              = (B ξ ^ b * G ξ ^ (b + 2 * c - 2) * C ξ) * (A ξ * G ξ ^ 2) := by ring
            _ ≤ (M_B ^ b * M_G ^ (b + 2 * c - 2) * M_C) * (A ξ * G ξ ^ 2) :=
                mul_le_mul_of_nonneg_right h234 (mul_nonneg (hAnn ξ) (sq_nonneg _))
      _ = (M_B ^ b * M_G ^ (b + 2 * c - 2) * M_C) *
            (((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, A ξ * G ξ ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ M_B ^ b * M_G ^ (b + 2 * c - 2) * M_C * Real.sqrt (L2_A * L4_G) :=
          mul_le_mul_of_nonneg_left hAvgCS (by positivity)
  -- Branch 2d: `d = 1`, remaining case — forces `(a, b, c) = (0, 3, 0)`! Uses `L³ ≤ L⁴` Hölder!
  · subst hd1
    have ha0 : a = 0 := by omega
    have hc0 : c = 0 := by omega
    have hb3 : b = 3 := by omega
    subst ha0; subst hc0; subst hb3
    have hHold : ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, G ξ ^ 3 ≤ L4_G ^ ((3 : ℝ) / 4) := by
      have h1 := avg_cube_le_avg_fourth_rpow (Finset.univ : Finset ι) Finset.univ_nonempty G (fun ξ _ => hGnn ξ)
      simp only [Finset.card_univ] at h1
      exact le_trans h1 (Real.rpow_le_rpow
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun ξ _ => by positivity))
        hG_L4 (by norm_num))
    calc ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, A ξ ^ 0 * B ξ ^ 3 * G ξ ^ (3 + 2 * 0) * C ξ ^ 1
        ≤ ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, (M_B ^ 3 * M_C) * G ξ ^ 3 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun ξ _ => ?_
          simp only [pow_zero, one_mul, mul_zero, add_zero, pow_one]
          have h2 := hPowLe B M_B 3 ξ (hBnn ξ) (hB_inf ξ)
          have h4 := hC_inf ξ
          have h24 := mul_le_mul h2 h4 (hCnn ξ) (pow_nonneg hMB 3)
          calc B ξ ^ 3 * G ξ ^ 3 * C ξ = (B ξ ^ 3 * C ξ) * G ξ ^ 3 := by ring
            _ ≤ (M_B ^ 3 * M_C) * G ξ ^ 3 := mul_le_mul_of_nonneg_right h24 (pow_nonneg (hGnn ξ) 3)
      _ = (M_B ^ 3 * M_C) * (((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, G ξ ^ 3) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ M_B ^ 3 * M_C * (L4_G ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hHold (by positivity)
  -- Branch 3: `d = 0, b + 2c ≥ 4`
  · have hd0 : d = 0 := by omega
    subst hd0
    have hSplitG : ∀ ξ, G ξ ^ (b + 2 * c) = G ξ ^ (b + 2 * c - 4) * G ξ ^ 4 := by
      intro ξ; rw [← pow_add, Nat.sub_add_cancel hbc4']
    calc ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, A ξ ^ a * B ξ ^ b * G ξ ^ (b + 2 * c) * C ξ ^ 0
        ≤ ((1 : ℝ) / (Fintype.card ι : ℝ)) *
            ∑ ξ : ι, (M_A ^ a * M_B ^ b * M_G ^ (b + 2 * c - 4)) * G ξ ^ 4 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun ξ _ => ?_
          rw [hSplitG ξ, pow_zero, mul_one]
          have h1 := hPowLe A M_A a ξ (hAnn ξ) (hA_inf ξ)
          have h2 := hPowLe B M_B b ξ (hBnn ξ) (hB_inf ξ)
          have h3 := hPowLe G M_G (b + 2 * c - 4) ξ (hGnn ξ) (hG_inf ξ)
          have h12 := mul_le_mul h1 h2 (pow_nonneg (hBnn ξ) b) (pow_nonneg hMA a)
          have h123 := mul_le_mul h12 h3 (pow_nonneg (hGnn ξ) _) (by positivity)
          calc A ξ ^ a * B ξ ^ b * (G ξ ^ (b + 2 * c - 4) * G ξ ^ 4)
              = (A ξ ^ a * B ξ ^ b * G ξ ^ (b + 2 * c - 4)) * G ξ ^ 4 := by ring
            _ ≤ (M_A ^ a * M_B ^ b * M_G ^ (b + 2 * c - 4)) * G ξ ^ 4 :=
                mul_le_mul_of_nonneg_right h123 (by positivity)
      _ = (M_A ^ a * M_B ^ b * M_G ^ (b + 2 * c - 4)) *
            (((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, G ξ ^ 4) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ M_A ^ a * M_B ^ b * M_G ^ (b + 2 * c - 4) * L4_G :=
          mul_le_mul_of_nonneg_left hG_L4 (by positivity)
  -- Branch 4a: `d = 0, b + 2c ≤ 3, a ≥ 3`
  · have hd0 : d = 0 := by omega
    subst hd0
    have hbcLe : b + 2 * c ≤ 3 := by omega
    have hSplitUniv : ∑ ξ : ι, A ξ ^ a * B ξ ^ b * G ξ ^ (b + 2 * c) * C ξ ^ 0 =
        (∑ ξ ∈ M, A ξ ^ a * B ξ ^ b * G ξ ^ (b + 2 * c)) +
        (∑ ξ ∈ Mᶜ, A ξ ^ a * B ξ ^ b * G ξ ^ (b + 2 * c)) := by
      simp only [pow_zero, mul_one]
      exact (Finset.sum_add_sum_compl M _).symm
    rw [hSplitUniv, mul_add]
    apply add_le_add (hMaj rfl hbcLe)
    have hSplitA : ∀ ξ, A ξ ^ a = A ξ * A ξ ^ (a - 3) * A ξ ^ 2 := by
      intro ξ; rw [← pow_succ', ← pow_add]; congr 1; omega
    calc ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ ∈ Mᶜ, A ξ ^ a * B ξ ^ b * G ξ ^ (b + 2 * c)
        ≤ ((1 : ℝ) / (Fintype.card ι : ℝ)) *
            ∑ ξ ∈ Mᶜ, (m_A * M_A ^ (a - 3) * M_B ^ b * M_G ^ (b + 2 * c)) * A ξ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun ξ hξ => ?_
          rw [hSplitA ξ]
          have h0 := hA_min ξ (Finset.mem_compl.mp hξ)
          have h1 := hPowLe A M_A (a - 3) ξ (hAnn ξ) (hA_inf ξ)
          have h2 := hPowLe B M_B b ξ (hBnn ξ) (hB_inf ξ)
          have h3 := hPowLe G M_G (b + 2 * c) ξ (hGnn ξ) (hG_inf ξ)
          have h01 := mul_le_mul h0 h1 (pow_nonneg (hAnn ξ) _) hmA
          have h012 := mul_le_mul h01 h2 (pow_nonneg (hBnn ξ) b) (by positivity)
          have h0123 := mul_le_mul h012 h3 (pow_nonneg (hGnn ξ) _) (by positivity)
          calc A ξ * A ξ ^ (a - 3) * A ξ ^ 2 * B ξ ^ b * G ξ ^ (b + 2 * c)
              = (A ξ * A ξ ^ (a - 3) * B ξ ^ b * G ξ ^ (b + 2 * c)) * A ξ ^ 2 := by ring
            _ ≤ (m_A * M_A ^ (a - 3) * M_B ^ b * M_G ^ (b + 2 * c)) * A ξ ^ 2 :=
                mul_le_mul_of_nonneg_right h0123 (sq_nonneg _)
      _ ≤ ((1 : ℝ) / (Fintype.card ι : ℝ)) *
            ∑ ξ : ι, (m_A * M_A ^ (a - 3) * M_B ^ b * M_G ^ (b + 2 * c)) * A ξ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ξ _ _ => by positivity)
      _ = (m_A * M_A ^ (a - 3) * M_B ^ b * M_G ^ (b + 2 * c)) *
            (((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, A ξ ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ m_A * M_A ^ (a - 3) * M_B ^ b * M_G ^ (b + 2 * c) * L2_A :=
          mul_le_mul_of_nonneg_left hA_L2 (by positivity)
  -- Branch 4b: `d = 0, b + 2c ≤ 3, a = 2` (forces `b ≥ 1` since `a + b + c ≥ 4` and `b + 2c ≤ 3`!)
  · have hd0 : d = 0 := by omega
    subst hd0
    have haEq2 : a = 2 := by omega
    subst haEq2
    have hb1 : 1 ≤ b := by omega
    have hbcLe : b + 2 * c ≤ 3 := by omega
    have hSplitUniv : ∑ ξ : ι, A ξ ^ 2 * B ξ ^ b * G ξ ^ (b + 2 * c) * C ξ ^ 0 =
        (∑ ξ ∈ M, A ξ ^ 2 * B ξ ^ b * G ξ ^ (b + 2 * c)) +
        (∑ ξ ∈ Mᶜ, A ξ ^ 2 * B ξ ^ b * G ξ ^ (b + 2 * c)) := by
      simp only [pow_zero, mul_one]
      exact (Finset.sum_add_sum_compl M _).symm
    rw [hSplitUniv, mul_add]
    apply add_le_add (hMaj rfl hbcLe)
    have hSplitB : ∀ ξ, B ξ ^ b = B ξ * B ξ ^ (b - 1) := by
      intro ξ; rw [← pow_succ', Nat.sub_add_cancel hb1]
    calc ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ ∈ Mᶜ, A ξ ^ 2 * B ξ ^ b * G ξ ^ (b + 2 * c)
        ≤ ((1 : ℝ) / (Fintype.card ι : ℝ)) *
            ∑ ξ ∈ Mᶜ, (m_B * M_B ^ (b - 1) * M_G ^ (b + 2 * c)) * A ξ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun ξ hξ => ?_
          rw [hSplitB ξ]
          have h0 := hB_min ξ (Finset.mem_compl.mp hξ)
          have h1 := hPowLe B M_B (b - 1) ξ (hBnn ξ) (hB_inf ξ)
          have h2 := hPowLe G M_G (b + 2 * c) ξ (hGnn ξ) (hG_inf ξ)
          have h01 := mul_le_mul h0 h1 (pow_nonneg (hBnn ξ) _) hmB
          have h012 := mul_le_mul h01 h2 (pow_nonneg (hGnn ξ) _) (by positivity)
          calc A ξ ^ 2 * (B ξ * B ξ ^ (b - 1)) * G ξ ^ (b + 2 * c)
              = (B ξ * B ξ ^ (b - 1) * G ξ ^ (b + 2 * c)) * A ξ ^ 2 := by ring
            _ ≤ (m_B * M_B ^ (b - 1) * M_G ^ (b + 2 * c)) * A ξ ^ 2 :=
                mul_le_mul_of_nonneg_right h012 (sq_nonneg _)
      _ ≤ ((1 : ℝ) / (Fintype.card ι : ℝ)) *
            ∑ ξ : ι, (m_B * M_B ^ (b - 1) * M_G ^ (b + 2 * c)) * A ξ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ξ _ _ => by positivity)
      _ = (m_B * M_B ^ (b - 1) * M_G ^ (b + 2 * c)) *
            (((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, A ξ ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ m_B * M_B ^ (b - 1) * M_G ^ (b + 2 * c) * L2_A :=
          mul_le_mul_of_nonneg_left hA_L2 (by positivity)
  -- Branch 4c: `d = 0, b + 2c ≤ 3, a < 2` — forces `a = 1, b = 3, c = 0`!
  · have hd0 : d = 0 := by omega
    have ha1 : a = 1 := by omega
    have hb3 : b = 3 := by omega
    have hc0 : c = 0 := by omega
    subst hd0; subst ha1; subst hb3; subst hc0
    have hSplitUniv : ∑ ξ : ι, A ξ ^ 1 * B ξ ^ 3 * G ξ ^ (3 + 2 * 0) * C ξ ^ 0 =
        (∑ ξ ∈ M, A ξ ^ 1 * B ξ ^ 3 * G ξ ^ (3 + 2 * 0)) +
        (∑ ξ ∈ Mᶜ, A ξ ^ 1 * B ξ ^ 3 * G ξ ^ (3 + 2 * 0)) := by
      simp only [pow_zero, mul_one]
      exact (Finset.sum_add_sum_compl M _).symm
    rw [hSplitUniv, mul_add]
    apply add_le_add (hMaj rfl (by omega))
    calc ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ ∈ Mᶜ, A ξ ^ 1 * B ξ ^ 3 * G ξ ^ (3 + 2 * 0)
        ≤ ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ ∈ Mᶜ, (m_B ^ 3 * M_G) * (A ξ * G ξ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun ξ hξ => ?_
          simp only [pow_one, mul_zero, add_zero]
          have h0 := hPowLe B m_B 3 ξ (hBnn ξ) (hB_min ξ (Finset.mem_compl.mp hξ))
          have h1 := hG_inf ξ
          have h01 := mul_le_mul h0 h1 (hGnn ξ) (pow_nonneg hmB 3)
          calc A ξ * B ξ ^ 3 * G ξ ^ 3 = (B ξ ^ 3 * G ξ) * (A ξ * G ξ ^ 2) := by ring
            _ ≤ (m_B ^ 3 * M_G) * (A ξ * G ξ ^ 2) :=
                mul_le_mul_of_nonneg_right h01 (mul_nonneg (hAnn ξ) (sq_nonneg _))
      _ ≤ ((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, (m_B ^ 3 * M_G) * (A ξ * G ξ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun ξ _ _ => mul_nonneg (by positivity) (mul_nonneg (hAnn ξ) (sq_nonneg _)))
      _ = (m_B ^ 3 * M_G) * (((1 : ℝ) / (Fintype.card ι : ℝ)) * ∑ ξ : ι, A ξ * G ξ ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ m_B ^ 3 * M_G * Real.sqrt (L2_A * L4_G) :=
          mul_le_mul_of_nonneg_left hAvgCS (by positivity)

/-- **Fourier Inversion Upper Bound for `k`-Fold Iterated Non-Collinear Convolution**:
    For any `N ≥ 4n`, `k ≥ 1`, and `w ∈ 𝕋_N²`, `‖(K^{(2)})^{*k}(w)‖` is bounded by the
    exact torus Fourier average `(1 / N²) ∑_ξ ‖K̂^{(2)}(ξ)‖^k`, which via Eq. (29) satisfies
    `‖K̂^{(2)}(ξ)‖^k ≤ (|K̂_≤^{(2)}(ξ)| + 2|K̂_≤(ξ)||K̂_>(ξ)| + |K̂_>(ξ)|² + |K̂_{>,∥}^{(2)}(ξ)|)^k`! -/
theorem iterConv_K2_le_fourier_avg {N n : ℕ} [NeZero N] (hN : 4 * n ≤ N)
    (E_lo E_max : ℝ) (k : ℕ) (w : ZMod N × ZMod N) :
    let K2T := embedTorus N n (convNoncolZ n (K0 n E_lo) (K0 n E_lo))
    let A := fun ξ => ‖dft2D N (embedTorus N n (convNoncolZ n (K_le n E_lo E_max) (K_le n E_lo E_max))) ξ‖
    let B := fun ξ => ‖dft2D N (embedTorus N n (K_le n E_lo E_max)) ξ‖
    let G := fun ξ => ‖dft2D N (embedTorus N n (K_gt n E_lo E_max)) ξ‖
    let C := fun ξ => ‖dft2D N (embedTorus N n (convColZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max))) ξ‖
    ‖iterConv2D N K2T k w‖ ≤
      ((1 : ℝ) / ((N : ℝ) ^ 2)) *
        ∑ ξ : ZMod N × ZMod N, (A ξ + 2 * B ξ * G ξ + G ξ ^ 2 + C ξ) ^ k := by
  intro K2T A B G C
  rw [fourier_inversion_2D (iterConv2D N K2T k) w, norm_mul]
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by have := NeZero.pos N; positivity
  have hNormInv : ‖(1 : ℂ) / ((N : ℂ) ^ 2)‖ = (1 : ℝ) / ((N : ℝ) ^ 2) := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
  rw [hNormInv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ‖∑ ξ : ZMod N × ZMod N, dft2D N (iterConv2D N K2T k) ξ * chi2D N ξ w‖
      ≤ ∑ ξ : ZMod N × ZMod N, ‖dft2D N (iterConv2D N K2T k) ξ * chi2D N ξ w‖ := norm_sum_le _ _
    _ = ∑ ξ : ZMod N × ZMod N, ‖dft2D N K2T ξ‖ ^ k := by
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [norm_mul, norm_chi2D, mul_one, dft2D_iterConv, norm_pow]
    _ ≤ ∑ ξ : ZMod N × ZMod N, (A ξ + 2 * B ξ * G ξ + G ξ ^ 2 + C ξ) ^ k := by
        refine Finset.sum_le_sum fun ξ _ => ?_
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [fourier_K2_exact hN E_lo E_max ξ]
        have hTri1 := norm_sub_le
          (dft2D N (embedTorus N n (convNoncolZ n (K_le n E_lo E_max) (K_le n E_lo E_max))) ξ +
           2 * dft2D N (embedTorus N n (K_le n E_lo E_max)) ξ *
               dft2D N (embedTorus N n (K_gt n E_lo E_max)) ξ +
           (dft2D N (embedTorus N n (K_gt n E_lo E_max)) ξ) ^ 2)
          (dft2D N (embedTorus N n (convColZ n (K_gt n E_lo E_max) (K_gt n E_lo E_max))) ξ)
        have hTri2 := norm_add_le
          (dft2D N (embedTorus N n (convNoncolZ n (K_le n E_lo E_max) (K_le n E_lo E_max))) ξ +
           2 * dft2D N (embedTorus N n (K_le n E_lo E_max)) ξ *
               dft2D N (embedTorus N n (K_gt n E_lo E_max)) ξ)
          ((dft2D N (embedTorus N n (K_gt n E_lo E_max)) ξ) ^ 2)
        have hTri3 := norm_add_le
          (dft2D N (embedTorus N n (convNoncolZ n (K_le n E_lo E_max) (K_le n E_lo E_max))) ξ)
          (2 * dft2D N (embedTorus N n (K_le n E_lo E_max)) ξ *
               dft2D N (embedTorus N n (K_gt n E_lo E_max)) ξ)
        have hNormMid : ‖(2 : ℂ) * dft2D N (embedTorus N n (K_le n E_lo E_max)) ξ *
            dft2D N (embedTorus N n (K_gt n E_lo E_max)) ξ‖ = 2 * B ξ * G ξ := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat]
        have hNormSq : ‖(dft2D N (embedTorus N n (K_gt n E_lo E_max)) ξ) ^ 2‖ = G ξ ^ 2 := by
          rw [norm_pow]
        dsimp only [A, C] at *
        linarith

end NoThreeInLine.Analytic
