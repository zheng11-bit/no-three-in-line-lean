import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Process.Params

/-!
# Dominant Clock, Turn-On Amplifier, and Barrier Increments (Section 5.2--5.3)

Formalizes the inhomogeneous error functions and barrier calculus of Section 5 of the manuscript:
- `eClock p n psi`: dominant-clock reference scale `e(t) = n^{-η₁/4} exp(c₀ Ψ(t) ln n) ∈ [n^{-η₁/4}, n^{-η₁/8}]`;
- `eClock_rpow_integral_le`: exact `1 / ln n` cancellation for `∫₀^{t_k} e(s)^P ds ≤ e(t_k)^P / (P c₀ ln n)`;
- `localAmp K1 ln_n x`: bounded local turn-on amplifier `ϑ(t) = exp(K₁ ln n · min(x, 1/ln n)) ∈ [1, e^{K₁}]`;
- **Lemma 5.2 (`two_regime_small`, `two_regime_bulk`)**: exact small-turn-on vs. bulk dichotomy of `g_V(t)`;
- **Lemma 5.4(i)–(iii) (`tier0_activates_earlier`, `uncond_window_ratio`, `barrier_deriv_lower_bound`,
  `discrete_barrier_increment_taylor`)**: activation order, unconditional reference-to-window ratios
  `v_ref(t) / W_V(t')` and `v_ref(t) / (ρ_j(t) W_V(t'))`, and the exact one-step barrier increment Eq. (170)–(175).
-/

namespace NoThreeInLine.DEM

open scoped BigOperators
open NoThreeInLine.Process

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hps (le_trans hfa hga)

/-! ### 1. Dominant Clock `e(t)` and Exact `1 / ln n` Integral Cancellation -/

/-- Dominant-clock reference scale `e(t) = exp((-η₁/4 + c₀ Ψ(t)) ln n) = n^{-η₁/4} exp(c₀ Ψ(t) ln n)`. -/
noncomputable def eClock (p : ScheduleBase) (n psi : ℝ) : ℝ :=
  Real.exp ((-(p.eta1 / 4) + p.c0 * psi) * Real.log n)

lemma eClock_pos (p : ScheduleBase) (n psi : ℝ) : 0 < eClock p n psi :=
  Real.exp_pos _

lemma eClock_eq_rpow_mul_exp (p : ScheduleBase) {n : ℝ} (hn : 0 < n) (psi : ℝ) :
    eClock p n psi = n ^ (-(p.eta1 / 4)) * Real.exp (p.c0 * psi * Real.log n) := by
  unfold eClock
  rw [add_mul, Real.exp_add, Real.rpow_def_of_pos hn]
  congr 1; congr 1; ring

/-- **Eq. (95) Clock Range**: for `1 < n` and `0 ≤ Ψ(t) ≤ Ψ(T)`,
    `n^{-η₁/4} ≤ e(t) ≤ n^{-η₁/8} < 1`. -/
theorem eClock_bounds (p : ScheduleBase) {n psi : ℝ} (hn : 1 < n)
    (hpsi0 : 0 ≤ psi) (hpsiT : psi ≤ p.psiT) :
    n ^ (-(p.eta1 / 4)) ≤ eClock p n psi ∧
    eClock p n psi ≤ n ^ (-(p.eta1 / 8)) ∧
    eClock p n psi ≤ 1 := by
  have hn0 : 0 < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos hn
  have hc0Psi : p.c0 * psi ≤ p.eta1 / 8 := by
    have hMax : p.psiT ≤ max 1 p.psiT := le_max_right 1 p.psiT
    have hMaxPos : 0 < max 1 p.psiT := lt_of_lt_of_le zero_lt_one (le_max_left 1 p.psiT)
    have hEta := p.eta1_pos
    calc p.c0 * psi ≤ p.c0 * p.psiT := mul_le_mul_of_nonneg_left hpsiT p.c0_pos.le
      _ = p.eta1 / (8 * max 1 p.psiT) * p.psiT := rfl
      _ ≤ p.eta1 / (8 * max 1 p.psiT) * max 1 p.psiT :=
          mul_le_mul_of_nonneg_left hMax (by positivity)
      _ = p.eta1 / 8 := by field_simp [hMaxPos.ne']
  have hLo : -(p.eta1 / 4) * Real.log n ≤ (-(p.eta1 / 4) + p.c0 * psi) * Real.log n := by
    have : 0 ≤ p.c0 * psi := mul_nonneg p.c0_pos.le hpsi0
    nlinarith
  have hHi : (-(p.eta1 / 4) + p.c0 * psi) * Real.log n ≤ -(p.eta1 / 8) * Real.log n := by
    nlinarith
  have hNeg : -(p.eta1 / 8) * Real.log n ≤ 0 := by
    have := p.eta1_pos; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos hn0]; unfold eClock
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [Real.rpow_def_of_pos hn0]; unfold eClock
    exact Real.exp_le_exp.mpr (by linarith)
  · unfold eClock
    exact (Real.exp_le_exp.mpr (le_trans hHi hNeg)).trans (by simp)

/-- Exact power-clock formula `(eClock p n psi) ^ P = exp(P * (-η₁/4 + c₀ psi) * ln n)`. -/
lemma eClock_rpow (p : ScheduleBase) (n psi P : ℝ) :
    (eClock p n psi) ^ P = Real.exp (P * (-(p.eta1 / 4) + p.c0 * psi) * Real.log n) := by
  unfold eClock
  rw [← Real.exp_mul]
  congr 1; ring

/-- Exact derivative of `(eClock p n (Ψ t)) ^ P`. -/
theorem hasDerivAt_eClock_rpow (p : ScheduleBase) (n P : ℝ) {Ψ : ℝ → ℝ} {t Ψ' : ℝ}
    (hΨ : HasDerivAt Ψ Ψ' t) :
    HasDerivAt (fun s => (eClock p n (Ψ s)) ^ P)
      (P * p.c0 * Ψ' * Real.log n * (eClock p n (Ψ t)) ^ P) t := by
  have hEq : (fun s => (eClock p n (Ψ s)) ^ P) =
      fun s => Real.exp (P * (-(p.eta1 / 4) + p.c0 * Ψ s) * Real.log n) := by
    funext s; exact eClock_rpow p n (Ψ s) P
  rw [hEq]
  have hInner : HasDerivAt (fun s => P * (-(p.eta1 / 4) + p.c0 * Ψ s) * Real.log n)
      (P * p.c0 * Ψ' * Real.log n) t := by
    have h1 : HasDerivAt (fun s => -(p.eta1 / 4) + p.c0 * Ψ s) (p.c0 * Ψ') t :=
      (hΨ.const_mul p.c0).const_add (-(p.eta1 / 4))
    have h2 : HasDerivAt (fun s => P * (-(p.eta1 / 4) + p.c0 * Ψ s)) (P * (p.c0 * Ψ')) t :=
      h1.const_mul P
    have h3 := h2.mul_const (Real.log n)
    convert h3 using 1; ring
  have hExp := hInner.exp
  convert hExp using 1
  rw [← eClock_rpow]; ring

/-- **Exact `1 / ln n` Cumulative Integral Cancellation (Section 7.2 `wh_rho_k`)**:
    For any `P > 0`, `1 < n`, and monotone grid `0 = s_0 ≤ s_1 ≤ ... ≤ s_k` where
    `(Ψ(s_{i+1}) - Ψ(s_i)) ≥ (s_{i+1} - s_i)` (reflecting `Ψ' ≥ 1`), the discrete Riemann sum
    obeys `∑_{i < k} (s_{i+1} - s_i) * e(s_i)^P ≤ e(s_k)^P / (P * c₀ * ln n)`!
    (Even stronger than the continuous integral, with zero discretization gap!) -/
theorem eClock_discrete_integral_le (p : ScheduleBase) {n P : ℝ} (hn : 1 < n) (hP : 0 < P)
    (k : ℕ) (s Ψ : ℕ → ℝ)
    (_hsMono : ∀ i < k, s i ≤ s (i + 1))
    (hΨSlope : ∀ i < k, s (i + 1) - s i ≤ Ψ (i + 1) - Ψ i) :
    ∑ i ∈ Finset.range k, (s (i + 1) - s i) * (eClock p n (Ψ i)) ^ P ≤
      (eClock p n (Ψ k)) ^ P / (P * p.c0 * Real.log n) := by
  have hLog : 0 < Real.log n := Real.log_pos hn
  have hDenPos : 0 < P * p.c0 * Real.log n := by have := p.c0_pos; positivity
  -- Use `e^x * (y - x) ≤ e^y - e^x` (from `1 + (y - x) ≤ exp(y - x)`)
  have hStep : ∀ i < k,
      (s (i + 1) - s i) * (eClock p n (Ψ i)) ^ P ≤
        ((eClock p n (Ψ (i + 1))) ^ P - (eClock p n (Ψ i)) ^ P) / (P * p.c0 * Real.log n) := by
    intro i hi
    rw [le_div_iff₀ hDenPos]
    set a := P * (-(p.eta1 / 4) + p.c0 * Ψ i) * Real.log n
    set b := P * (-(p.eta1 / 4) + p.c0 * Ψ (i + 1)) * Real.log n
    have hDiff : (s (i + 1) - s i) * (P * p.c0 * Real.log n) ≤ b - a := by
      have hEq : b - a = (Ψ (i + 1) - Ψ i) * (P * p.c0 * Real.log n) := by dsimp only [a, b]; ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_right (hΨSlope i hi) hDenPos.le
    have hExpIneq : 1 + (b - a) ≤ Real.exp (b - a) := by
      linarith [Real.add_one_le_exp (b - a)]
    have hExpA : 0 < Real.exp a := Real.exp_pos a
    have hProd : (b - a) * Real.exp a ≤ Real.exp b - Real.exp a := by
      have hMul := mul_le_mul_of_nonneg_right hExpIneq hExpA.le
      have hAdd : Real.exp (b - a) * Real.exp a = Real.exp b := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    rw [eClock_rpow, eClock_rpow]
    calc (s (i + 1) - s i) * Real.exp a * (P * p.c0 * Real.log n)
        = ((s (i + 1) - s i) * (P * p.c0 * Real.log n)) * Real.exp a := by ring
      _ ≤ (b - a) * Real.exp a := mul_le_mul_of_nonneg_right hDiff hExpA.le
      _ ≤ Real.exp b - Real.exp a := hProd
  calc ∑ i ∈ Finset.range k, (s (i + 1) - s i) * (eClock p n (Ψ i)) ^ P
      ≤ ∑ i ∈ Finset.range k,
          (((eClock p n (Ψ (i + 1))) ^ P / (P * p.c0 * Real.log n)) -
           ((eClock p n (Ψ i)) ^ P / (P * p.c0 * Real.log n))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← sub_div]
        exact hStep i (Finset.mem_range.mp hi)
    _ = (eClock p n (Ψ k)) ^ P / (P * p.c0 * Real.log n) -
        (eClock p n (Ψ 0)) ^ P / (P * p.c0 * Real.log n) :=
        Finset.sum_range_sub (fun i => (eClock p n (Ψ i)) ^ P / (P * p.c0 * Real.log n)) k
    _ ≤ (eClock p n (Ψ k)) ^ P / (P * p.c0 * Real.log n) := by
        have hNN : 0 ≤ (eClock p n (Ψ 0)) ^ P / (P * p.c0 * Real.log n) :=
          div_nonneg (Real.rpow_nonneg (eClock_pos p n (Ψ 0)).le P) hDenPos.le
        linarith

/-! ### 2. Bounded Local Turn-On Amplifier `ϑ` and Lemma 5.2 (Exact Two-Regime Dichotomy) -/

/-- Bounded local turn-on amplifier `ϑ(t) = exp(K₁ ln n · min(x, 1/ln n)) ∈ [1, e^{K₁}]`. -/
noncomputable def localAmp (K1 ln_n x : ℝ) : ℝ :=
  Real.exp (K1 * ln_n * min x (1 / ln_n))

lemma localAmp_bounds {K1 ln_n x : ℝ} (hK : 0 ≤ K1) (hln : 0 < ln_n) (hx : 0 ≤ x) :
    1 ≤ localAmp K1 ln_n x ∧ localAmp K1 ln_n x ≤ Real.exp K1 := by
  unfold localAmp
  constructor
  · have hMin : 0 ≤ min x (1 / ln_n) := le_min hx (by positivity)
    exact Real.one_le_exp (by positivity)
  · apply Real.exp_le_exp.mpr
    have hMin : min x (1 / ln_n) ≤ 1 / ln_n := min_le_right _ _
    calc K1 * ln_n * min x (1 / ln_n)
        ≤ K1 * ln_n * (1 / ln_n) := mul_le_mul_of_nonneg_left hMin (by positivity)
      _ = K1 := by field_simp [hln.ne']

lemma localAmp_pos (K1 ln_n x : ℝ) : 0 < localAmp K1 ln_n x := Real.exp_pos _

/-- Useful product bound for `Trend.lean`: `x * localAmp K1 ln_n x * (1 + 1/x) ≤ 2 e^{K₁} max 1 x`. -/
lemma localAmp_mul_one_add_inv_le {K1 ln_n x : ℝ} (hK : 0 ≤ K1) (hln : 0 < ln_n) (hx : 0 < x) :
    x * localAmp K1 ln_n x * (1 + 1 / x) ≤ 2 * Real.exp K1 * max 1 x := by
  have hEq : x * localAmp K1 ln_n x * (1 + 1 / x) = localAmp K1 ln_n x * (x + 1) := by
    field_simp [hx.ne']
  rw [hEq]
  have hAmp := (localAmp_bounds hK hln hx.le).2
  have hx1 : x + 1 ≤ 2 * max 1 x := by
    have h1 : 1 ≤ max 1 x := le_max_left 1 x
    have h2 : x ≤ max 1 x := le_max_right 1 x
    linarith
  have hExpPos : 0 < Real.exp K1 := Real.exp_pos K1
  calc localAmp K1 ln_n x * (x + 1)
      ≤ Real.exp K1 * (x + 1) := mul_le_mul_of_nonneg_right hAmp (by linarith)
    _ ≤ Real.exp K1 * (2 * max 1 x) := mul_le_mul_of_nonneg_left hx1 hExpPos.le
    _ = 2 * Real.exp K1 * max 1 x := by ring

/-- **Lemma 5.2(i) (Small-Turn-On Regime)**:
    If any active turn-on factor `i₀ ∈ S` has `x i₀ < 1 / ln_n` with growth rate
    `x' i₀ ≥ min p.uMin (0.005 * p.epsDir)` and all other active factors have `x' i ≥ 0`,
    then the total log-derivative `Θ'_V / Θ_V` is at least
    `20 * M_fac * (maxPsiDeriv + uMax + Cdir) * ln_n`! -/
theorem two_regime_small {p : ScheduleBase} (q : p.DEMParams) {ι : Type*}
    (S : Finset ι) (x x' : ι → ℝ) {ln_n : ℝ} (hln : 0 < ln_n)
    (hx'_nn : ∀ i ∈ S, x i < 1 / ln_n → 0 ≤ x' i)
    (hExists : ∃ i₀ ∈ S, x i₀ < 1 / ln_n ∧ min p.uMin (0.005 * p.epsDir) ≤ x' i₀) :
    20 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) * ln_n ≤
      ∑ i ∈ S, if x i < 1 / ln_n then q.K1 * ln_n * x' i else 0 := by
  rcases hExists with ⟨i₀, hi₀S, hLt, hSlope⟩
  have hMinPos : 0 < min p.uMin (0.005 * p.epsDir) :=
    lt_min p.huMin_pos (by linarith [p.hepsDir_pos])
  have hK1Pos := q.K1_pos
  have hSingle : q.K1 * ln_n * x' i₀ ≤
      ∑ i ∈ S, if x i < 1 / ln_n then q.K1 * ln_n * x' i else 0 := by
    have hTerm : (if x i₀ < 1 / ln_n then q.K1 * ln_n * x' i₀ else 0) = q.K1 * ln_n * x' i₀ := by
      simp only [hLt, ↓reduceIte]
    rw [← hTerm]
    apply Finset.single_le_sum (f := fun i => if x i < 1 / ln_n then q.K1 * ln_n * x' i else 0)
    · intro i hi
      split_ifs with h
      · exact mul_nonneg (mul_nonneg hK1Pos.le hln.le) (hx'_nn i hi h)
      · exact le_rfl
    · exact hi₀S
  have hCancel : q.K1 * ln_n * min p.uMin (0.005 * p.epsDir) =
      20 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) * ln_n := by
    unfold ScheduleBase.DEMParams.K1
    field_simp [hMinPos.ne']
  calc 20 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) * ln_n
      = q.K1 * ln_n * min p.uMin (0.005 * p.epsDir) := hCancel.symm
    _ ≤ q.K1 * ln_n * x' i₀ := mul_le_mul_of_nonneg_left hSlope (mul_nonneg hK1Pos.le hln.le)
    _ ≤ ∑ i ∈ S, if x i < 1 / ln_n then q.K1 * ln_n * x' i else 0 := hSingle

/-- **Lemma 5.2(ii) (Bulk Regime)**:
    When EVERY turn-on factor `i ∈ S` (`S.card ≤ Mfac`) satisfies `1 / L^2 ≤ x i` (where
    `ln_n = L^2 ≥ 1`), the critical-window error function `g_V(t)` satisfies
    `g_V(t) * L^Mfac ≤ exp(K2 * T) * (2 * exp K1)^Mfac * f_V(t)`! -/
theorem two_regime_bulk {p : ScheduleBase} (q : p.DEMParams) {ι : Type*}
    (S : Finset ι) (hCard : S.card ≤ q.Mfac) (x : ι → ℝ)
    {L t cV ψV φV : ℝ} (hL : 1 ≤ L) (ht : t ≤ p.T)
    (hcV : 0 ≤ cV) (hψ0 : 0 ≤ ψV) (hψφ : ψV ≤ φV)
    (hBulk : ∀ i ∈ S, 1 / L ^ 2 ≤ x i) :
    let gV := cV * ψV * (1 / L ^ (3 * q.Mfac)) * Real.exp (q.K2 * t) *
      ∏ i ∈ S, localAmp q.K1 (L ^ 2) (x i) * (1 + 1 / x i)
    gV * L ^ q.Mfac ≤ Real.exp (q.K2 * p.T) * (2 * Real.exp q.K1) ^ q.Mfac * (cV * φV) := by
  intro gV
  have hLpos : 0 < L := by linarith
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hL2pos : 0 < L ^ 2 := by positivity
  have hK1pos := q.K1_pos
  have hK2pos : 0 < q.K2 := by
    unfold ScheduleBase.DEMParams.K2
    have h1 := q.Mfac_pos
    have h2 : 0 < p.uMax := lt_of_lt_of_le zero_lt_one p.huMax_ge1
    have h3 := p.Cdir_pos
    have h4 := q.Cstate_pos
    positivity
  have hFactorLe : ∀ i ∈ S,
      localAmp q.K1 (L ^ 2) (x i) * (1 + 1 / x i) ≤ 2 * Real.exp q.K1 * L ^ 2 := by
    intro i hi
    have hxPos : 0 < x i := lt_of_lt_of_le (by positivity) (hBulk i hi)
    have hAmp := (localAmp_bounds hK1pos.le hL2pos hxPos.le).2
    have hInv : 1 / x i ≤ L ^ 2 := by
      have h1 := hBulk i hi
      rw [div_le_iff₀ hL2pos] at h1
      rw [div_le_iff₀ hxPos]
      linarith
    have hSum : 1 + 1 / x i ≤ 2 * L ^ 2 := by linarith
    have hExpPos : 0 < Real.exp q.K1 := Real.exp_pos _
    calc localAmp q.K1 (L ^ 2) (x i) * (1 + 1 / x i)
        ≤ Real.exp q.K1 * (1 + 1 / x i) := mul_le_mul_of_nonneg_right hAmp (by positivity)
      _ ≤ Real.exp q.K1 * (2 * L ^ 2) := mul_le_mul_of_nonneg_left hSum hExpPos.le
      _ = 2 * Real.exp q.K1 * L ^ 2 := by ring
  have hProdLe :
      ∏ i ∈ S, localAmp q.K1 (L ^ 2) (x i) * (1 + 1 / x i) ≤
        (2 * Real.exp q.K1) ^ q.Mfac * L ^ (2 * q.Mfac) := by
    have h1 : ∏ i ∈ S, localAmp q.K1 (L ^ 2) (x i) * (1 + 1 / x i) ≤
        ∏ _i ∈ S, (2 * Real.exp q.K1 * L ^ 2) := by
      apply prod_le_prod_nonneg
      · intro i hi
        have hxPos : 0 < x i := lt_of_lt_of_le (by positivity) (hBulk i hi)
        exact mul_nonneg (localAmp_pos _ _ _).le (by positivity)
      · exact hFactorLe
    rw [Finset.prod_const] at h1
    have hBaseGe1 : 1 ≤ 2 * Real.exp q.K1 * L ^ 2 := by
      have hE : 1 ≤ Real.exp q.K1 := Real.one_le_exp hK1pos.le
      nlinarith
    have h2 : (2 * Real.exp q.K1 * L ^ 2) ^ S.card ≤ (2 * Real.exp q.K1 * L ^ 2) ^ q.Mfac :=
      pow_le_pow_right₀ hBaseGe1 hCard
    have h3 : (2 * Real.exp q.K1 * L ^ 2) ^ q.Mfac =
        (2 * Real.exp q.K1) ^ q.Mfac * L ^ (2 * q.Mfac) := by
      rw [mul_pow, ← pow_mul]
    linarith
  have hExpT : Real.exp (q.K2 * t) ≤ Real.exp (q.K2 * p.T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hK2pos.le)
  have hPowCancel : (1 / L ^ (3 * q.Mfac)) * L ^ (2 * q.Mfac) * L ^ q.Mfac = 1 := by
    have hAdd : L ^ (2 * q.Mfac) * L ^ q.Mfac = L ^ (3 * q.Mfac) := by
      rw [← pow_add]; congr 1; omega
    have hNe : L ^ (3 * q.Mfac) ≠ 0 := (pow_pos hLpos _).ne'
    calc (1 / L ^ (3 * q.Mfac)) * L ^ (2 * q.Mfac) * L ^ q.Mfac
        = (1 / L ^ (3 * q.Mfac)) * (L ^ (2 * q.Mfac) * L ^ q.Mfac) := by ring
      _ = (1 / L ^ (3 * q.Mfac)) * L ^ (3 * q.Mfac) := by rw [hAdd]
      _ = 1 := by field_simp [hNe]
  have hGmul :
      gV * L ^ q.Mfac =
        (cV * ψV) * Real.exp (q.K2 * t) *
          ((1 / L ^ (3 * q.Mfac)) * L ^ q.Mfac *
            ∏ i ∈ S, localAmp q.K1 (L ^ 2) (x i) * (1 + 1 / x i)) := by
    dsimp only [gV]; ring
  rw [hGmul]
  have hInnerLe :
      (1 / L ^ (3 * q.Mfac)) * L ^ q.Mfac *
          ∏ i ∈ S, localAmp q.K1 (L ^ 2) (x i) * (1 + 1 / x i) ≤
        (2 * Real.exp q.K1) ^ q.Mfac := by
    calc (1 / L ^ (3 * q.Mfac)) * L ^ q.Mfac *
            ∏ i ∈ S, localAmp q.K1 (L ^ 2) (x i) * (1 + 1 / x i)
        ≤ (1 / L ^ (3 * q.Mfac)) * L ^ q.Mfac *
            ((2 * Real.exp q.K1) ^ q.Mfac * L ^ (2 * q.Mfac)) :=
          mul_le_mul_of_nonneg_left hProdLe (by positivity)
      _ = (2 * Real.exp q.K1) ^ q.Mfac *
            ((1 / L ^ (3 * q.Mfac)) * L ^ (2 * q.Mfac) * L ^ q.Mfac) := by ring
      _ = (2 * Real.exp q.K1) ^ q.Mfac := by rw [hPowCancel, mul_one]
  have hStep1 :
      (cV * ψV) * Real.exp (q.K2 * t) ≤ (cV * φV) * Real.exp (q.K2 * p.T) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hψφ hcV
    · exact hExpT
    · exact (Real.exp_pos _).le
    · exact mul_nonneg hcV (le_trans hψ0 hψφ)
  have hProdNN : 0 ≤ (1 / L ^ (3 * q.Mfac)) * L ^ q.Mfac *
      ∏ i ∈ S, localAmp q.K1 (L ^ 2) (x i) * (1 + 1 / x i) := by
    apply mul_nonneg (by positivity)
    apply Finset.prod_nonneg
    intro i hi
    have hxPos : 0 < x i := lt_of_lt_of_le (by positivity) (hBulk i hi)
    exact mul_nonneg (localAmp_pos _ _ _).le (by positivity)
  calc (cV * ψV) * Real.exp (q.K2 * t) *
          ((1 / L ^ (3 * q.Mfac)) * L ^ q.Mfac *
            ∏ i ∈ S, localAmp q.K1 (L ^ 2) (x i) * (1 + 1 / x i))
      ≤ ((cV * φV) * Real.exp (q.K2 * p.T)) * (2 * Real.exp q.K1) ^ q.Mfac :=
        mul_le_mul hStep1 hInnerLe hProdNN (mul_nonneg (mul_nonneg hcV (le_trans hψ0 hψφ)) (Real.exp_pos _).le)
    _ = Real.exp (q.K2 * p.T) * (2 * Real.exp q.K1) ^ q.Mfac * (cV * φV) := by ring

/-! ### 3. Lemma 5.4: Activation Order, Unconditional Window Ratios & Exact Barrier Increment -/

/-- **Lemma 5.4(i) Tier-0 Early Activation**: since `g_{N_V}(t) ≤ L^{-15} g_V(t) ≤ g_V(t)`
    for `L ≥ 1`, whenever `g_V(t_k) ≤ L⁻¹`, also `g_{N_V}(t_k) ≤ L⁻¹` (`k_act(N_V) ≤ k_act(V)`). -/
theorem tier0_activates_earlier {gV L : ℝ} (hL : 1 ≤ L) (hgV0 : 0 ≤ gV) (hAct : gV ≤ 1 / L) :
    gV / L ^ 15 ≤ 1 / L := by
  have hPow : 1 ≤ L ^ 15 := one_le_pow₀ hL
  have h1 : gV / L ^ 15 ≤ gV := div_le_self hgV0 hPow
  exact le_trans h1 hAct

/-- **General Tier-0 `g_{N_V}` Inequality When Pinning Drops Terminal State-1 Factors (`tier0_g_le_of_drop_root_factors`)**:
    When the terminal open vertex `z_{M_stk}` of `V ∈ E_stk` carries state-1 Band-1 labels
    `m ∈ S_drop`, pinning `z_{M_stk}` into a root in `N_V` drops its `≥ 1` turn-on factors
    `dropProd = ∏_{m ∈ S_drop} ϑ(β_m)(1 + 1/β_m) ≥ 1` in addition to multiplying `c_{N_V} = L^{-15} c_V`,
    so `g_{N_V}(t) = (L^{-15} g_V(t)) / dropProd ≤ L^{-15} g_V(t)` (with equality iff `S_drop = ∅`),
    and `g_V(t) ≤ L⁻¹` still implies `g_{N_V}(t) ≤ L⁻¹`. -/
theorem tier0_g_le_of_drop_root_factors {gNV gV dropProd L : ℝ}
    (hL : 1 ≤ L) (hgV0 : 0 ≤ gV) (hDrop : 1 ≤ dropProd)
    (hRel : gNV = (gV / L ^ 15) / dropProd) :
    gNV ≤ gV / L ^ 15 ∧ (gV ≤ 1 / L → gNV ≤ 1 / L) := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hQuoNN : 0 ≤ gV / L ^ 15 := div_nonneg hgV0 (pow_pos hLpos 15).le
  have hLe : gNV ≤ gV / L ^ 15 := by
    rw [hRel]
    exact div_le_self hQuoNN hDrop
  exact ⟨hLe, fun hAct => le_trans hLe (tier0_activates_earlier hL hgV0 hAct)⟩

/-- **Lemma 5.4(ii) Unconditional Reference-to-Window Ratio (Eqs. (164)–(165))**:
    Given placed-vertex factors `ρ_j(t') ≤ ρ_j(t) ≤ ρ_max`, Band-1 state-1 factors `β_m(t')`,
    `β_m(t) ≤ 1`, and monotonically decreasing open-vertex survival ratio `q_ratio ≤ 1`,
    BOTH `v_ref(t) / (g_V(t') * v_ref(t'))` AND (cancelling any placed vertex `j₀`!)
    `v_ref(t) / (ρ_{j₀}(t) * g_V(t') * v_ref(t'))` are bounded unconditionally by
    `L^{3 M_fac} * (max 1 ρ_max)^|E| / ψ_V(t')` (with zero dependence on `1/ρ_j` or `1/β_m`)! -/
theorem uncond_window_ratio {p : ScheduleBase} (q : p.DEMParams)
    {ιE ιB : Type*} (SE : Finset ιE) (SB : Finset ιB)
    (ρ' ρ : ιE → ℝ) (β' β : ιB → ℝ) {qRatio cV ψV L t' ln_n : ℝ}
    (hL : 0 < L) (hln : 0 < ln_n) (hcV : 1 ≤ cV) (hψ : 0 < ψV) (ht' : 0 ≤ t')
    (hq0 : 0 ≤ qRatio) (hq1 : qRatio ≤ 1)
    (hρ'Pos : ∀ j ∈ SE, 0 < ρ' j) (hρPos : ∀ j ∈ SE, 0 < ρ j)
    (hρMax : ∀ j ∈ SE, ρ j ≤ p.rhoMax)
    (hβ'Pos : ∀ m ∈ SB, 0 < β' m) (hβ0 : ∀ m ∈ SB, 0 ≤ β m) (hβ1 : ∀ m ∈ SB, β m ≤ 1) :
    let gV' := cV * ψV * (1 / L ^ (3 * q.Mfac)) * Real.exp (q.K2 * t') *
      (∏ j ∈ SE, localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j)) *
      (∏ m ∈ SB, localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m))
    let ratio := qRatio * (∏ j ∈ SE, ρ j / ρ' j) * (∏ m ∈ SB, β m / β' m)
    ratio / gV' ≤ L ^ (3 * q.Mfac) * (max 1 p.rhoMax) ^ SE.card / ψV ∧
    ∀ j₀ ∈ SE,
      (ratio / ρ j₀) / gV' ≤ L ^ (3 * q.Mfac) * (max 1 p.rhoMax) ^ SE.card / ψV := by
  intro gV' ratio
  have hK1 := q.K1_pos
  have hK2 : 0 < q.K2 := by
    unfold ScheduleBase.DEMParams.K2
    have h1 := q.Mfac_pos
    have h2 : 0 < p.uMax := lt_of_lt_of_le zero_lt_one p.huMax_ge1
    have h3 := p.Cdir_pos
    have h4 := q.Cstate_pos
    positivity
  have hExpGe1 : 1 ≤ Real.exp (q.K2 * t') := Real.one_le_exp (mul_nonneg hK2.le ht')
  have hGpre : cV * ψV * (1 / L ^ (3 * q.Mfac)) * Real.exp (q.K2 * t') ≥ ψV / L ^ (3 * q.Mfac) := by
    have h1 : 1 ≤ cV * Real.exp (q.K2 * t') := by nlinarith
    have h2 : 0 < ψV / L ^ (3 * q.Mfac) := by positivity
    calc cV * ψV * (1 / L ^ (3 * q.Mfac)) * Real.exp (q.K2 * t')
        = (cV * Real.exp (q.K2 * t')) * (ψV / L ^ (3 * q.Mfac)) := by ring
      _ ≥ 1 * (ψV / L ^ (3 * q.Mfac)) := mul_le_mul_of_nonneg_right h1 h2.le
      _ = ψV / L ^ (3 * q.Mfac) := one_mul _
  -- Key per-factor bounds:
  -- For placed `j`: `(ρ j / ρ' j) / (ϑ(ρ' j) * (1 + 1/ρ' j)) = ρ j / (ϑ(ρ' j) * (ρ' j + 1)) ≤ max 1 rhoMax`
  -- For Band-1 `m`: `(β m / β' m) / (ϑ(β' m) * (1 + 1/β' m)) = β m / (ϑ(β' m) * (β' m + 1)) ≤ 1`
  have hTermE : ∀ j ∈ SE,
      (ρ j / ρ' j) / (localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j)) ≤ max 1 p.rhoMax := by
    intro j hj
    have h1 := hρ'Pos j hj
    have hAmp := (localAmp_bounds hK1.le hln h1.le).1
    have hDenEq : ρ' j * (localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j)) =
        localAmp q.K1 ln_n (ρ' j) * (ρ' j + 1) := by field_simp [h1.ne']
    have hDenGe1 : 1 ≤ localAmp q.K1 ln_n (ρ' j) * (ρ' j + 1) := by nlinarith
    rw [div_div, hDenEq]
    calc ρ j / (localAmp q.K1 ln_n (ρ' j) * (ρ' j + 1))
        ≤ ρ j / 1 := div_le_div_of_nonneg_left (hρPos j hj).le zero_lt_one hDenGe1
      _ = ρ j := div_one _
      _ ≤ p.rhoMax := hρMax j hj
      _ ≤ max 1 p.rhoMax := le_max_right 1 p.rhoMax
  have hTermE_cancel : ∀ j ∈ SE,
      ((ρ j / ρ' j) / ρ j) / (localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j)) ≤ max 1 p.rhoMax := by
    intro j hj
    have h1 := hρ'Pos j hj
    have h2 := hρPos j hj
    have hAmp := (localAmp_bounds hK1.le hln h1.le).1
    have hEq : ((ρ j / ρ' j) / ρ j) / (localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j)) =
        1 / (localAmp q.K1 ln_n (ρ' j) * (ρ' j + 1)) := by
      field_simp [h1.ne', h2.ne']
    rw [hEq]
    have hDenGe1 : 1 ≤ localAmp q.K1 ln_n (ρ' j) * (ρ' j + 1) := by nlinarith
    calc 1 / (localAmp q.K1 ln_n (ρ' j) * (ρ' j + 1))
        ≤ 1 / 1 := div_le_div_of_nonneg_left zero_le_one zero_lt_one hDenGe1
      _ = 1 := div_one _
      _ ≤ max 1 p.rhoMax := le_max_left 1 p.rhoMax
  have hTermB : ∀ m ∈ SB,
      (β m / β' m) / (localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m)) ≤ 1 := by
    intro m hm
    have h1 := hβ'Pos m hm
    have hAmp := (localAmp_bounds hK1.le hln h1.le).1
    have hDenEq : β' m * (localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m)) =
        localAmp q.K1 ln_n (β' m) * (β' m + 1) := by field_simp [h1.ne']
    have hDenGe1 : 1 ≤ localAmp q.K1 ln_n (β' m) * (β' m + 1) := by nlinarith
    rw [div_div, hDenEq]
    calc β m / (localAmp q.K1 ln_n (β' m) * (β' m + 1))
        ≤ β m / 1 := div_le_div_of_nonneg_left (hβ0 m hm) zero_lt_one hDenGe1
      _ = β m := div_one _
      _ ≤ 1 := hβ1 m hm
  have hProdBPos : 0 < ∏ m ∈ SB, localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m) :=
    Finset.prod_pos fun m hm => mul_pos (localAmp_pos _ _ _) (by have := hβ'Pos m hm; positivity)
  have hProdEPos : 0 < ∏ j ∈ SE, localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j) :=
    Finset.prod_pos fun j hj => mul_pos (localAmp_pos _ _ _) (by have := hρ'Pos j hj; positivity)
  have hProdBLe :
      (∏ m ∈ SB, β m / β' m) / (∏ m ∈ SB, localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m)) ≤ 1 := by
    rw [← Finset.prod_div_distrib]
    calc ∏ m ∈ SB, (β m / β' m) / (localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m))
        ≤ ∏ _m ∈ SB, (1 : ℝ) := by
          apply prod_le_prod_nonneg
          · intro m hm
            exact div_nonneg (div_nonneg (hβ0 m hm) (hβ'Pos m hm).le)
              (mul_pos (localAmp_pos _ _ _) (by have := hβ'Pos m hm; positivity)).le
          · exact hTermB
      _ = 1 := Finset.prod_const_one
  have hProdELe :
      (∏ j ∈ SE, ρ j / ρ' j) / (∏ j ∈ SE, localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j)) ≤
        (max 1 p.rhoMax) ^ SE.card := by
    rw [← Finset.prod_div_distrib]
    calc ∏ j ∈ SE, (ρ j / ρ' j) / (localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j))
        ≤ ∏ _j ∈ SE, max 1 p.rhoMax := by
          apply prod_le_prod_nonneg
          · intro j hj
            exact div_nonneg (div_nonneg (hρPos j hj).le (hρ'Pos j hj).le)
              (mul_pos (localAmp_pos _ _ _) (by have := hρ'Pos j hj; positivity)).le
          · exact hTermE
      _ = (max 1 p.rhoMax) ^ SE.card := Finset.prod_const _
  have hPrePos : 0 < cV * ψV * (1 / L ^ (3 * q.Mfac)) * Real.exp (q.K2 * t') := by
    have : 0 < cV := by linarith
    have : 0 < Real.exp (q.K2 * t') := Real.exp_pos _
    positivity
  have hGpreInv : 1 / (cV * ψV * (1 / L ^ (3 * q.Mfac)) * Real.exp (q.K2 * t')) ≤
      L ^ (3 * q.Mfac) / ψV := by
    have hEq : L ^ (3 * q.Mfac) / ψV = 1 / (ψV / L ^ (3 * q.Mfac)) := by
      field_simp [hψ.ne', (pow_pos hL _).ne']
    rw [hEq]
    exact one_div_le_one_div_of_le (by positivity) hGpre
  have hMain1 : ratio / gV' ≤ L ^ (3 * q.Mfac) * (max 1 p.rhoMax) ^ SE.card / ψV := by
    have hRewrite : ratio / gV' =
        (1 / (cV * ψV * (1 / L ^ (3 * q.Mfac)) * Real.exp (q.K2 * t'))) *
        (qRatio *
          ((∏ j ∈ SE, ρ j / ρ' j) / (∏ j ∈ SE, localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j))) *
          ((∏ m ∈ SB, β m / β' m) / (∏ m ∈ SB, localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m)))) := by
      dsimp only [ratio, gV']
      field_simp [hPrePos.ne', hProdEPos.ne', hProdBPos.ne']
    rw [hRewrite]
    have hMidLe :
        qRatio *
          ((∏ j ∈ SE, ρ j / ρ' j) / (∏ j ∈ SE, localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j))) *
          ((∏ m ∈ SB, β m / β' m) / (∏ m ∈ SB, localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m))) ≤
        (max 1 p.rhoMax) ^ SE.card := by
      have hENN : 0 ≤ (∏ j ∈ SE, ρ j / ρ' j) / (∏ j ∈ SE, localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j)) :=
        div_nonneg (Finset.prod_nonneg fun j hj => div_nonneg (hρPos j hj).le (hρ'Pos j hj).le) hProdEPos.le
      have hBNN : 0 ≤ (∏ m ∈ SB, β m / β' m) / (∏ m ∈ SB, localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m)) :=
        div_nonneg (Finset.prod_nonneg fun m hm => div_nonneg (hβ0 m hm) (hβ'Pos m hm).le) hProdBPos.le
      calc qRatio *
            ((∏ j ∈ SE, ρ j / ρ' j) / (∏ j ∈ SE, localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j))) *
            ((∏ m ∈ SB, β m / β' m) / (∏ m ∈ SB, localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m)))
          ≤ 1 * (max 1 p.rhoMax) ^ SE.card * 1 := by
            apply mul_le_mul _ hProdBLe hBNN (by positivity)
            exact mul_le_mul hq1 hProdELe hENN zero_le_one
        _ = (max 1 p.rhoMax) ^ SE.card := by ring
    calc (1 / (cV * ψV * (1 / L ^ (3 * q.Mfac)) * Real.exp (q.K2 * t'))) *
          (qRatio *
            ((∏ j ∈ SE, ρ j / ρ' j) / (∏ j ∈ SE, localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j))) *
            ((∏ m ∈ SB, β m / β' m) / (∏ m ∈ SB, localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m))))
        ≤ (L ^ (3 * q.Mfac) / ψV) * (max 1 p.rhoMax) ^ SE.card := by
          apply mul_le_mul hGpreInv hMidLe _ (by positivity)
          exact mul_nonneg (mul_nonneg hq0
            (div_nonneg (Finset.prod_nonneg fun j hj => div_nonneg (hρPos j hj).le (hρ'Pos j hj).le) hProdEPos.le))
            (div_nonneg (Finset.prod_nonneg fun m hm => div_nonneg (hβ0 m hm) (hβ'Pos m hm).le) hProdBPos.le)
      _ = L ^ (3 * q.Mfac) * (max 1 p.rhoMax) ^ SE.card / ψV := by ring
  refine ⟨hMain1, ?_⟩
  intro j₀ hj₀
  classical
  have hρj₀Pos : 0 < ρ j₀ := hρPos j₀ hj₀
  have hProdECancel :
      ((∏ j ∈ SE, ρ j / ρ' j) / ρ j₀) /
        (∏ j ∈ SE, localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j)) ≤
      (max 1 p.rhoMax) ^ SE.card := by
    have hSplitNum : (∏ j ∈ SE, ρ j / ρ' j) / ρ j₀ =
        ∏ j ∈ SE, if j = j₀ then (ρ j / ρ' j) / ρ j else ρ j / ρ' j := by
      rw [← Finset.mul_prod_erase SE _ hj₀, ← Finset.mul_prod_erase SE _ hj₀]
      simp only [↓reduceIte]
      have hRest : ∏ x ∈ SE.erase j₀, (if x = j₀ then (ρ x / ρ' x) / ρ x else ρ x / ρ' x) =
          ∏ x ∈ SE.erase j₀, (ρ x / ρ' x) :=
        Finset.prod_congr rfl fun x hx => by simp only [Finset.ne_of_mem_erase hx, ↓reduceIte]
      rw [hRest]; ring
    rw [hSplitNum, ← Finset.prod_div_distrib]
    calc ∏ j ∈ SE, (if j = j₀ then (ρ j / ρ' j) / ρ j else ρ j / ρ' j) /
            (localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j))
        ≤ ∏ _j ∈ SE, max 1 p.rhoMax := by
          apply prod_le_prod_nonneg
          · intro j hj
            split_ifs
            · exact div_nonneg (div_nonneg (div_nonneg (hρPos j hj).le (hρ'Pos j hj).le) (hρPos j hj).le)
                (mul_pos (localAmp_pos _ _ _) (by have := hρ'Pos j hj; positivity)).le
            · exact div_nonneg (div_nonneg (hρPos j hj).le (hρ'Pos j hj).le)
                (mul_pos (localAmp_pos _ _ _) (by have := hρ'Pos j hj; positivity)).le
          · intro j hj
            split_ifs
            · exact hTermE_cancel j hj
            · exact hTermE j hj
      _ = (max 1 p.rhoMax) ^ SE.card := Finset.prod_const _
  have hRewrite2 : (ratio / ρ j₀) / gV' =
      (1 / (cV * ψV * (1 / L ^ (3 * q.Mfac)) * Real.exp (q.K2 * t'))) *
      (qRatio *
        (((∏ j ∈ SE, ρ j / ρ' j) / ρ j₀) / (∏ j ∈ SE, localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j))) *
        ((∏ m ∈ SB, β m / β' m) / (∏ m ∈ SB, localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m)))) := by
    dsimp only [ratio, gV']
    field_simp [hPrePos.ne', hProdEPos.ne', hProdBPos.ne', hρj₀Pos.ne']
  rw [hRewrite2]
  have hENN2 : 0 ≤ ((∏ j ∈ SE, ρ j / ρ' j) / ρ j₀) / (∏ j ∈ SE, localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j)) :=
    div_nonneg (div_nonneg (Finset.prod_nonneg fun j hj => div_nonneg (hρPos j hj).le (hρ'Pos j hj).le) hρj₀Pos.le)
      hProdEPos.le
  have hBNN : 0 ≤ (∏ m ∈ SB, β m / β' m) / (∏ m ∈ SB, localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m)) :=
    div_nonneg (Finset.prod_nonneg fun m hm => div_nonneg (hβ0 m hm) (hβ'Pos m hm).le) hProdBPos.le
  have hMidLe2 :
      qRatio *
        (((∏ j ∈ SE, ρ j / ρ' j) / ρ j₀) / (∏ j ∈ SE, localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j))) *
        ((∏ m ∈ SB, β m / β' m) / (∏ m ∈ SB, localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m))) ≤
      (max 1 p.rhoMax) ^ SE.card := by
    calc _ ≤ 1 * (max 1 p.rhoMax) ^ SE.card * 1 := by
          apply mul_le_mul _ hProdBLe hBNN (by positivity)
          exact mul_le_mul hq1 hProdECancel hENN2 zero_le_one
      _ = (max 1 p.rhoMax) ^ SE.card := by ring
  calc _ ≤ (L ^ (3 * q.Mfac) / ψV) * (max 1 p.rhoMax) ^ SE.card :=
        mul_le_mul hGpreInv hMidLe2 (mul_nonneg (mul_nonneg hq0 hENN2) hBNN) (by positivity)
    _ = L ^ (3 * q.Mfac) * (max 1 p.rhoMax) ^ SE.card / ψV := by ring

/-- **Lemma 5.2(ii) Subset & Band-1 Factor Window-Ratio Cancellation (`uncond_window_ratio_subset_and_band1`)**:
    Extends `uncond_window_ratio` to simultaneous cancellation of ANY subset `S₀ ⊆ SE` of placed-vertex
    turn-on factors `∏ j ∈ S₀, ρ j` AND ANY subset `B₀ ⊆ SB` of Band-1 state-1 promotion factors
    `∏ m ∈ B₀, β m` (`0 < β m` on `B₀`), required for Band-1 promotion inflows and 2-step bridge
    jump bounds in Theorem 8.3! -/
theorem uncond_window_ratio_subset_and_band1 {p : ScheduleBase} (q : p.DEMParams)
    {ιE ιB : Type*} [DecidableEq ιE] [DecidableEq ιB]
    (SE S₀ : Finset ιE) (SB B₀ : Finset ιB)
    (hS₀ : S₀ ⊆ SE) (hB₀ : B₀ ⊆ SB)
    (ρ' ρ : ιE → ℝ) (β' β : ιB → ℝ) {qRatio cV ψV L t' ln_n : ℝ}
    (hL : 0 < L) (hln : 0 < ln_n) (hcV : 1 ≤ cV) (hψ : 0 < ψV) (ht' : 0 ≤ t')
    (hq0 : 0 ≤ qRatio) (hq1 : qRatio ≤ 1)
    (hρ'Pos : ∀ j ∈ SE, 0 < ρ' j) (hρPos : ∀ j ∈ SE, 0 < ρ j)
    (hρMax : ∀ j ∈ SE, ρ j ≤ p.rhoMax)
    (hβ'Pos : ∀ m ∈ SB, 0 < β' m) (hβ0 : ∀ m ∈ SB, 0 ≤ β m) (hβ1 : ∀ m ∈ SB, β m ≤ 1)
    (hβPosB₀ : ∀ m ∈ B₀, 0 < β m) :
    let gV' := cV * ψV * (1 / L ^ (3 * q.Mfac)) * Real.exp (q.K2 * t') *
      (∏ j ∈ SE, localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j)) *
      (∏ m ∈ SB, localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m))
    let ratio := qRatio * (∏ j ∈ SE, ρ j / ρ' j) * (∏ m ∈ SB, β m / β' m)
    (ratio / ((∏ j ∈ S₀, ρ j) * (∏ m ∈ B₀, β m))) / gV' ≤
      L ^ (3 * q.Mfac) * (max 1 p.rhoMax) ^ SE.card / ψV := by
  intro gV' ratio
  have hK1 := q.K1_pos
  have hK2 : 0 < q.K2 := by
    unfold ScheduleBase.DEMParams.K2
    have h1 := q.Mfac_pos
    have h2 : 0 < p.uMax := lt_of_lt_of_le zero_lt_one p.huMax_ge1
    have h3 := p.Cdir_pos
    have h4 := q.Cstate_pos
    positivity
  have hExpGe1 : 1 ≤ Real.exp (q.K2 * t') := Real.one_le_exp (mul_nonneg hK2.le ht')
  have hGpre : cV * ψV * (1 / L ^ (3 * q.Mfac)) * Real.exp (q.K2 * t') ≥ ψV / L ^ (3 * q.Mfac) := by
    have h1 : 1 ≤ cV * Real.exp (q.K2 * t') := by nlinarith
    have h2 : 0 < ψV / L ^ (3 * q.Mfac) := by positivity
    calc cV * ψV * (1 / L ^ (3 * q.Mfac)) * Real.exp (q.K2 * t')
        = (cV * Real.exp (q.K2 * t')) * (ψV / L ^ (3 * q.Mfac)) := by ring
      _ ≥ 1 * (ψV / L ^ (3 * q.Mfac)) := mul_le_mul_of_nonneg_right h1 h2.le
      _ = ψV / L ^ (3 * q.Mfac) := one_mul _
  set ρEff : ιE → ℝ := fun j => if j ∈ S₀ then 1 else ρ j
  set βEff : ιB → ℝ := fun m => if m ∈ B₀ then 1 else β m
  have hProdS₀Pos : 0 < ∏ j ∈ S₀, ρ j := Finset.prod_pos fun j hj => hρPos j (hS₀ hj)
  have hProdB₀Pos : 0 < ∏ m ∈ B₀, β m := Finset.prod_pos fun m hm => hβPosB₀ m hm
  have hSplitE : (∏ j ∈ SE, ρ j / ρ' j) / (∏ j ∈ S₀, ρ j) = ∏ j ∈ SE, ρEff j / ρ' j := by
    have hPart : SE = S₀ ∪ (SE \ S₀) := (Finset.union_sdiff_of_subset hS₀).symm
    conv_lhs => rw [hPart, Finset.prod_union Finset.disjoint_sdiff]
    conv_rhs => rw [hPart, Finset.prod_union Finset.disjoint_sdiff]
    have hOn : (∏ j ∈ S₀, ρ j / ρ' j) / (∏ j ∈ S₀, ρ j) = ∏ j ∈ S₀, ρEff j / ρ' j := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      dsimp only [ρEff]
      rw [if_pos hj]
      have h1 := hρ'Pos j (hS₀ hj)
      have h2 := hρPos j (hS₀ hj)
      field_simp [h1.ne', h2.ne']
    have hOff : ∏ j ∈ SE \ S₀, ρ j / ρ' j = ∏ j ∈ SE \ S₀, ρEff j / ρ' j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      dsimp only [ρEff]
      rw [if_neg (Finset.mem_sdiff.mp hj).2]
    rw [mul_comm (∏ j ∈ S₀, ρ j / ρ' j), mul_div_assoc, ← hOn, hOff, mul_comm]
  have hSplitB : (∏ m ∈ SB, β m / β' m) / (∏ m ∈ B₀, β m) = ∏ m ∈ SB, βEff m / β' m := by
    have hPart : SB = B₀ ∪ (SB \ B₀) := (Finset.union_sdiff_of_subset hB₀).symm
    conv_lhs => rw [hPart, Finset.prod_union Finset.disjoint_sdiff]
    conv_rhs => rw [hPart, Finset.prod_union Finset.disjoint_sdiff]
    have hOn : (∏ m ∈ B₀, β m / β' m) / (∏ m ∈ B₀, β m) = ∏ m ∈ B₀, βEff m / β' m := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun m hm => ?_
      dsimp only [βEff]
      rw [if_pos hm]
      have h1 := hβ'Pos m (hB₀ hm)
      have h2 := hβPosB₀ m hm
      field_simp [h1.ne', h2.ne']
    have hOff : ∏ m ∈ SB \ B₀, β m / β' m = ∏ m ∈ SB \ B₀, βEff m / β' m := by
      refine Finset.prod_congr rfl fun m hm => ?_
      dsimp only [βEff]
      rw [if_neg (Finset.mem_sdiff.mp hm).2]
    rw [mul_comm (∏ m ∈ B₀, β m / β' m), mul_div_assoc, ← hOn, hOff, mul_comm]
  have hTermE' : ∀ j ∈ SE,
      (ρEff j / ρ' j) / (localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j)) ≤ max 1 p.rhoMax := by
    intro j hj
    have h1 := hρ'Pos j hj
    have hAmp := (localAmp_bounds hK1.le hln h1.le).1
    have hDenEq : ρ' j * (localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j)) =
        localAmp q.K1 ln_n (ρ' j) * (ρ' j + 1) := by field_simp [h1.ne']
    have hDenGe1 : 1 ≤ localAmp q.K1 ln_n (ρ' j) * (ρ' j + 1) := by nlinarith
    have hEff0 : 0 ≤ ρEff j := by dsimp only [ρEff]; split_ifs <;> [exact zero_le_one; exact (hρPos j hj).le]
    have hEffLe : ρEff j ≤ max 1 p.rhoMax := by
      dsimp only [ρEff]; split_ifs
      · exact le_max_left 1 p.rhoMax
      · exact le_trans (hρMax j hj) (le_max_right 1 p.rhoMax)
    rw [div_div, hDenEq]
    calc ρEff j / (localAmp q.K1 ln_n (ρ' j) * (ρ' j + 1))
        ≤ ρEff j / 1 := div_le_div_of_nonneg_left hEff0 zero_lt_one hDenGe1
      _ = ρEff j := div_one _
      _ ≤ max 1 p.rhoMax := hEffLe
  have hTermB' : ∀ m ∈ SB,
      (βEff m / β' m) / (localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m)) ≤ 1 := by
    intro m hm
    have h1 := hβ'Pos m hm
    have hAmp := (localAmp_bounds hK1.le hln h1.le).1
    have hDenEq : β' m * (localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m)) =
        localAmp q.K1 ln_n (β' m) * (β' m + 1) := by field_simp [h1.ne']
    have hDenGe1 : 1 ≤ localAmp q.K1 ln_n (β' m) * (β' m + 1) := by nlinarith
    have hEff0 : 0 ≤ βEff m := by dsimp only [βEff]; split_ifs <;> [exact zero_le_one; exact hβ0 m hm]
    have hEffLe : βEff m ≤ 1 := by dsimp only [βEff]; split_ifs <;> [exact le_rfl; exact hβ1 m hm]
    rw [div_div, hDenEq]
    calc βEff m / (localAmp q.K1 ln_n (β' m) * (β' m + 1))
        ≤ βEff m / 1 := div_le_div_of_nonneg_left hEff0 zero_lt_one hDenGe1
      _ = βEff m := div_one _
      _ ≤ 1 := hEffLe
  have hProdBPos : 0 < ∏ m ∈ SB, localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m) :=
    Finset.prod_pos fun m hm => mul_pos (localAmp_pos _ _ _) (by have := hβ'Pos m hm; positivity)
  have hProdEPos : 0 < ∏ j ∈ SE, localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j) :=
    Finset.prod_pos fun j hj => mul_pos (localAmp_pos _ _ _) (by have := hρ'Pos j hj; positivity)
  have hProdELe :
      (∏ j ∈ SE, ρEff j / ρ' j) / (∏ j ∈ SE, localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j)) ≤
        (max 1 p.rhoMax) ^ SE.card := by
    rw [← Finset.prod_div_distrib]
    calc ∏ j ∈ SE, (ρEff j / ρ' j) / (localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j))
        ≤ ∏ _j ∈ SE, max 1 p.rhoMax := by
          apply prod_le_prod_nonneg
          · intro j hj
            have hEff0 : 0 ≤ ρEff j := by dsimp only [ρEff]; split_ifs <;> [exact zero_le_one; exact (hρPos j hj).le]
            exact div_nonneg (div_nonneg hEff0 (hρ'Pos j hj).le)
              (mul_pos (localAmp_pos _ _ _) (by have := hρ'Pos j hj; positivity)).le
          · exact hTermE'
      _ = (max 1 p.rhoMax) ^ SE.card := Finset.prod_const _
  have hProdBLe :
      (∏ m ∈ SB, βEff m / β' m) / (∏ m ∈ SB, localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m)) ≤ 1 := by
    rw [← Finset.prod_div_distrib]
    calc ∏ m ∈ SB, (βEff m / β' m) / (localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m))
        ≤ ∏ _m ∈ SB, (1 : ℝ) := by
          apply prod_le_prod_nonneg
          · intro m hm
            have hEff0 : 0 ≤ βEff m := by dsimp only [βEff]; split_ifs <;> [exact zero_le_one; exact hβ0 m hm]
            exact div_nonneg (div_nonneg hEff0 (hβ'Pos m hm).le)
              (mul_pos (localAmp_pos _ _ _) (by have := hβ'Pos m hm; positivity)).le
          · exact hTermB'
      _ = 1 := Finset.prod_const_one
  have hPrePos : 0 < cV * ψV * (1 / L ^ (3 * q.Mfac)) * Real.exp (q.K2 * t') := by
    have : 0 < cV := by linarith
    have : 0 < Real.exp (q.K2 * t') := Real.exp_pos _
    positivity
  have hGpreInv : 1 / (cV * ψV * (1 / L ^ (3 * q.Mfac)) * Real.exp (q.K2 * t')) ≤
      L ^ (3 * q.Mfac) / ψV := by
    have hEq : L ^ (3 * q.Mfac) / ψV = 1 / (ψV / L ^ (3 * q.Mfac)) := by
      field_simp [hψ.ne', (pow_pos hL _).ne']
    rw [hEq]
    exact one_div_le_one_div_of_le (by positivity) hGpre
  have hRatioEq : ratio / ((∏ j ∈ S₀, ρ j) * (∏ m ∈ B₀, β m)) =
      qRatio * (∏ j ∈ SE, ρEff j / ρ' j) * (∏ m ∈ SB, βEff m / β' m) := by
    dsimp only [ratio]
    rw [← hSplitE, ← hSplitB]
    field_simp [hProdS₀Pos.ne', hProdB₀Pos.ne']
  rw [hRatioEq]
  have hRewrite : (qRatio * (∏ j ∈ SE, ρEff j / ρ' j) * (∏ m ∈ SB, βEff m / β' m)) / gV' =
      (1 / (cV * ψV * (1 / L ^ (3 * q.Mfac)) * Real.exp (q.K2 * t'))) *
      (qRatio *
        ((∏ j ∈ SE, ρEff j / ρ' j) / (∏ j ∈ SE, localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j))) *
        ((∏ m ∈ SB, βEff m / β' m) / (∏ m ∈ SB, localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m)))) := by
    dsimp only [gV']
    field_simp [hPrePos.ne', hProdEPos.ne', hProdBPos.ne']
  rw [hRewrite]
  have hENN : 0 ≤ (∏ j ∈ SE, ρEff j / ρ' j) / (∏ j ∈ SE, localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j)) := by
    refine div_nonneg (Finset.prod_nonneg fun j hj => ?_) hProdEPos.le
    have hEff0 : 0 ≤ ρEff j := by dsimp only [ρEff]; split_ifs <;> [exact zero_le_one; exact (hρPos j hj).le]
    exact div_nonneg hEff0 (hρ'Pos j hj).le
  have hBNN : 0 ≤ (∏ m ∈ SB, βEff m / β' m) / (∏ m ∈ SB, localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m)) := by
    refine div_nonneg (Finset.prod_nonneg fun m hm => ?_) hProdBPos.le
    have hEff0 : 0 ≤ βEff m := by dsimp only [βEff]; split_ifs <;> [exact zero_le_one; exact hβ0 m hm]
    exact div_nonneg hEff0 (hβ'Pos m hm).le
  have hMidLe :
      qRatio *
        ((∏ j ∈ SE, ρEff j / ρ' j) / (∏ j ∈ SE, localAmp q.K1 ln_n (ρ' j) * (1 + 1 / ρ' j))) *
        ((∏ m ∈ SB, βEff m / β' m) / (∏ m ∈ SB, localAmp q.K1 ln_n (β' m) * (1 + 1 / β' m))) ≤
      (max 1 p.rhoMax) ^ SE.card := by
    calc _ ≤ 1 * (max 1 p.rhoMax) ^ SE.card * 1 := by
          apply mul_le_mul _ hProdBLe hBNN (by positivity)
          exact mul_le_mul hq1 hProdELe hENN zero_le_one
      _ = (max 1 p.rhoMax) ^ SE.card := by ring
  calc _ ≤ (L ^ (3 * q.Mfac) / ψV) * (max 1 p.rhoMax) ^ SE.card :=
        mul_le_mul hGpreInv hMidLe (mul_nonneg (mul_nonneg hq0 hENN) hBNN) (by positivity)
    _ = L ^ (3 * q.Mfac) * (max 1 p.rhoMax) ^ SE.card / ψV := by ring

/-- **Lemma 5.4(iii) Exact Barrier Derivative Identity & Lower Bound (Eqs. (170)–(175))**:
    Given the exact log-derivatives of `f_V v_ref` and `2 g_V v_ref`, using
    `u_j / (ρ_j + 1) ≥ 0` and `(β_m') / (β_m + 1) ≥ -C_dir` yields the exact barrier drift
    lower bound of Eq. (170)–(175) with the exact `-2 s_1(V) C_dir` cancellation term! -/
theorem barrier_deriv_lower_bound
    {fV gV vref sigmaIn hSum PV PgV c0 Ψ' ln_n K2 Cdir θLogDeriv : ℝ}
    {s1V : ℕ}
    (hfV : 0 ≤ fV) (hgV : 0 ≤ gV) (hvref : 0 ≤ vref)
    {ρTerm βTerm : ℝ} (hρTerm : 0 ≤ ρTerm) (hβTerm : -(s1V : ℝ) * Cdir ≤ βTerm) :
    (sigmaIn - hSum + PV * c0 * Ψ' * ln_n) * (fV * vref) +
    (PgV * c0 * Ψ' * ln_n - hSum + K2 + θLogDeriv + ρTerm + βTerm) * (2 * gV * vref) ≥
    (sigmaIn - hSum) * (fV * vref) +
    (PV * c0 * Ψ' * ln_n) * (fV * vref) +
    (PgV * c0 * Ψ' * ln_n - hSum) * (2 * gV * vref) +
    (2 * K2 - 2 * (s1V : ℝ) * Cdir + 2 * θLogDeriv) * (gV * vref) := by
  have h2gv : 0 ≤ 2 * gV * vref := by positivity
  have hBracket :
      (PgV * c0 * Ψ' * ln_n - hSum + K2 + θLogDeriv + ρTerm + βTerm) * (2 * gV * vref) ≥
      (PgV * c0 * Ψ' * ln_n - hSum) * (2 * gV * vref) +
      (2 * K2 - 2 * (s1V : ℝ) * Cdir + 2 * θLogDeriv) * (gV * vref) := by
    have hDiff :
        (PgV * c0 * Ψ' * ln_n - hSum + K2 + θLogDeriv + ρTerm + βTerm) * (2 * gV * vref) -
        ((PgV * c0 * Ψ' * ln_n - hSum) * (2 * gV * vref) +
         (2 * K2 - 2 * (s1V : ℝ) * Cdir + 2 * θLogDeriv) * (gV * vref)) =
        (ρTerm + (βTerm + (s1V : ℝ) * Cdir)) * (2 * gV * vref) := by ring
    have hNN : 0 ≤ (ρTerm + (βTerm + (s1V : ℝ) * Cdir)) * (2 * gV * vref) :=
      mul_nonneg (by linarith) h2gv
    linarith
  linarith

/-- **Exact Discrete Taylor-Remainder Step Bound**:
    If `h : ℝ → ℝ` is `C¹` on `[t, t + δ]` (`δ > 0`) and `h'(s) ≥ h'(t) - M2 * (s - t)` for
    all `s ∈ [t, t + δ]` (from `|h''| ≤ M2`), then `h(t + δ) - h(t) ≥ δ * h'(t) - M2 * δ^2`!
    Applied with `δ = 1 / n` to `h(t) = δ_V(t) v_ref(t)` gives Eq. (174). -/
theorem discrete_step_taylor_lower {h h' : ℝ → ℝ} {t δ M2 : ℝ} (hδ : 0 < δ)
    (hDeriv : ∀ s ∈ Set.Icc t (t + δ), HasDerivAt h (h' s) s)
    (hLip : ∀ s ∈ Set.Icc t (t + δ), h' t - M2 * δ ≤ h' s) :
    δ * h' t - M2 * δ ^ 2 ≤ h (t + δ) - h t := by
  have hCont : ContinuousOn h (Set.Icc t (t + δ)) :=
    fun s hs => (hDeriv s hs).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hMVT⟩ := exists_hasDerivAt_eq_slope h h' (by linarith) hCont
    (fun s hs => hDeriv s ⟨hs.1.le, hs.2.le⟩)
  have hSlope : h (t + δ) - h t = δ * h' c := by
    have hSub : t + δ - t = δ := by ring
    rw [hSub] at hMVT
    have hMul := (eq_div_iff hδ.ne').mp hMVT
    linarith [mul_comm (h' c) δ]
  have hcIcc : c ∈ Set.Icc t (t + δ) := ⟨hc.1.le, hc.2.le⟩
  have hBound := hLip c hcIcc
  rw [hSlope]
  nlinarith

end NoThreeInLine.DEM
