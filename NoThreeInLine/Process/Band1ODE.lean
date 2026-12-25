import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decoupled `2^D`-State Band-1 ODEs and Exact Capacity Conservation (Lemma 4.2 & Corollary 4.3)

Solves the exact 2-state Band-1 occupancy ODE (Eq. (83)--(85) of Section 4.2) in closed form
via the strictly decreasing bijection `φ(u) = (2 + u) * exp(-u)` on `[0, ∞)`:
- `β₀(u) = exp(-u)`, `β₁(u) = u * exp(-u)`, `β(u) = (1 + u) * exp(-u)`;
- `2 β₀(u) + β₁(u) = (2 + u) * exp(-u) = 2 - Λ(t)` (exact capacity conservation!);
- Proves existence and uniqueness of `u(t) ≥ 0` for every cumulative load `Λ(t) ∈ [0, 2 - c]` (`c > 0`),
  exact ODE derivatives `dβ₀/dt = -λ̃ β₀ / β`, `dβ₁/dt = λ̃ (β₀ - β₁) / β`,
  and all three uniform bounds of **Lemma 4.2** (`lem_rc_conservation`) plus the Metzler cooperative
  matrix inequality `metzler_cooperative_drift_le` on `{0, 1}^D`!
-/

namespace NoThreeInLine.Process

open scoped BigOperators

/-- The exact Band-1 capacity profile `φ(u) = (2 + u) * exp(-u)` on `[0, ∞)`. -/
noncomputable def band1Cap (u : ℝ) : ℝ :=
  (2 + u) * Real.exp (-u)

/-- State-0 occupancy `β₀(u) = exp(-u)`. -/
noncomputable def beta0Of (u : ℝ) : ℝ :=
  Real.exp (-u)

/-- State-1 occupancy `β₁(u) = u * exp(-u)`. -/
noncomputable def beta1Of (u : ℝ) : ℝ :=
  u * Real.exp (-u)

/-- Total open occupancy `β(u) = β₀(u) + β₁(u) = (1 + u) * exp(-u)`. -/
noncomputable def betaTotOf (u : ℝ) : ℝ :=
  (1 + u) * Real.exp (-u)

lemma beta0_add_beta1 (u : ℝ) : beta0Of u + beta1Of u = betaTotOf u := by
  unfold beta0Of beta1Of betaTotOf; ring

lemma two_beta0_add_beta1 (u : ℝ) : 2 * beta0Of u + beta1Of u = band1Cap u := by
  unfold beta0Of beta1Of band1Cap; ring

lemma hasDerivAt_exp_neg (u : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
  have h : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * -1) u :=
    (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
  convert h using 1; ring

lemma hasDerivAt_band1Cap (u : ℝ) :
    HasDerivAt band1Cap (-betaTotOf u) u := by
  unfold band1Cap betaTotOf
  have h1 : HasDerivAt (fun x : ℝ => 2 + x) 1 u := by
    have h : HasDerivAt (fun x : ℝ => 2 + x) (0 + 1) u :=
      (hasDerivAt_const u (2 : ℝ)).add (hasDerivAt_id u)
    convert h using 1; ring
  have hMul := h1.mul (hasDerivAt_exp_neg u)
  convert hMul using 1; ring

lemma hasDerivAt_beta0Of (u : ℝ) :
    HasDerivAt beta0Of (-beta0Of u) u := by
  unfold beta0Of
  exact hasDerivAt_exp_neg u

lemma hasDerivAt_beta1Of (u : ℝ) :
    HasDerivAt beta1Of (beta0Of u - beta1Of u) u := by
  unfold beta0Of beta1Of
  have hMul : HasDerivAt (fun x : ℝ => x * Real.exp (-x))
      (1 * Real.exp (-u) + u * (-Real.exp (-u))) u :=
    (hasDerivAt_id u).mul (hasDerivAt_exp_neg u)
  convert hMul using 1; ring

lemma strictAntiOn_Ici_of_hasDerivAt_neg {f f' : ℝ → ℝ}
    (hCont : ContinuousOn f (Set.Ici 0))
    (hDeriv : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hNeg : ∀ x, 0 < x → f' x < 0) : StrictAntiOn f (Set.Ici 0) := by
  intro a ha b hb hab
  have hContAB : ContinuousOn f (Set.Icc a b) := hCont.mono (fun x hx => le_trans ha hx.1)
  have hDiffAB : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x :=
    fun x hx => hDeriv x (lt_of_le_of_lt ha hx.1)
  obtain ⟨c, hc, hEq⟩ := exists_hasDerivAt_eq_slope f f' hab hContAB hDiffAB
  have hfc : f' c < 0 := hNeg c (lt_of_le_of_lt ha hc.1)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsub : f b - f a < 0 := by
    have := (div_lt_iff₀ hba).mp (hEq ▸ hfc)
    linarith
  linarith

lemma monotoneOn_Ici_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hCont : ContinuousOn f (Set.Ici 0))
    (hDeriv : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hNN : ∀ x, 0 < x → 0 ≤ f' x) : MonotoneOn f (Set.Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hContAB : ContinuousOn f (Set.Icc a b) := hCont.mono (fun x hx => le_trans ha hx.1)
    have hDiffAB : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x :=
      fun x hx => hDeriv x (lt_of_le_of_lt ha hx.1)
    obtain ⟨c, hc, hEq⟩ := exists_hasDerivAt_eq_slope f f' hlt hContAB hDiffAB
    have hfc : 0 ≤ f' c := hNN c (lt_of_le_of_lt ha hc.1)
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hsub : 0 ≤ f b - f a := by
      have := (le_div_iff₀ hba).mp (hEq ▸ hfc)
      linarith
    linarith

lemma band1Cap_strictAntiOn : StrictAntiOn band1Cap (Set.Ici 0) := by
  refine strictAntiOn_Ici_of_hasDerivAt_neg
    (f := band1Cap) (f' := fun x => -betaTotOf x)
    (by unfold band1Cap; fun_prop : Continuous band1Cap).continuousOn
    (fun x _ => hasDerivAt_band1Cap x) ?_
  intro x hxPos
  unfold betaTotOf
  have : 0 < (1 + x) * Real.exp (-x) := by positivity
  linarith

/-- For any `c > 0`, `band1Cap (10 / c) < c` (giving an explicit finite upper bound `u ≤ 10 / c`!). -/
lemma band1Cap_le_of_large {c : ℝ} (hc0 : 0 < c) :
    band1Cap (10 / c) < c := by
  unfold band1Cap
  have huPos : 0 < 10 / c := div_pos (by norm_num) hc0
  have hExpGe : 1 + (10 / c) + (10 / c) ^ 2 / 2 ≤ Real.exp (10 / c) := by
    have hMon : MonotoneOn (fun x : ℝ => Real.exp x - (1 + x + x ^ 2 / 2)) (Set.Ici 0) := by
      refine monotoneOn_Ici_of_hasDerivAt_nonneg
        (f := fun x : ℝ => Real.exp x - (1 + x + x ^ 2 / 2))
        (f' := fun x : ℝ => Real.exp x - (1 + x))
        (by fun_prop : Continuous fun x : ℝ => Real.exp x - (1 + x + x ^ 2 / 2)).continuousOn
        ?_ (fun x _ => by linarith [Real.add_one_le_exp x])
      intro x _
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        have h : HasDerivAt (fun y : ℝ => y ^ 2 / 2) ((2 * x ^ (2 - 1)) / 2) x :=
          (hasDerivAt_pow 2 x).div_const 2
        convert h using 1; ring
      have h1 : HasDerivAt (fun y : ℝ => 1 + y + y ^ 2 / 2) (0 + 1 + x) x :=
        ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add hsq
      have hd : HasDerivAt (fun y : ℝ => Real.exp y - (1 + y + y ^ 2 / 2))
          (Real.exp x - (0 + 1 + x)) x :=
        (Real.hasDerivAt_exp x).sub h1
      convert hd using 1; ring
    have h0 := hMon (by simp : (0 : ℝ) ∈ Set.Ici 0) huPos.le huPos.le
    simp only [Real.exp_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, sub_self] at h0
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  have hPoly : 2 + 10 / c < c * (1 + 10 / c + (10 / c) ^ 2 / 2) := by
    have hEq : c * (1 + 10 / c + (10 / c) ^ 2 / 2) = c + 10 + 50 / c := by
      field_simp [hc0.ne']; ring
    rw [hEq]
    have h40 : 0 < 40 / c := div_pos (by norm_num) hc0
    have hEq2 : 50 / c - 10 / c = 40 / c := by ring
    linarith
  have hMul : c * (1 + 10 / c + (10 / c) ^ 2 / 2) ≤ c * Real.exp (10 / c) :=
    mul_le_mul_of_nonneg_left hExpGe hc0.le
  linarith

/-- **Existence and Uniqueness of the Band-1 Time-Change `u` Solving `(2 + u) e^{-u} = 2 - Λ`**:
    For any `c > 0` and any cumulative load `Λ ∈ [0, 2 - c]`, there exists a UNIQUE `u ≥ 0`
    with `band1Cap u = 2 - Λ`, and moreover `u ≤ 10 / c`! -/
theorem existsUnique_band1_param {c Λ : ℝ} (hc : 0 < c) (hΛ0 : 0 ≤ Λ) (hΛu : Λ ≤ 2 - c) :
    ∃! u : ℝ, 0 ≤ u ∧ band1Cap u = 2 - Λ := by
  have hAt0 : band1Cap 0 = 2 := by unfold band1Cap; simp
  have hAtTop : band1Cap (10 / c) < 2 - Λ := lt_of_lt_of_le (band1Cap_le_of_large hc) (by linarith)
  have hCont : ContinuousOn band1Cap (Set.Icc 0 (10 / c)) :=
    (by unfold band1Cap; fun_prop : Continuous band1Cap).continuousOn
  have hMem : (2 - Λ) ∈ Set.Icc (band1Cap (10 / c)) (band1Cap 0) :=
    ⟨hAtTop.le, by linarith⟩
  have hIVT := intermediate_value_Icc' (div_nonneg (by norm_num) hc.le) hCont hMem
  rcases hIVT with ⟨u, huIcc, huEq⟩
  refine ⟨u, ⟨huIcc.1, huEq⟩, ?_⟩
  intro u' ⟨hu'0, hu'Eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := band1Cap_strictAntiOn hu'0 huIcc.1 hlt; linarith
  · have := band1Cap_strictAntiOn huIcc.1 hu'0 hgt; linarith

/-- **Exact Band-1 ODE Verification (Eq. (83)--(85))**:
    If `u : ℝ → ℝ` satisfies `0 ≤ u t` and has derivative `u'(t) = lam / betaTotOf (u t)`,
    then `β₀(t) = beta0Of (u t)` and `β₁(t) = beta1Of (u t)` satisfy the exact decoupled 2-state ODE! -/
theorem band1_ode_exact {u : ℝ → ℝ} {t lam : ℝ} (hu0 : 0 ≤ u t)
    (huDeriv : HasDerivAt u (lam / betaTotOf (u t)) t) :
    HasDerivAt (fun s => beta0Of (u s)) (-lam * (beta0Of (u t) / betaTotOf (u t))) t ∧
    HasDerivAt (fun s => beta1Of (u s)) (lam * ((beta0Of (u t) - beta1Of (u t)) / betaTotOf (u t))) t ∧
    HasDerivAt (fun s => 2 * beta0Of (u s) + beta1Of (u s)) (-lam) t := by
  have h0 : HasDerivAt (fun s => beta0Of (u s)) ((-beta0Of (u t)) * (lam / betaTotOf (u t))) t :=
    (hasDerivAt_beta0Of (u t)).comp t huDeriv
  have h1 : HasDerivAt (fun s => beta1Of (u s)) ((beta0Of (u t) - beta1Of (u t)) * (lam / betaTotOf (u t))) t :=
    (hasDerivAt_beta1Of (u t)).comp t huDeriv
  have hC : HasDerivAt (fun s => band1Cap (u s)) ((-betaTotOf (u t)) * (lam / betaTotOf (u t))) t :=
    (hasDerivAt_band1Cap (u t)).comp t huDeriv
  have hNe : betaTotOf (u t) ≠ 0 := by
    unfold betaTotOf
    have : 0 < (1 + u t) * Real.exp (-u t) := by positivity
    exact this.ne'
  refine ⟨?_, ?_, ?_⟩
  · convert h0 using 1; ring
  · convert h1 using 1; ring
  · have hEq : (fun s => 2 * beta0Of (u s) + beta1Of (u s)) = fun s => band1Cap (u s) := by
      ext s; exact two_beta0_add_beta1 (u s)
    rw [hEq]
    convert hC using 1; field_simp [hNe]

/-- **Lemma 4.2 (Exact Band-1 Capacity Conservation and Uniform Non-Degeneracy)**:
    If `0 < epsDir`, `0 ≤ Λ ≤ 2 - 0.45 * epsDir`, and `u ≥ 0` solves `band1Cap u = 2 - Λ`, then:
    (i) `2 * β₀(u) + β₁(u) = 2 - Λ ≥ 0.45 * epsDir`, hence `β(u) ≥ 0.225 * epsDir`;
    (ii) `u ≤ 10 / (0.45 * epsDir)` and `β₀(u) = exp(-u) ≥ exp(-23 / epsDir) > 0`;
    (iii) `Λ / 2 ≤ u` and `β₁(u) = u * exp(-u) ≥ exp(-23 / epsDir) * (Λ / 2)`! -/
theorem lem_rc_conservation {epsDir Λ u : ℝ} (hEps : 0 < epsDir)
    (hΛ0 : 0 ≤ Λ) (hΛu : Λ ≤ 2 - 0.45 * epsDir)
    (hu0 : 0 ≤ u) (hCap : band1Cap u = 2 - Λ) :
    (2 * beta0Of u + beta1Of u = 2 - Λ) ∧
    (0.225 * epsDir ≤ betaTotOf u) ∧
    (Real.exp (-(23 / epsDir)) ≤ beta0Of u) ∧
    (Λ / 2 ≤ u) ∧
    (Real.exp (-(23 / epsDir)) * (Λ / 2) ≤ beta1Of u) := by
  have h1 : 2 * beta0Of u + beta1Of u = 2 - Λ := by rw [two_beta0_add_beta1, hCap]
  have h2 : 0.225 * epsDir ≤ betaTotOf u := by
    have hGe : 0.45 * epsDir ≤ 2 * beta0Of u + beta1Of u := by linarith
    have hLe : 2 * beta0Of u + beta1Of u ≤ 2 * betaTotOf u := by
      unfold beta0Of beta1Of betaTotOf
      have hExp : 0 < Real.exp (-u) := Real.exp_pos _
      nlinarith
    linarith
  have huLe : u ≤ 10 / (0.45 * epsDir) := by
    by_contra hGt
    push Not at hGt
    have hLt := band1Cap_strictAntiOn (by positivity : (0 : ℝ) ≤ 10 / (0.45 * epsDir)) hu0 hGt
    have hBnd := band1Cap_le_of_large (by positivity : (0 : ℝ) < 0.45 * epsDir)
    linarith
  have hBound23 : 10 / (0.45 * epsDir) ≤ 23 / epsDir := by
    have hEq1 : 10 / (0.45 * epsDir) = (10 / 0.45) / epsDir := by ring
    rw [hEq1]
    apply div_le_div_of_nonneg_right _ hEps.le
    norm_num
  have h3 : Real.exp (-(23 / epsDir)) ≤ beta0Of u := by
    unfold beta0Of
    exact Real.exp_le_exp.mpr (by linarith)
  have h4 : Λ / 2 ≤ u := by
    have hDiff : 2 - band1Cap u ≤ u := by
      have hMon : MonotoneOn (fun x : ℝ => x + band1Cap x) (Set.Ici 0) := by
        refine monotoneOn_Ici_of_hasDerivAt_nonneg
          (f := fun x : ℝ => x + band1Cap x)
          (f' := fun x : ℝ => 1 + -betaTotOf x)
          (by unfold band1Cap; fun_prop : Continuous fun x : ℝ => x + band1Cap x).continuousOn
          (fun x _ => (hasDerivAt_id x).add (hasDerivAt_band1Cap x)) ?_
        intro x _
        unfold betaTotOf
        have h1 : (1 + x) * Real.exp (-x) ≤ 1 := by
          have := Real.add_one_le_exp x
          have hmul := mul_le_mul_of_nonneg_right this (Real.exp_pos (-x)).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
          linarith
        linarith
      have h0 := hMon (by simp : (0 : ℝ) ∈ Set.Ici 0) hu0 hu0
      unfold band1Cap at h0
      simp only [zero_add, neg_zero, Real.exp_zero, mul_one] at h0
      unfold band1Cap; linarith
    linarith
  have h5 : Real.exp (-(23 / epsDir)) * (Λ / 2) ≤ beta1Of u := by
    unfold beta1Of
    have hExpPos : 0 ≤ Real.exp (-(23 / epsDir)) := (Real.exp_pos _).le
    have hB0 : Real.exp (-(23 / epsDir)) ≤ Real.exp (-u) := h3
    calc Real.exp (-(23 / epsDir)) * (Λ / 2)
        ≤ Real.exp (-u) * u := mul_le_mul hB0 h4 (by linarith) (Real.exp_pos _).le
      _ = u * Real.exp (-u) := mul_comm _ _
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Metzler Cooperative Drift Inequality (Section 4.3)**:
    If `A : ι → ι → ℝ` is a Metzler matrix (`A σ σ' ≥ 0` for all `σ' ≠ σ`) and `X : ι → ℝ`
    satisfies `X σ' ≤ 0` for all `σ'` and `-ε ≤ X σ` (`ε ≥ 0`), then
    `∑ σ', A σ σ' * X σ' ≤ |A σ σ| * ε`!
    This is the exact algebraic core of Lemma 4.4's `2^D`-state cooperative supermartingale! -/
theorem metzler_cooperative_drift_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) (X : ι → ℝ) (σ : ι) {ε : ℝ}
    (hMetz : ∀ σ', σ' ≠ σ → 0 ≤ A σ σ')
    (hNonpos : ∀ σ', X σ' ≤ 0)
    (hLo : -ε ≤ X σ) :
    ∑ σ' : ι, A σ σ' * X σ' ≤ |A σ σ| * ε := by
  have hSplit : ∑ σ' : ι, A σ σ' * X σ' =
      A σ σ * X σ + ∑ σ' ∈ Finset.univ.erase σ, A σ σ' * X σ' :=
    (Finset.add_sum_erase Finset.univ (fun σ' => A σ σ' * X σ') (Finset.mem_univ σ)).symm
  rw [hSplit]
  have hOff : ∑ σ' ∈ Finset.univ.erase σ, A σ σ' * X σ' ≤ 0 := by
    apply Finset.sum_nonpos
    intro σ' hσ'
    exact mul_nonpos_of_nonneg_of_nonpos (hMetz σ' (Finset.ne_of_mem_erase hσ')) (hNonpos σ')
  have hDiag : A σ σ * X σ ≤ |A σ σ| * ε := by
    have hAbsX : |X σ| ≤ ε := abs_le.mpr ⟨hLo, by linarith [hNonpos σ]⟩
    calc A σ σ * X σ ≤ |A σ σ * X σ| := le_abs_self _
      _ = |A σ σ| * |X σ| := abs_mul _ _
      _ ≤ |A σ σ| * ε := mul_le_mul_of_nonneg_left hAbsX (abs_nonneg _)
  linarith

/-! ### Corollary 4.3: Uniform Polynomial Open-Site Lower Bound `q(t, C) ≥ n^{1 + 0.90 ε₀}` -/

/-- **Corollary 4.3 (`cor_poly_open`)**:
    For any active macro-cell `C ∈ A_live(t)` whose effective Radon-blocking exponent obeys
    `α_eff(t, C) ≤ 1 - 0.96 * ε₀` (`0 < ε₀`, matching `Params.cor_poly_open_exponent`) and whose
    open-site trajectory satisfies `q ≥ Area(C) * n² * exp(-α * ln n - C₀)` with `Area(C) ≥ c_C > 0`,
    once `C₀ - ln c_C ≤ 0.06 * ε₀ * ln n` (in particular for all large `n`),
    we unconditionally have `q ≥ n^{1 + 0.90 * ε₀}`! -/
theorem cor_poly_open {n q α ε₀ c_C C₀ : ℝ}
    (hn : 1 < n) (_hε : 0 < ε₀) (hc : 0 < c_C)
    (hAlpha : α ≤ 1 - 0.96 * ε₀)
    (hq : c_C * n ^ 2 * Real.exp (-(α * Real.log n) - C₀) ≤ q)
    (hnLarge : C₀ - Real.log c_C ≤ 0.06 * ε₀ * Real.log n) :
    Real.exp ((1 + 0.90 * ε₀) * Real.log n) ≤ q := by
  have hLogPos : 0 < Real.log n := Real.log_pos hn
  have hRewrite : c_C * n ^ 2 * Real.exp (-(α * Real.log n) - C₀) =
      Real.exp (Real.log c_C + 2 * Real.log n - α * Real.log n - C₀) := by
    have hnPos : 0 < n := by linarith
    have hcEq : c_C = Real.exp (Real.log c_C) := (Real.exp_log hc).symm
    have hn2Eq : n ^ 2 = Real.exp (2 * Real.log n) := by
      rw [show (2 : ℝ) * Real.log n = Real.log n + Real.log n by ring, Real.exp_add, Real.exp_log hnPos]; ring
    conv_lhs => rw [hcEq, hn2Eq]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hExpLe : (1 + 0.90 * ε₀) * Real.log n ≤ Real.log c_C + 2 * Real.log n - α * Real.log n - C₀ := by
    have hAlphaLog : α * Real.log n ≤ (1 - 0.96 * ε₀) * Real.log n :=
      mul_le_mul_of_nonneg_right hAlpha hLogPos.le
    have hRing1 : (1 - 0.96 * ε₀) * Real.log n = Real.log n - 0.96 * (ε₀ * Real.log n) := by ring
    have hRing2 : (1 + 0.90 * ε₀) * Real.log n = Real.log n + 0.90 * (ε₀ * Real.log n) := by ring
    have hRing3 : 0.06 * ε₀ * Real.log n = 0.06 * (ε₀ * Real.log n) := by ring
    linarith
  calc Real.exp ((1 + 0.90 * ε₀) * Real.log n)
      ≤ Real.exp (Real.log c_C + 2 * Real.log n - α * Real.log n - C₀) :=
        Real.exp_le_exp.mpr hExpLe
    _ = c_C * n ^ 2 * Real.exp (-(α * Real.log n) - C₀) := hRewrite.symm
    _ ≤ q := hq

end NoThreeInLine.Process
