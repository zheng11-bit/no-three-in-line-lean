import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Defs
import NoThreeInLine.Geometry.LatticeHeight
import NoThreeInLine.Prob.Freedman
import NoThreeInLine.Process.Band1ODE

/-!
# Multistate Metzler–Riccati Line/Cone Control, Corner-Grazing, and Bennett Bounds (Lemmas 4.4--4.6)

Formalizes the highest-risk analytic and algebraic mechanisms of Section 4.4 of the manuscript:
1. **Exact Additive Lattice Line Counting & Corner-Grazing Split (Lemma 4.4(i)--(ii))**:
   Proves that a convex line segment of coordinate length `L` with step `r ≥ 1` contains at most
   `⌊L / r⌋ + 1` lattice points (explicitly retaining the `+ 1` additive term that defeated the
   naive multiplicative Eq. (55)!), and proves the substantial vs. corner-grazing split yielding
   `h_k^{real}(L) ≤ 1.03 * λ_L^{max} * r̄_L / n + C_grz * n^{-1 - 0.099 ε_0} ≤ 2.1 * u_max / (r * n)`
   on Band 2.
2. **Closed-Form Band-2 Riccati ODE (`band2Riccati`)**:
   Proves `r̄_L(t) = 1.1 / (1 - 1.1 * 1.05 * Λ(t))` satisfies `r̄_L'(t) = 1.05 * λ * r̄_L(t)²`
   with `1.1 ≤ r̄_L(t) ≤ 1.55` and `1.02 * r̄_L(t) < 1.60` for all `0 ≤ Λ(t) ≤ 1/4`.
3. **Exact `2^D`-State Metzler–Riccati Supermartingale Drift (`metzler_riccati_drift_nonpos`)**:
   Combines `metzler_cooperative_drift_le` with the Riccati cancellation `1.03 - 1.05 = -0.02`
   and corner-grazing absorption to prove `E[Δ_k X^{(σ)} | F_k] ≤ 0`.
4. **Decaying Clipped-Ghost Vector for High-Slope Cones `K(x, L)` (Lemma 4.4(iv))**:
   Proves nonnegativity `G_k ≥ 0` and the exact algebraic normalized increment identity
   `g_{k+1} - g_k = (1/n) * A_C * g_k + Δ_clip / (M * q_{k+1})` (zero static ghost drift!).
5. **Exact Bennett Supermartingale Tails for Lemmas 4.5(i) & 4.6**:
   Applies `FinProbSpace.bennett_nonneg_supermartingale` directly to prove the exact
   `n^{-1500}` Band-2 harmonic degree tail (`(e/9)^{1800 * C_0 ln n} < n^{-1500}`) and
   `(e μ / K_0)^{K_0}` cone-placed tail!
-/

namespace NoThreeInLine.Process

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Prob

/-! ### 1. Exact Additive Lattice Line Counting & Corner-Grazing Absorption (Eq. (55) Fix!) -/

/-- Exact integer-interval lattice counting bound: if every `k ∈ S ⊆ ℤ` satisfies
    `a ≤ k * r ≤ b` (`r ≥ 1`, `a ≤ b`), then `(S.card : ℝ) ≤ (b - a) / r + 1`.
    Crucially retains the exact additive `+ 1` (preventing the short-chord counterexample!). -/
theorem card_lattice_segment_le {r : ℕ} (hr : 1 ≤ r) {a b : ℝ} (hab : a ≤ b)
    (S : Finset ℤ) (hS : ∀ k ∈ S, a ≤ (k : ℝ) * (r : ℝ) ∧ (k : ℝ) * (r : ℝ) ≤ b) :
    (S.card : ℝ) ≤ (b - a) / (r : ℝ) + 1 := by
  have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  by_cases hNe : S.Nonempty
  · set kMin := S.min' hNe
    set kMax := S.max' hNe
    have hMin := hS kMin (Finset.min'_mem S hNe)
    have hMax := hS kMax (Finset.max'_mem S hNe)
    have hSub : S ⊆ Finset.Icc kMin kMax := fun k hk =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
    have hMinLe : kMin ≤ kMax := Finset.min'_le S kMax (Finset.max'_mem S hNe)
    have hCardZ : (S.card : ℤ) ≤ kMax - kMin + 1 := by
      have h1 : S.card ≤ (Finset.Icc kMin kMax).card := Finset.card_le_card hSub
      have h2 : ((Finset.Icc kMin kMax).card : ℤ) = kMax - kMin + 1 := by
        rw [Int.card_Icc]; omega
      omega
    have hCardR : (S.card : ℝ) ≤ (kMax : ℝ) - (kMin : ℝ) + 1 := by exact_mod_cast hCardZ
    have hSpan : ((kMax : ℝ) - (kMin : ℝ)) * (r : ℝ) ≤ b - a := by linarith
    have hDiv : (kMax : ℝ) - (kMin : ℝ) ≤ (b - a) / (r : ℝ) := (le_div_iff₀ hrPos).mpr hSpan
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hNe, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ (b - a) / (r : ℝ) := div_nonneg (sub_nonneg.mpr hab) hrPos.le
    linarith

/-- Substantial-cell multiplicative absorption of `+ 1`:
    if `|L ∩ nC| ≤ (n / r) * ℓ + 1` and `|L ∩ nC| ≥ M` with `M ≥ 2`, then
    `|L ∩ nC| ≤ (1 + 2 / M) * ((n / r) * ℓ)`!
    In Lemma 4.4(ii), `M = n^{1 - 0.10 ε_0}`, giving `(1 + 2 n^{-1 + 0.10 ε_0})`. -/
theorem substantial_additive_absorption {cnt chord M : ℝ}
    (hCnt : cnt ≤ chord + 1) (hSubst : M ≤ cnt) (hM : 2 ≤ M) :
    cnt ≤ (1 + 2 / M) * chord := by
  have hMpos : 0 < M := by linarith
  have h1 : M - 1 ≤ chord := by linarith
  have hM2 : M / 2 ≤ M - 1 := by linarith
  have hOneLe : 1 ≤ (2 / M) * chord := by
    have : (2 / M) * (M / 2) = 1 := by field_simp [hMpos.ne']
    have hMul : (2 / M) * (M / 2) ≤ (2 / M) * chord :=
      mul_le_mul_of_nonneg_left (le_trans hM2 h1) (by positivity)
    linarith
  nlinarith

/-- **Corner-Grazing + Substantial Combined Band-2 Hit Probability Bound (Lemma 4.4(ii))**:
    Summing substantial cells (`term c ≤ 1.03 * lamC c * rBar / n`) and corner-grazing cells
    (`term c ≤ 2 * uMax * eps / n` each) yields BOTH:
    1. `h_real ≤ 1.03 * (∑ lamC) * rBar / n + (2 * |cells| * uMax) * eps / n`, AND
    2. When `0 ≤ rBar ≤ 1.55`, `∑ lamC ≤ uMax / r`, and `2 * |cells| * r * eps ≤ 0.40`,
       `h_real ≤ 2.1 * uMax / (r * n)` unconditionally! -/
theorem band2_hreal_combined {ι : Type*} (cells : Finset ι)
    (isSubst : ι → Prop) [DecidablePred isSubst]
    (term lamC : ι → ℝ) {rBar uMax n r eps : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hu : 0 < uMax)
    (hrBar0 : 0 ≤ rBar) (hrBar : rBar ≤ 1.55) (heps : 0 ≤ eps)
    (hSubstTerm : ∀ c ∈ cells, isSubst c → term c ≤ 1.03 * lamC c * rBar / n)
    (hGrazTerm : ∀ c ∈ cells, ¬ isSubst c → term c ≤ 2 * uMax * eps / n)
    (hLamNN : ∀ c ∈ cells, 0 ≤ lamC c)
    (hLamSum : ∑ c ∈ cells, lamC c ≤ uMax / r)
    (hEpsSmall : (2 * (cells.card : ℝ)) * r * eps ≤ 0.40) :
    (∑ c ∈ cells, term c) ≤ 1.03 * (∑ c ∈ cells, lamC c) * rBar / n +
        (2 * (cells.card : ℝ) * uMax) * eps / n ∧
    (∑ c ∈ cells, term c) ≤ 2.1 * uMax / (r * n) := by
  have h1 : (∑ c ∈ cells, term c) ≤
      1.03 * (∑ c ∈ cells, lamC c) * rBar / n + (2 * (cells.card : ℝ) * uMax) * eps / n := by
    have hSplit : ∑ c ∈ cells, term c =
        (∑ c ∈ cells.filter isSubst, term c) + (∑ c ∈ cells.filter (fun c => ¬ isSubst c), term c) :=
      (Finset.sum_filter_add_sum_filter_not cells isSubst term).symm
    rw [hSplit]
    have hS : ∑ c ∈ cells.filter isSubst, term c ≤ 1.03 * (∑ c ∈ cells, lamC c) * rBar / n := by
      calc ∑ c ∈ cells.filter isSubst, term c
          ≤ ∑ c ∈ cells.filter isSubst, (1.03 * lamC c * rBar / n) :=
            Finset.sum_le_sum fun c hc => hSubstTerm c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2
        _ ≤ ∑ c ∈ cells, (1.03 * lamC c * rBar / n) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro c hc _
            have hL := hLamNN c hc
            positivity
        _ = 1.03 * (∑ c ∈ cells, lamC c) * rBar / n := by
            rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
    have hG : ∑ c ∈ cells.filter (fun c => ¬ isSubst c), term c ≤
        (2 * (cells.card : ℝ) * uMax) * eps / n := by
      calc ∑ c ∈ cells.filter (fun c => ¬ isSubst c), term c
          ≤ ∑ _c ∈ cells.filter (fun c => ¬ isSubst c), (2 * uMax * eps / n) :=
            Finset.sum_le_sum fun c hc => hGrazTerm c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2
        _ = ((cells.filter (fun c => ¬ isSubst c)).card : ℝ) * (2 * uMax * eps / n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (cells.card : ℝ) * (2 * uMax * eps / n) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ = (2 * (cells.card : ℝ) * uMax) * eps / n := by ring
    linarith
  have h2 : (∑ c ∈ cells, term c) ≤ 2.1 * uMax / (r * n) := by
    have hPart1 : 1.03 * (∑ c ∈ cells, lamC c) * rBar / n ≤ 1.60 * uMax / (r * n) := by
      have hProd : 1.03 * (∑ c ∈ cells, lamC c) * rBar ≤ 1.60 * (uMax / r) := by
        have hSumNN : 0 ≤ ∑ c ∈ cells, lamC c := Finset.sum_nonneg hLamNN
        have h103 : 1.03 * rBar ≤ 1.60 := by linarith
        have hMul : (∑ c ∈ cells, lamC c) * (1.03 * rBar) ≤ (uMax / r) * 1.60 :=
          mul_le_mul hLamSum h103 (by positivity) (by positivity)
        linarith
      calc 1.03 * (∑ c ∈ cells, lamC c) * rBar / n
          ≤ (1.60 * (uMax / r)) / n := div_le_div_of_nonneg_right hProd hn.le
        _ = 1.60 * uMax / (r * n) := by ring
    have hPart2 : (2 * (cells.card : ℝ) * uMax) * eps / n ≤ 0.40 * uMax / (r * n) := by
      have hMul : (2 * (cells.card : ℝ) * uMax) * eps * r ≤ 0.40 * uMax := by
        have : (2 * (cells.card : ℝ) * uMax) * eps * r = ((2 * (cells.card : ℝ)) * r * eps) * uMax := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hEpsSmall hu.le
      rw [div_le_div_iff₀ hn (mul_pos hr hn)]
      nlinarith
    have hSum : 1.60 * uMax / (r * n) + 0.40 * uMax / (r * n) ≤ 2.1 * uMax / (r * n) := by
      have hpos : 0 ≤ uMax / (r * n) := by positivity
      have hEq1 : 1.60 * uMax / (r * n) = 1.60 * (uMax / (r * n)) := by ring
      have hEq2 : 0.40 * uMax / (r * n) = 0.40 * (uMax / (r * n)) := by ring
      have hEq3 : 2.1 * uMax / (r * n) = 2.1 * (uMax / (r * n)) := by ring
      rw [hEq1, hEq2, hEq3]; linarith
    linarith
  exact ⟨h1, h2⟩

/-! ### 2. Exact Closed-Form Band-2 Riccati ODE (Lemma 4.4(ii)) -/

/-- Exact closed-form Riccati barrier `r̄_L(Λ) = 1.1 / (1 - 1.1 * 1.05 * Λ)`. -/
noncomputable def band2Riccati (Λ : ℝ) : ℝ :=
  1.1 / (1 - 1.1 * 1.05 * Λ)

/-- On the Band-2 sub-quarter load regime `0 ≤ Λ ≤ 1/4`:
    `1.1 ≤ band2Riccati Λ ≤ 1.55` AND `1.02 * band2Riccati Λ < 1.60 < 2`! -/
theorem band2Riccati_bounds {Λ : ℝ} (h0 : 0 ≤ Λ) (hQ : Λ ≤ 1 / 4) :
    1.1 ≤ band2Riccati Λ ∧ band2Riccati Λ ≤ 1.55 ∧ 1.02 * band2Riccati Λ < 1.60 := by
  unfold band2Riccati
  have hDenPos : 0 < 1 - 1.1 * 1.05 * Λ := by linarith
  have hDenLe1 : 1 - 1.1 * 1.05 * Λ ≤ 1 := by linarith
  have hDenGe : 0.71125 ≤ 1 - 1.1 * 1.05 * Λ := by linarith
  have hLo : 1.1 ≤ 1.1 / (1 - 1.1 * 1.05 * Λ) := by
    rw [le_div_iff₀ hDenPos]; nlinarith
  have hHi : 1.1 / (1 - 1.1 * 1.05 * Λ) ≤ 1.55 := by
    rw [div_le_iff₀ hDenPos]; nlinarith
  exact ⟨hLo, hHi, by linarith⟩

/-- Exact ODE verification for `band2Riccati`:
    if `Λ : ℝ → ℝ` has derivative `lam` at `t` and `Λ t ≤ 1/4`, then
    `d/dt [band2Riccati (Λ t)] = 1.05 * lam * (band2Riccati (Λ t))²`! -/
theorem hasDerivAt_band2Riccati {Λ : ℝ → ℝ} {t lam : ℝ} (hQ : Λ t ≤ 1 / 4)
    (hΛ : HasDerivAt Λ lam t) :
    HasDerivAt (fun s => band2Riccati (Λ s)) (1.05 * lam * (band2Riccati (Λ t)) ^ 2) t := by
  unfold band2Riccati
  have hDenPos : 0 < 1 - 1.1 * 1.05 * Λ t := by linarith
  have hInner : HasDerivAt (fun s => 1 - 1.1 * 1.05 * Λ s) (0 - (0 * Λ t + (1.1 * 1.05) * lam)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_const t (1.1 * 1.05 : ℝ)).mul hΛ)
  have hDiv : HasDerivAt (fun s => 1.1 / (1 - 1.1 * 1.05 * Λ s))
      ((0 * (1 - 1.1 * 1.05 * Λ t) - 1.1 * (0 - (0 * Λ t + (1.1 * 1.05) * lam))) /
        (1 - 1.1 * 1.05 * Λ t) ^ 2) t :=
    (hasDerivAt_const t (1.1 : ℝ)).div hInner hDenPos.ne'
  convert hDiv using 1
  field_simp [hDenPos.ne']
  ring

/-! ### 3. Exact `2^D`-State Metzler–Riccati Drift Inequality (Lemma 4.4) -/

/-- **Exact `2^D`-State Metzler–Riccati Supermartingale Drift Cancellation**:
    Combines `metzler_cooperative_drift_le` with Riccati `(1.03 - 1.05) = -0.02`,
    barrier growth `-C_A * epsBar`, and corner-grazing + Band-3 error `err ≤ (C_A - 2*normA - 2*uMax) * epsBar`
    to prove the exact one-step drift is `≤ 0`! -/
theorem metzler_riccati_drift_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) (X : ι → ℝ) (σ : ι)
    {n lamMax rBar vSigma epsBar normA uMax C_A err : ℝ}
    (hn : 0 < n) (hlam : 0 ≤ lamMax) (_hrBar : 0 ≤ rBar) (hv : 0 ≤ vSigma)
    (heps : 0 ≤ epsBar)
    (hMetz : ∀ σ', σ' ≠ σ → 0 ≤ A σ σ')
    (hNonpos : ∀ σ', X σ' ≤ 0)
    (hCritLo : -(epsBar / 2) ≤ X σ)
    (hNormA : |A σ σ| ≤ normA)
    (hCA : 2 * normA + 2 * uMax + 1 ≤ C_A)
    (hErr : err ≤ epsBar / n) :
    (∑ σ' : ι, A σ σ' * X σ') / n +
      ((1.03 - 1.05) * lamMax * rBar ^ 2 * vSigma) / n +
      (2 * uMax * epsBar) / n - (C_A * epsBar) / n + err ≤ 0 := by
  have hMetzBd : ∑ σ' : ι, A σ σ' * X σ' ≤ |A σ σ| * (epsBar / 2) :=
    metzler_cooperative_drift_le A X σ hMetz hNonpos hCritLo
  have hA1 : (∑ σ' : ι, A σ σ' * X σ') / n ≤ (normA * epsBar) / n := by
    apply div_le_div_of_nonneg_right _ hn.le
    have h1 : |A σ σ| * (epsBar / 2) ≤ normA * (epsBar / 2) :=
      mul_le_mul_of_nonneg_right hNormA (by linarith)
    have h2 : normA * (epsBar / 2) ≤ normA * epsBar := by
      have hNormNN : 0 ≤ normA := le_trans (abs_nonneg _) hNormA
      nlinarith
    linarith
  have hRic : ((1.03 - 1.05) * lamMax * rBar ^ 2 * vSigma) / n ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ hn.le
    have hProd : 0 ≤ lamMax * rBar ^ 2 * vSigma := by positivity
    nlinarith
  have hCAle : (normA * epsBar) / n + (2 * uMax * epsBar) / n + epsBar / n ≤ (C_A * epsBar) / n := by
    have hEq : (normA * epsBar) / n + (2 * uMax * epsBar) / n + epsBar / n =
        ((normA + 2 * uMax + 1) * epsBar) / n := by ring
    rw [hEq]
    apply div_le_div_of_nonneg_right _ hn.le
    have hNormNN : 0 ≤ normA := le_trans (abs_nonneg _) hNormA
    nlinarith
  linarith

/-! ### 4. Decaying Clipped-Ghost Vector for High-Slope Cones `K(x, L)` (Lemma 4.4(iv)) -/

/-- One-step update of the decaying clipped-ghost vector on `{0, 1}^D`:
    `G_{k+1} = (I + (1/n) A) * (q_{k+1} / q_k) * G_k + Δ_clip`. -/
noncomputable def ghostStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) (n qCur qNext : ℝ) (G Δclip : ι → ℝ) (σ : ι) : ℝ :=
  (qNext / qCur) * (G σ + (1 / n) * ∑ σ' : ι, A σ σ' * G σ') + Δclip σ

/-- Deterministic nonnegativity of the clipped-ghost vector:
    whenever `A` is Metzler, `1 + A σ σ / n ≥ 0`, `qNext / qCur ≥ 0`, `G ≥ 0`, and `Δclip ≥ 0`,
    every coordinate of `ghostStep` is `≥ 0`! -/
theorem ghostStep_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) {n qCur qNext : ℝ} (G Δclip : ι → ℝ)
    (hn : 0 < n) (hqCur : 0 < qCur) (hqNext : 0 ≤ qNext)
    (hMetz : ∀ σ σ', σ' ≠ σ → 0 ≤ A σ σ')
    (hDiag : ∀ σ, 0 ≤ 1 + A σ σ / n)
    (hG : ∀ σ, 0 ≤ G σ) (hΔ : ∀ σ, 0 ≤ Δclip σ) :
    ∀ σ, 0 ≤ ghostStep A n qCur qNext G Δclip σ := by
  intro σ
  unfold ghostStep
  have hSplit : ∑ σ' : ι, A σ σ' * G σ' =
      A σ σ * G σ + ∑ σ' ∈ Finset.univ.erase σ, A σ σ' * G σ' :=
    (Finset.add_sum_erase Finset.univ (fun σ' => A σ σ' * G σ') (Finset.mem_univ σ)).symm
  have hOff : 0 ≤ ∑ σ' ∈ Finset.univ.erase σ, A σ σ' * G σ' :=
    Finset.sum_nonneg fun σ' hσ' => mul_nonneg (hMetz σ σ' (Finset.ne_of_mem_erase hσ')) (hG σ')
  have hInner : 0 ≤ G σ + (1 / n) * ∑ σ' : ι, A σ σ' * G σ' := by
    rw [hSplit]
    have hEq : G σ + (1 / n) * (A σ σ * G σ + ∑ σ' ∈ Finset.univ.erase σ, A σ σ' * G σ') =
        (1 + A σ σ / n) * G σ + (1 / n) * ∑ σ' ∈ Finset.univ.erase σ, A σ σ' * G σ' := by ring
    rw [hEq]
    exact add_nonneg (mul_nonneg (hDiag σ) (hG σ)) (mul_nonneg (by positivity) hOff)
  exact add_nonneg (mul_nonneg (div_nonneg hqNext hqCur.le) hInner) (hΔ σ)

/-- **Exact Normalized Clipped-Ghost Increment Identity (Zero Static Ghost Drift!)**:
    Defining `g_k(σ) = G_k(σ) / (M * q_k)` and `g_{k+1}(σ) = G_{k+1}(σ) / (M * q_{k+1})`,
    the ratio `q_{k+1} / q_k` cancels IDENTICALLY, yielding:
    ```
      g_{k+1}(σ) - g_k(σ) = (1 / n) * ∑ σ', A σ σ' * g_k(σ') + Δ_clip(σ) / (M * q_{k+1})
    ```
    with ZERO uncompensated ghost drift! -/
theorem ghost_normalized_diff_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) {n M qCur qNext : ℝ} (G Δclip : ι → ℝ)
    (hM : M ≠ 0) (hqCur : qCur ≠ 0) (hqNext : qNext ≠ 0) (σ : ι) :
    ghostStep A n qCur qNext G Δclip σ / (M * qNext) - G σ / (M * qCur) =
      (1 / n) * (∑ σ' : ι, A σ σ' * (G σ' / (M * qCur))) + Δclip σ / (M * qNext) := by
  unfold ghostStep
  have hFactor : ∑ σ' : ι, A σ σ' * (G σ' / (M * qCur)) =
      (∑ σ' : ι, A σ σ' * G σ') / (M * qCur) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ' _ => by ring
  rw [hFactor]
  field_simp [hM, hqCur, hqNext]
  ring

/-! ### 5. Exact Bennett Supermartingale Tail Bounds for Lemmas 4.5(i) & 4.6 -/

/-- Elementary numerical inequality `e / 9 < exp (-1)` (since `exp 2 < 8 < 9`). -/
lemma exp_one_div_nine_lt_exp_neg_one :
    Real.exp 1 / 9 < Real.exp (-1) := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hsq : Real.exp 1 * Real.exp 1 < 9 := by nlinarith [Real.exp_pos 1]
  rw [Real.exp_neg, div_lt_iff₀ (by norm_num : (0 : ℝ) < 9), inv_mul_eq_div, lt_div_iff₀ (Real.exp_pos 1)]
  linarith

/-- **Lemma 4.5(i) Core Bennett Exponential Supermartingale Tail**:
    On any finite probability space carrying a filtration `ℱ` and adapted process `X` with
    nonnegative increments `0 ≤ X_{k+1} - X_k ≤ 1 / R₀` (`X_0 = 0`), when `C₀ ≥ 20`, `R₀ * η₁ ≥ 200`,
    and `n ≥ 2`, the Bennett tail
    `P(X_N ≥ 9 * C₀ * η₁ * ln n ∧ ∑_{k < N} E[ΔX_k | ℱ_k] ≤ C₀ * η₁ * ln n)`
    is unconditionally bounded by `n ^ (-1500 : ℝ)`! -/
theorem lem_low_slope_band2_tail {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (ℱ : FinProbSpace.FinFiltration Ω) (N : ℕ)
    (X : ℕ → Ω → ℝ) {R₀ C₀ η₁ : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hR₀ : 0 < R₀) (hC₀ : 20 ≤ C₀) (hη₁ : 0 < η₁) (hRη : 200 ≤ R₀ * η₁)
    (hX0 : ∀ ω, X 0 ω = 0)
    (hAdapt : ∀ k ≤ N, FinProbSpace.IsMeasurable ℱ k (X k))
    (hStepNN : ∀ k < N, ∀ ω, 0 ≤ X (k + 1) ω - X k ω)
    (hStepLe : ∀ k < N, ∀ ω, X (k + 1) ω - X k ω ≤ 1 / R₀) :
    let m : ℕ → Ω → ℝ := fun k => μ.condExp ℱ k (fun ω' => X (k + 1) ω' - X k ω')
    μ.probOf (fun ω =>
        9 * C₀ * η₁ * Real.log (n : ℝ) ≤ X N ω ∧
        ∑ k ∈ Finset.range N, m k ω ≤ C₀ * η₁ * Real.log (n : ℝ)) ≤
      (n : ℝ) ^ (-1500 : ℝ) := by
  intro m
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set μ₀ := C₀ * η₁ * Real.log (n : ℝ)
  set L₀ := 9 * μ₀
  have hμPos : 0 < μ₀ := by positivity
  have hBen := μ.bennett_nonneg_supermartingale ℱ N X hX0 hAdapt (B := 1 / R₀)
    (one_div_pos.mpr hR₀) hStepNN hStepLe (μ₀ := μ₀) (L₀ := L₀) hμPos (by linarith)
  have hEqGoal : (fun ω => 9 * C₀ * η₁ * Real.log (n : ℝ) ≤ X N ω ∧ ∑ k ∈ Finset.range N, m k ω ≤ C₀ * η₁ * Real.log (n : ℝ)) =
      (fun ω => L₀ ≤ X N ω ∧ ∑ k ∈ Finset.range N, m k ω ≤ μ₀) := by
    ext ω; dsimp only [L₀, μ₀]; ring_nf
  rw [hEqGoal]
  refine le_trans hBen ?_
  have hRatio : L₀ / μ₀ = 9 := by dsimp only [L₀]; field_simp [hμPos.ne']
  have hLdivB : L₀ / (1 / R₀) = 9 * R₀ * μ₀ := by dsimp only [L₀]; field_simp [hR₀.ne']
  rw [hRatio, hLdivB]
  have hLog9 : (2 : ℝ) ≤ Real.log 9 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hR0m : 4000 * Real.log (n : ℝ) ≤ R₀ * μ₀ := by
    dsimp only [μ₀]
    have h1 : 4000 ≤ C₀ * (R₀ * η₁) := by nlinarith
    have hEq : R₀ * (C₀ * η₁ * Real.log (n : ℝ)) = (C₀ * (R₀ * η₁)) * Real.log (n : ℝ) := by ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right h1 hLogPos.le
  have hExpIneq : 9 * R₀ * μ₀ * (1 - Real.log 9) ≤ -1500 * Real.log (n : ℝ) := by
    have hNeg : 1 - Real.log 9 ≤ -1 := by linarith
    have hPos : 0 ≤ 9 * (R₀ * μ₀) := by positivity
    have h1 : 9 * R₀ * μ₀ * (1 - Real.log 9) ≤ -(9 * (R₀ * μ₀)) := by nlinarith
    linarith
  calc Real.exp (9 * R₀ * μ₀ * (1 - Real.log 9))
      ≤ Real.exp (-1500 * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hExpIneq
    _ = (n : ℝ) ^ (-1500 : ℝ) := by
        rw [Real.rpow_def_of_pos hnPos]; congr 1; ring

/-- **Lemma 4.6 Core Bennett Cone-Placed Tail**:
    For adapted `{0, 1}`-valued increments (`Z_0 = 0`), whenever `0 < μ_tot < K₀`,
    `P(Z_N ≥ K₀ ∧ ∑_{k < N} E[ΔZ_k | ℱ_k] ≤ μ_tot) ≤ (e * μ_tot / K₀) ^ K₀`! -/
theorem lem_cone_placed_tail {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (ℱ : FinProbSpace.FinFiltration Ω) (N : ℕ)
    (Z : ℕ → Ω → ℝ) {μ_tot K₀ : ℝ}
    (hμ : 0 < μ_tot) (hK : μ_tot < K₀)
    (hZ0 : ∀ ω, Z 0 ω = 0)
    (hAdapt : ∀ k ≤ N, FinProbSpace.IsMeasurable ℱ k (Z k))
    (hStepNN : ∀ k < N, ∀ ω, 0 ≤ Z (k + 1) ω - Z k ω)
    (hStepLe : ∀ k < N, ∀ ω, Z (k + 1) ω - Z k ω ≤ 1) :
    let m : ℕ → Ω → ℝ := fun k => μ.condExp ℱ k (fun ω' => Z (k + 1) ω' - Z k ω')
    μ.probOf (fun ω => K₀ ≤ Z N ω ∧ ∑ k ∈ Finset.range N, m k ω ≤ μ_tot) ≤
      (Real.exp 1 * μ_tot / K₀) ^ K₀ := by
  intro m
  have hKpos : 0 < K₀ := lt_trans hμ hK
  have hBen := μ.bennett_nonneg_supermartingale ℱ N Z hZ0 hAdapt (B := 1) zero_lt_one
    hStepNN hStepLe (μ₀ := μ_tot) (L₀ := K₀) hμ hK
  refine le_trans hBen ?_
  have hBasePos : 0 < Real.exp 1 * μ_tot / K₀ := by positivity
  rw [Real.rpow_def_of_pos hBasePos, div_one]
  apply Real.exp_le_exp.mpr
  have hLogBase : Real.log (Real.exp 1 * μ_tot / K₀) = 1 - Real.log (K₀ / μ_tot) := by
    rw [Real.log_div (mul_pos (Real.exp_pos 1) hμ).ne' hKpos.ne',
        Real.log_mul (Real.exp_pos 1).ne' hμ.ne', Real.log_exp,
        Real.log_div hKpos.ne' hμ.ne']
    ring
  rw [hLogBase]
  ring_nf
  exact le_rfl

/-! ### 6. Joint Pre/Post-Closure Riccati Barrier Freezing (Lemma 4.4(ii)) -/

/-- Jointly frozen Band-2 Riccati difference sequence `X_k = R_k - U_k` stopped at `τ_cl`
    (`τ_cl = min(τ_L, τ_exit(C))`, where `τ_L = min{k : |S_k ∩ L| = 2}`):
    - `X_0 = R_0 - U_0`,
    - `X_{k+1} = R_{k+1} - U_{k+1}` if `k + 1 < τ_cl`, and `X_k` once `τ_cl ≤ k + 1`. -/
def frozenRiccatiDiff (R U : ℕ → ℝ) (τ_cl : ℕ) : ℕ → ℝ
  | 0 => R 0 - U 0
  | k + 1 => if k + 1 < τ_cl then R (k + 1) - U (k + 1) else frozenRiccatiDiff R U τ_cl k

/-- **Jointly Frozen Band-2 Riccati Barrier Soundness (`frozen_riccati_barrier_pre_and_post_closure`, Lemma 4.4(ii))**:
    Resolves the post-closure barrier drift issue where freezing `R̃_k` alone while `U_k` continues
    evolving (and can decay with `v_{C,σ}(t_k)`) could allow `R̃_k - U_k` to rise after line closure:
    1. **Pre-closure exactness**: for every `k < τ_cl`, `frozenRiccatiDiff R U τ_cl k = R k - U k`;
    2. **Post-closure zero increment**: for every `k` with `τ_cl ≤ k + 1` (both on the closure step
       `k + 1 = τ_cl` and all subsequent steps `τ_cl ≤ k`), the increment is identically `0`;
    3. **Global nonpositivity**: if `1 ≤ τ_cl` and `R j - U j ≤ 0` for all `j < τ_cl`, then
       `frozenRiccatiDiff R U τ_cl k ≤ 0` for **all** `k : ℕ` (never crossing `0` after closure),
       while on `τ_cl ≤ k` the open-point count satisfies `openCount k = 0 ≤ 1.60 * q_L` trivially;
    4. **Pre-closure one-step conditional drift shift**: on a finite probability space `(Ω, μ)`,
       at any step `k` on an event `H_pre` where `k < τ_cl ω`, the difference between the frozen
       one-step increment and the unclosed clipped increment `(R_clip (k + 1) ω - R k ω) - (U (k + 1) - U k)`
       vanishes unless `τ_cl ω = k + 1` (assuming `R (k + 1) ω = R_clip (k + 1) ω` when `k + 1 < τ_cl ω`),
       bounding the conditional expectation shift by `μ.probOf (H_pre ∧ τ_cl = k + 1) * M_step`! -/
theorem frozen_riccati_barrier_pre_and_post_closure {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (R R_clip : ℕ → Ω → ℝ) (U : ℕ → ℝ) (τ_cl : Ω → ℕ) :
    (∀ ω k, k < τ_cl ω → frozenRiccatiDiff (fun j => R j ω) U (τ_cl ω) k = R k ω - U k) ∧
    (∀ ω k, τ_cl ω ≤ k + 1 →
      frozenRiccatiDiff (fun j => R j ω) U (τ_cl ω) (k + 1) -
        frozenRiccatiDiff (fun j => R j ω) U (τ_cl ω) k = 0) ∧
    (∀ ω, 1 ≤ τ_cl ω → (∀ j < τ_cl ω, R j ω - U j ≤ 0) →
      ∀ k, frozenRiccatiDiff (fun j => R j ω) U (τ_cl ω) k ≤ 0) ∧
    (∀ (k : ℕ) (H_pre : Ω → Prop) (M_step : ℝ),
      0 ≤ M_step →
      (∀ ω, H_pre ω → k < τ_cl ω) →
      (∀ ω, H_pre ω → k + 1 < τ_cl ω → R (k + 1) ω = R_clip (k + 1) ω) →
      (∀ ω, H_pre ω → τ_cl ω = k + 1 →
        |(R_clip (k + 1) ω - R k ω) - (U (k + 1) - U k)| ≤ M_step) →
      |μ.expect (fun ω =>
        if H_pre ω then
          (frozenRiccatiDiff (fun j => R j ω) U (τ_cl ω) (k + 1) -
            frozenRiccatiDiff (fun j => R j ω) U (τ_cl ω) k) -
          ((R_clip (k + 1) ω - R k ω) - (U (k + 1) - U k))
        else 0)| ≤
      μ.probOf (fun ω => H_pre ω ∧ τ_cl ω = k + 1) * M_step) := by
  classical
  have hPre : ∀ ω k, k < τ_cl ω →
      frozenRiccatiDiff (fun j => R j ω) U (τ_cl ω) k = R k ω - U k := by
    intro ω k
    induction k with
    | zero => intro _; rfl
    | succ j _ =>
      intro hj
      unfold frozenRiccatiDiff
      rw [if_pos hj]
  have hZeroInc : ∀ ω k, τ_cl ω ≤ k + 1 →
      frozenRiccatiDiff (fun j => R j ω) U (τ_cl ω) (k + 1) -
        frozenRiccatiDiff (fun j => R j ω) U (τ_cl ω) k = 0 := by
    intro ω k hge
    have hNot : ¬ (k + 1 < τ_cl ω) := by omega
    change (if k + 1 < τ_cl ω then R (k + 1) ω - U (k + 1)
      else frozenRiccatiDiff (fun j => R j ω) U (τ_cl ω) k) -
        frozenRiccatiDiff (fun j => R j ω) U (τ_cl ω) k = 0
    rw [if_neg hNot, sub_self]
  have hGlobalNP : ∀ ω, 1 ≤ τ_cl ω → (∀ j < τ_cl ω, R j ω - U j ≤ 0) →
      ∀ k, frozenRiccatiDiff (fun j => R j ω) U (τ_cl ω) k ≤ 0 := by
    intro ω hτ1 hAllPre k
    induction k with
    | zero => exact hAllPre 0 hτ1
    | succ j _ =>
      by_cases hlt : j + 1 < τ_cl ω
      · rw [hPre ω (j + 1) hlt]
        exact hAllPre (j + 1) hlt
      · have hEq := hZeroInc ω j (by omega)
        linarith
  refine ⟨hPre, hZeroInc, hGlobalNP, ?_⟩
  intro k H_pre M_step hM0 hHpre hAgree hBnd
  let diffFn : Ω → ℝ := fun ω =>
    if H_pre ω then
      (frozenRiccatiDiff (fun j => R j ω) U (τ_cl ω) (k + 1) -
        frozenRiccatiDiff (fun j => R j ω) U (τ_cl ω) k) -
      ((R_clip (k + 1) ω - R k ω) - (U (k + 1) - U k))
    else 0
  have hPointAbs : ∀ ω : Ω,
      |diffFn ω| ≤ (if H_pre ω ∧ τ_cl ω = k + 1 then (1 : ℝ) else 0) * M_step := by
    intro ω
    dsimp only [diffFn]
    by_cases hH : H_pre ω
    · have hkLt : k < τ_cl ω := hHpre ω hH
      have hkVal := hPre ω k hkLt
      by_cases hCl : τ_cl ω = k + 1
      · have hZero := hZeroInc ω k (by omega)
        rw [if_pos hH, if_pos ⟨hH, hCl⟩, one_mul, hZero, zero_sub, abs_neg]
        exact hBnd ω hH hCl
      · have hk1Lt : k + 1 < τ_cl ω := by omega
        have hk1Val := hPre ω (k + 1) hk1Lt
        have hEqR := hAgree ω hH hk1Lt
        have hSubZero :
            (frozenRiccatiDiff (fun j => R j ω) U (τ_cl ω) (k + 1) -
              frozenRiccatiDiff (fun j => R j ω) U (τ_cl ω) k) -
            ((R_clip (k + 1) ω - R k ω) - (U (k + 1) - U k)) = 0 := by
          rw [hk1Val, hkVal, hEqR]
          ring
        rw [if_pos hH, if_neg (fun h => hCl h.2), zero_mul, hSubZero, abs_zero]
    · rw [if_neg hH, if_neg (fun h => hH h.1), zero_mul, abs_zero]
  calc |μ.expect diffFn|
      = |∑ ω : Ω, μ.prob ω * diffFn ω| := rfl
    _ ≤ ∑ ω : Ω, |μ.prob ω * diffFn ω| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω : Ω, μ.prob ω * |diffFn ω| := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [abs_mul, abs_of_nonneg (μ.prob_nonneg ω)]
    _ ≤ ∑ ω : Ω, μ.prob ω * ((if H_pre ω ∧ τ_cl ω = k + 1 then (1 : ℝ) else 0) * M_step) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hPointAbs ω) (μ.prob_nonneg ω)
    _ = (∑ ω : Ω, if H_pre ω ∧ τ_cl ω = k + 1 then μ.prob ω else 0) * M_step := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : H_pre ω ∧ τ_cl ω = k + 1 <;> simp [h] <;> ring
    _ = μ.probOf (fun ω => H_pre ω ∧ τ_cl ω = k + 1) * M_step := by
        unfold FinProbSpace.probOf
        congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs <;> rfl

end NoThreeInLine.Process
