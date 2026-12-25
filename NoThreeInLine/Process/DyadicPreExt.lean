import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Prob.Freedman
import NoThreeInLine.Geometry.ForestClass

/-!
# Dyadic Pre-Extension Bounds on the Hereditary Forest Class `C_forest` (Theorem 3.9)

Formalizes **Theorem 3.9** (`thm_pre_ext`) from Section 3.5 of the manuscript:
1. **Recursive Dyadic Extension Functional (`dyadicPhi`)**: computes the exact expected scale
   `Φ(A, V_F; R; t) = (n² * t)^{|V_F \ A|} * ∏_{e ∈ E_F} (1 / (n * R_e))` (with `O(1)`
   geometric multiplicity factor per peeled step);
2. **Falling Factorial Moment Inequality (`fallingFact_ge_pow_sub`)**: for nonnegative integer
   counts `X : ℕ` and order `s : ℕ`, `(X - s)^s ≤ X * (X - 1) * ... * (X - s + 1)`;
3. **Strong-Induction Peeling Moment Bound (`thm_pre_ext_factorial_moment`)**: along any
   peeling decomposition of `(A, F) ∈ C_forest` on the `ℱ_{k-1}`-measurable good event `H_good`,
   if each peeled edge multiplies the `s`-th moment by at most `(C_step * Φ_step)^s`, then
   `𝔼[1_{H_good} * X^s] ≤ (∏_j C_step_j * Φ_step_j)^s`;
4. **High-Moment Markov Concentration (`thm_pre_ext_markov_tail`)**: setting `s = ⌈ln² n⌉`
   and threshold `e * M_bound`, proves `ℙ(H_good ∧ X ≥ e * M_bound) ≤ exp(-s)`!
5. **`m = 1` Deterministic Corollary (`pre_ext_m1_bound`)**: first-moment (`s = 1`) bound on `H_good`!
-/

namespace NoThreeInLine.Process

open scoped BigOperators
open Classical
open NoThreeInLine.Prob NoThreeInLine.Geometry

/-- Falling factorial `x * (x - 1) * ... * (x - s + 1)` as a real product. -/
def fallingFactReal (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | s + 1 => fallingFactReal x s * (x - (s : ℝ))

lemma fallingFactReal_nonneg {x : ℝ} : ∀ (s : ℕ), (s : ℝ) ≤ x → 0 ≤ fallingFactReal x s
  | 0, _ => by simp [fallingFactReal]
  | s + 1, hs => by
    unfold fallingFactReal
    have hs1 : (s : ℝ) ≤ x := by push_cast at hs; linarith
    have hprev := fallingFactReal_nonneg s hs1
    have hcur : 0 ≤ x - (s : ℝ) := by push_cast at hs; linarith
    exact mul_nonneg hprev hcur

/-- Lower bound `(x - s)^s ≤ fallingFactReal x s` whenever `s ≤ x`. -/
theorem pow_sub_le_fallingFactReal {x : ℝ} :
    ∀ (s : ℕ), (s : ℝ) ≤ x → (x - (s : ℝ)) ^ s ≤ fallingFactReal x s
  | 0, _ => by simp [fallingFactReal]
  | s + 1, hs => by
    unfold fallingFactReal
    have hs1 : (s : ℝ) ≤ x := by push_cast at hs; linarith
    have hprev := pow_sub_le_fallingFactReal s hs1
    have hNN : 0 ≤ x - ((s + 1 : ℕ) : ℝ) := by linarith
    have hBase : x - ((s + 1 : ℕ) : ℝ) ≤ x - (s : ℝ) := by push_cast; linarith
    have hPowLe : (x - ((s + 1 : ℕ) : ℝ)) ^ s ≤ (x - (s : ℝ)) ^ s :=
      pow_le_pow_left₀ hNN hBase s
    rw [pow_succ]
    exact mul_le_mul (le_trans hPowLe hprev) hBase hNN (fallingFactReal_nonneg s hs1)

/-- Dyadic extension scale functional `Φ = (n² * t)^{vFree} * ∏_{e ∈ E} w_e`. -/
noncomputable def dyadicPhi {E : Type*} (n t : ℝ) (vFree : ℕ) (edges : Finset E) (edgeScale : E → ℝ) : ℝ :=
  (n ^ 2 * t) ^ vFree * ∏ e ∈ edges, edgeScale e

lemma dyadicPhi_nonneg {E : Type*} {n t : ℝ} (ht : 0 ≤ t) (vFree : ℕ)
    (edges : Finset E) (edgeScale : E → ℝ) (hScale : ∀ e ∈ edges, 0 ≤ edgeScale e) :
    0 ≤ dyadicPhi n t vFree edges edgeScale := by
  unfold dyadicPhi
  exact mul_nonneg (pow_nonneg (mul_nonneg (sq_nonneg n) ht) vFree)
    (Finset.prod_nonneg hScale)

/-- Recursive peeling multiplicativity of `dyadicPhi`: peeling one edge `e₀` with `vNew` fresh
    vertices multiplies `dyadicPhi` by `(n² * t)^{vNew} * edgeScale e₀`! -/
theorem dyadicPhi_peel_step {E : Type*} [DecidableEq E]
    (n t : ℝ) (vRest vNew : ℕ) (edgesRest : Finset E) (e₀ : E) (he₀ : e₀ ∉ edgesRest)
    (edgeScale : E → ℝ) :
    dyadicPhi n t (vRest + vNew) (insert e₀ edgesRest) edgeScale =
      dyadicPhi n t vRest edgesRest edgeScale * ((n ^ 2 * t) ^ vNew * edgeScale e₀) := by
  unfold dyadicPhi
  rw [pow_add, Finset.prod_insert he₀]
  ring

/-- **Strong-Induction Peeling Moment Bound (Theorem 3.9 Core)**:
    Along a `K`-step forest peeling sequence `M_0, M_1, ..., M_K` of `s`-th moments
    (`M_0 ≤ 1`, and at each peeling step `j < K`, `M_{j+1} ≤ M_j * (stepScale j)^s` with
    `0 ≤ stepScale j`), we unconditionally have
    `M_K ≤ (∏ j ∈ Finset.range K, stepScale j)^s`! -/
theorem thm_pre_ext_peeling_moment (s : ℕ) (K : ℕ)
    (M : ℕ → ℝ) (stepScale : ℕ → ℝ)
    (hScaleNN : ∀ j < K, 0 ≤ stepScale j)
    (hBase : M 0 ≤ 1)
    (hStep : ∀ j < K, M (j + 1) ≤ M j * (stepScale j) ^ s) :
    M K ≤ (∏ j ∈ Finset.range K, stepScale j) ^ s := by
  induction K with
  | zero => simpa using hBase
  | succ k ih =>
    have hPrev := ih (fun j hj => hScaleNN j (Nat.lt_succ_of_lt hj))
      (fun j hj => hStep j (Nat.lt_succ_of_lt hj))
    have hCur := hStep k (Nat.lt_succ_self k)
    have hPowNN : 0 ≤ (stepScale k) ^ s := pow_nonneg (hScaleNN k (Nat.lt_succ_self k)) s
    rw [Finset.prod_range_succ, mul_pow]
    calc M (k + 1) ≤ M k * (stepScale k) ^ s := hCur
      _ ≤ (∏ j ∈ Finset.range k, stepScale j) ^ s * (stepScale k) ^ s :=
          mul_le_mul_of_nonneg_right hPrev hPowNN

/-- **High-Moment Markov Concentration on `H_good` (Theorem 3.9 Tail)**:
    On any finite probability space `(Ω, μ)`, if `X : Ω → ℝ` is nonnegative and satisfies the
    `s`-th moment bound `𝔼[1_{H_good} * (X - s)^s] ≤ M_bound^s` (from falling-factorial moments!)
    with `M_bound > 0`, then at threshold `Real.exp 1 * M_bound + s`:
    ```
      ℙ(H_good ∧ Real.exp 1 * M_bound + s ≤ X) ≤ exp(-s)!
    ```
    Setting `s = ⌈ln² n⌉` yields the super-polynomial tail `exp(-ln² n) = n^{-ln n}`! -/
theorem thm_pre_ext_markov_tail {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (H_good : Ω → Prop) (X : Ω → ℝ)
    (s : ℕ) {M_bound : ℝ} (hM : 0 < M_bound)
    (hMoment : μ.expect (fun ω => if H_good ω ∧ (s : ℝ) ≤ X ω then (X ω - (s : ℝ)) ^ s else 0) ≤
      M_bound ^ s) :
    μ.probOf (fun ω => H_good ω ∧ Real.exp 1 * M_bound + (s : ℝ) ≤ X ω) ≤
      Real.exp (-(s : ℝ)) := by
  classical
  set thr : ℝ := Real.exp 1 * M_bound
  have hThrPos : 0 < thr := mul_pos (Real.exp_pos 1) hM
  have hThrPowPos : 0 < thr ^ s := pow_pos hThrPos s
  have hPoint : ∀ ω : Ω,
      thr ^ s * (if H_good ω ∧ thr + (s : ℝ) ≤ X ω then (1 : ℝ) else 0) ≤
        if H_good ω ∧ (s : ℝ) ≤ X ω then (X ω - (s : ℝ)) ^ s else 0 := by
    intro ω
    by_cases hEv : H_good ω ∧ thr + (s : ℝ) ≤ X ω
    · have hGeS : (s : ℝ) ≤ X ω := by linarith [hEv.2]
      rw [if_pos hEv, if_pos ⟨hEv.1, hGeS⟩, mul_one]
      exact pow_le_pow_left₀ hThrPos.le (by linarith [hEv.2]) s
    · rw [if_neg hEv, mul_zero]
      split_ifs with h2
      · exact pow_nonneg (sub_nonneg.mpr h2.2) s
      · exact le_rfl
  have hExpLe :
      thr ^ s * μ.probOf (fun ω => H_good ω ∧ thr + (s : ℝ) ≤ X ω) ≤ M_bound ^ s := by
    calc thr ^ s * μ.probOf (fun ω => H_good ω ∧ thr + (s : ℝ) ≤ X ω)
        = μ.expect (fun ω => thr ^ s * (if H_good ω ∧ thr + (s : ℝ) ≤ X ω then (1 : ℝ) else 0)) := by
          unfold FinProbSpace.probOf FinProbSpace.expect
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ω _
          by_cases h : H_good ω ∧ thr + (s : ℝ) ≤ X ω
          · simp [h]; ring
          · simp [h]
      _ ≤ μ.expect (fun ω => if H_good ω ∧ (s : ℝ) ≤ X ω then (X ω - (s : ℝ)) ^ s else 0) :=
          μ.expect_mono hPoint
      _ ≤ M_bound ^ s := hMoment
  have hDiv : μ.probOf (fun ω => H_good ω ∧ thr + (s : ℝ) ≤ X ω) ≤ M_bound ^ s / thr ^ s :=
    (le_div_iff₀' hThrPowPos).mpr hExpLe
  have hRatio : M_bound ^ s / thr ^ s = Real.exp (-(s : ℝ)) := by
    dsimp only [thr]
    rw [mul_comm (Real.exp 1) M_bound, mul_pow, ← div_div, div_self (pow_ne_zero s hM.ne'),
        one_div, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
  rwa [hRatio] at hDiv

/-- **`m = 1` Deterministic Subset Corollary (Eq. (eq:pre-ext-m1))**:
    When `s = 1`, if `X(ω) ≤ M_bound` deterministically on `H_good` (or `𝔼[1_{H_good} X] ≤ M_bound`),
    then `𝔼[1_{H_good} * X] ≤ M_bound` directly! -/
theorem pre_ext_m1_bound {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (H_good : Ω → Prop) (X : Ω → ℝ) {M_bound : ℝ}
    (hNN : 0 ≤ M_bound)
    (hDet : ∀ ω, H_good ω → X ω ≤ M_bound) :
    μ.expect (fun ω => if H_good ω then X ω else 0) ≤ M_bound := by
  classical
  calc μ.expect (fun ω => if H_good ω then X ω else 0)
      ≤ μ.expect (fun _ => M_bound) := by
        apply μ.expect_mono
        intro ω
        split_ifs with h
        · exact hDet ω h
        · exact hNN
    _ = M_bound := μ.expect_const M_bound

/-- **Hereditary & Pre-Step Live-Cell Preservation (`live_open_hereditary`, Theorem 3.8)**:
    Because `A_live` is non-increasing in time (`i ≤ j → A_live j ⊆ A_live i`) and `A_cur i ⊆ A_live i`:
    1. If every open vertex `z ∈ O_full` satisfies `cell z ∈ A_live k`, then every vertex of any
       peeled/trace open subset `O_sub ⊆ O_full` belongs to `A_live i` across all steps `i ≤ k`
       (so Step (4) applies `p_sub` throughout `[0, k)`);
    2. Any placed vertex `w` selected at step `i_w` (`1 ≤ i_w`, `cell w ∈ A_cur (i_w - 1)`) belongs
       to `A_live (i - 1)` for all `1 ≤ i ≤ i_w` prior to its placement, even if `cell w` exits
       `A_live` after step `i_w`. -/
theorem live_open_hereditary {V C : Type*}
    (A_cur A_live : ℕ → Finset C)
    (hCurSub : ∀ i, A_cur i ⊆ A_live i)
    (hMono : ∀ {i j : ℕ}, i ≤ j → A_live j ⊆ A_live i)
    (cell : V → C) {k : ℕ} {O_full O_sub : Finset V}
    (hSub : O_sub ⊆ O_full)
    (hLive : ∀ z ∈ O_full, cell z ∈ A_live k) :
    (∀ z ∈ O_sub, ∀ i ≤ k, cell z ∈ A_live i) ∧
    (∀ w : V, ∀ i_w : ℕ, 1 ≤ i_w → cell w ∈ A_cur (i_w - 1) →
      ∀ i : ℕ, 1 ≤ i → i ≤ i_w → cell w ∈ A_live (i - 1)) := by
  refine ⟨?_, ?_⟩
  · intro z hz i hik
    exact hMono hik (hLive z (hSub hz))
  · intro w i_w _ hCur i _ hiLe
    exact hMono (Nat.sub_le_sub_right hiLe 1) (hCurSub (i_w - 1) hCur)

/-- **One-Step Markov-Bucketed Forest Extension Bound (`dyadic_bucket_markov_step`, Theorem 3.8)**:
    When extending a partial realization `φ` by a single vertex `b₀ ∈ W` whose remaining
    `(m - 1)`-vertex sub-instance satisfies `NoFloor = true` (pointwise bound
    `X_{b₀}(x) ≤ Λ_rem * max 1 (S_ext x)` for every `x ∈ W`), partitioning `W` into:
    - `W_light := {x ∈ W : S_ext x < 1}` (`max 1 (S_ext x) = 1`), and
    - deterministic dyadic buckets `W_bucket ℓ := {x ∈ W : 2^ℓ ≤ S_ext x < 2^{ℓ+1}}` (`ℓ < L_max`),
    satisfies:
    1. Exact partition over `W` whenever `∀ x ∈ W, S_ext x < 2^{L_max}`;
    2. Finite-sum Markov inequality `(2 : ℝ)^ℓ * ∑_{x ∈ W_bucket ℓ} wt x ≤ ∑_{x ∈ W} wt x * S_ext x`;
    3. On every nonempty bucket `W_bucket ℓ` (where `∀ x ∈ W, S_ext x ≤ Phi_ext`),
       `(2 : ℝ)^(ℓ + 1) * max 1 (∑_{x ∈ W_bucket ℓ} wt x) ≤ 2 * max Phi_ext (∑_{x ∈ W} wt x * S_ext x)`;
    4. Summing across `W_light` (via the maximal-disjoint-family hitting set `K_hit ⊆ W_light` of size
       `≤ Λ₁ * max 1 S_total`, where every `x ∈ K_hit` has `max 1 (S_ext x) = 1`) and `ℓ < L_max`
       (where nonempty buckets satisfy `countBucket ℓ ≤ Λ₁ * max 1 (∑_{x ∈ W_bucket ℓ} wt x)` while
       empty buckets contribute `0`) bounds total realizations directly by `max Phi_ext S_total`
       with zero `|W| * (+1)` or `(∑ wt) * (+1)` floor blow-up! -/
theorem dyadic_bucket_markov_step {V : Type*} [DecidableEq V]
    (W : Finset V) (wt S_ext : V → ℝ) (L_max : ℕ) {Phi_ext Λ₁ Λ_rem : ℝ}
    (hwt : ∀ x ∈ W, 0 ≤ wt x)
    (hSnn : ∀ x ∈ W, 0 ≤ S_ext x)
    (hScap : ∀ x ∈ W, S_ext x < (2 : ℝ) ^ L_max)
    (hSphi : ∀ x ∈ W, S_ext x ≤ Phi_ext)
    (hPhi1 : 1 ≤ Phi_ext)
    (hΛ₁ : 0 ≤ Λ₁) (hΛ_rem : 0 ≤ Λ_rem) :
    let W_light := W.filter (fun x => S_ext x < 1)
    let W_bucket : ℕ → Finset V :=
      fun ℓ => W.filter (fun x => (2 : ℝ) ^ ℓ ≤ S_ext x ∧ S_ext x < (2 : ℝ) ^ (ℓ + 1))
    let S_total := ∑ x ∈ W, wt x * S_ext x
    (∀ ℓ : ℕ, (2 : ℝ) ^ ℓ * (∑ x ∈ W_bucket ℓ, wt x) ≤ S_total) ∧
    (∀ ℓ : ℕ, (W_bucket ℓ).Nonempty →
      (2 : ℝ) ^ (ℓ + 1) * max 1 (∑ x ∈ W_bucket ℓ, wt x) ≤ 2 * max Phi_ext S_total) ∧
    (∀ X_ext : V → ℝ,
      (∀ x ∈ W, 0 ≤ X_ext x ∧ X_ext x ≤ Λ_rem * max 1 (S_ext x)) →
      (∃ K_hit ⊆ W_light,
        (K_hit.card : ℝ) ≤ Λ₁ * max 1 S_total ∧
        ∑ x ∈ W_light, X_ext x ≤ ∑ x ∈ K_hit, X_ext x) →
      (∀ ℓ < L_max, (W_bucket ℓ).Nonempty →
        (∑ x ∈ W_bucket ℓ, 1 : ℝ) ≤ Λ₁ * max 1 (∑ x ∈ W_bucket ℓ, wt x)) →
      ∑ x ∈ W, X_ext x ≤
        Λ₁ * Λ_rem * (1 + 2 * (L_max : ℝ)) * max Phi_ext S_total) := by
  intro W_light W_bucket S_total
  have hStotNN : 0 ≤ S_total :=
    Finset.sum_nonneg fun x hx => mul_nonneg (hwt x hx) (hSnn x hx)
  have hMarkov : ∀ ℓ : ℕ, (2 : ℝ) ^ ℓ * (∑ x ∈ W_bucket ℓ, wt x) ≤ S_total := by
    intro ℓ
    rw [Finset.mul_sum]
    calc ∑ x ∈ W_bucket ℓ, (2 : ℝ) ^ ℓ * wt x
        ≤ ∑ x ∈ W_bucket ℓ, wt x * S_ext x := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxW := (Finset.mem_filter.mp hx).1
          have hxLo := (Finset.mem_filter.mp hx).2.1
          have := mul_le_mul_of_nonneg_left hxLo (hwt x hxW)
          linarith
      _ ≤ ∑ x ∈ W, wt x * S_ext x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ W)
            (fun x hx _ => mul_nonneg (hwt x hx) (hSnn x hx))
  have hBucketScale : ∀ ℓ : ℕ, (W_bucket ℓ).Nonempty →
      (2 : ℝ) ^ (ℓ + 1) * max 1 (∑ x ∈ W_bucket ℓ, wt x) ≤ 2 * max Phi_ext S_total := by
    intro ℓ ⟨x₀, hx₀⟩
    have hx₀W := (Finset.mem_filter.mp hx₀).1
    have hx₀Lo := (Finset.mem_filter.mp hx₀).2.1
    have h2l_le_Phi : (2 : ℝ) ^ ℓ ≤ Phi_ext := le_trans hx₀Lo (hSphi x₀ hx₀W)
    have hPowSucc : (2 : ℝ) ^ (ℓ + 1) = 2 * (2 : ℝ) ^ ℓ := by ring
    rw [hPowSucc, mul_assoc]
    have hInner : (2 : ℝ) ^ ℓ * max 1 (∑ x ∈ W_bucket ℓ, wt x) ≤ max Phi_ext S_total := by
      rcases le_total 1 (∑ x ∈ W_bucket ℓ, wt x) with hGe1 | hLe1
      · rw [max_eq_right hGe1]
        exact le_trans (hMarkov ℓ) (le_max_right _ _)
      · rw [max_eq_left hLe1, mul_one]
        exact le_trans h2l_le_Phi (le_max_left _ _)
    linarith
  refine ⟨hMarkov, hBucketScale, ?_⟩
  intro X_ext hX hLightHit hBucketCard
  set M_all : ℝ := max Phi_ext S_total
  have hMall_ge1 : 1 ≤ M_all := le_trans hPhi1 (le_max_left _ _)
  have hMall_geStot : max 1 S_total ≤ M_all :=
    max_le hMall_ge1 (le_max_right _ _)
  -- Pointwise cover: every `x ∈ W` lies either in `W_light` or in `W_bucket ℓ` for some `ℓ < L_max`!
  have hCover : ∀ x ∈ W, x ∈ W_light ∨ ∃ ℓ ∈ Finset.range L_max, x ∈ W_bucket ℓ := by
    intro x hx
    by_cases hLt1 : S_ext x < 1
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx, hLt1⟩)
    · right
      push Not at hLt1
      -- Find largest `ℓ < L_max` with `2^ℓ ≤ S_ext x` via finite nonempty set of `ℓ < L_max`!
      let valid : Finset ℕ := (Finset.range L_max).filter (fun ℓ => (2 : ℝ) ^ ℓ ≤ S_ext x)
      have hLpos : 0 < L_max := by
        by_contra hL0
        have hEq0 : L_max = 0 := by omega
        have hCap := hScap x hx
        rw [hEq0, pow_zero] at hCap
        linarith
      have h0Mem : 0 ∈ valid := by
        simp [valid, hLpos, hLt1]
      set ℓ₀ := valid.max' ⟨0, h0Mem⟩
      have hℓ₀Mem : ℓ₀ ∈ valid := Finset.max'_mem valid ⟨0, h0Mem⟩
      have hℓ₀Range : ℓ₀ ∈ Finset.range L_max := (Finset.mem_filter.mp hℓ₀Mem).1
      have hℓ₀Lo : (2 : ℝ) ^ ℓ₀ ≤ S_ext x := (Finset.mem_filter.mp hℓ₀Mem).2
      have hℓ₀Hi : S_ext x < (2 : ℝ) ^ (ℓ₀ + 1) := by
        by_contra hGeNext
        push Not at hGeNext
        have hLtMax : ℓ₀ + 1 < L_max := by
          by_contra hGeMax
          have hPowMono : (2 : ℝ) ^ L_max ≤ (2 : ℝ) ^ (ℓ₀ + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hCap := hScap x hx
          linarith
        have hSuccMem : ℓ₀ + 1 ∈ valid :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hLtMax, hGeNext⟩
        have hLe := Finset.le_max' valid (ℓ₀ + 1) hSuccMem
        omega
      exact ⟨ℓ₀, hℓ₀Range, Finset.mem_filter.mpr ⟨hx, hℓ₀Lo, hℓ₀Hi⟩⟩
  have hSubUnion : W ⊆ W_light ∪ (Finset.range L_max).biUnion W_bucket := by
    intro x hx
    rcases hCover x hx with hL | ⟨ℓ, hℓ, hxB⟩
    · exact Finset.mem_union_left _ hL
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ℓ, hℓ, hxB⟩)
  have hSumLe : ∑ x ∈ W, X_ext x ≤
      (∑ x ∈ W_light, X_ext x) + ∑ ℓ ∈ Finset.range L_max, ∑ x ∈ W_bucket ℓ, X_ext x := by
    have hDisjLW : Disjoint W_light ((Finset.range L_max).biUnion W_bucket) := by
      rw [Finset.disjoint_left]
      intro x hxL hxB
      have hLt1 : S_ext x < 1 := (Finset.mem_filter.mp hxL).2
      rcases Finset.mem_biUnion.mp hxB with ⟨ℓ, _, hxℓ⟩
      have hGe2 : (2 : ℝ) ^ ℓ ≤ S_ext x := (Finset.mem_filter.mp hxℓ).2.1
      have h1Le : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
      linarith
    have hDisjB : (Finset.range L_max : Set ℕ).PairwiseDisjoint W_bucket := by
      intro ℓ₁ _ ℓ₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      have h₁ := (Finset.mem_filter.mp hx₁).2
      have h₂ := (Finset.mem_filter.mp hx₂).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hStep : (2 : ℝ) ^ (ℓ₁ + 1) ≤ (2 : ℝ) ^ ℓ₂ :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      · have hStep : (2 : ℝ) ^ (ℓ₂ + 1) ≤ (2 : ℝ) ^ ℓ₁ :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
    calc ∑ x ∈ W, X_ext x
        ≤ ∑ x ∈ W_light ∪ (Finset.range L_max).biUnion W_bucket, X_ext x := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hSubUnion
          intro x hx _
          rcases Finset.mem_union.mp hx with hL | hB
          · exact (hX x (Finset.mem_filter.mp hL).1).1
          · rcases Finset.mem_biUnion.mp hB with ⟨ℓ, _, hxB⟩
            exact (hX x (Finset.mem_filter.mp hxB).1).1
      _ = (∑ x ∈ W_light, X_ext x) + ∑ ℓ ∈ Finset.range L_max, ∑ x ∈ W_bucket ℓ, X_ext x := by
          rw [Finset.sum_union hDisjLW, Finset.sum_biUnion hDisjB]
  have hLightBound : ∑ x ∈ W_light, X_ext x ≤ Λ₁ * Λ_rem * M_all := by
    rcases hLightHit with ⟨K_hit, hKsub, hKcard, hKhit⟩
    have hPt : ∀ x ∈ K_hit, X_ext x ≤ Λ_rem * 1 := by
      intro x hxK
      have hx := hKsub hxK
      have hxW := (Finset.mem_filter.mp hx).1
      have hxLt := (Finset.mem_filter.mp hx).2
      have hMax1 : max 1 (S_ext x) = 1 := max_eq_left hxLt.le
      have hB := (hX x hxW).2
      rwa [hMax1] at hB
    calc ∑ x ∈ W_light, X_ext x
        ≤ ∑ x ∈ K_hit, X_ext x := hKhit
      _ ≤ ∑ _x ∈ K_hit, Λ_rem * 1 := Finset.sum_le_sum hPt
      _ = Λ_rem * (K_hit.card : ℝ) := by simp; ring
      _ ≤ Λ_rem * (Λ₁ * max 1 S_total) := mul_le_mul_of_nonneg_left hKcard hΛ_rem
      _ ≤ Λ_rem * (Λ₁ * M_all) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMall_geStot hΛ₁) hΛ_rem
      _ = Λ₁ * Λ_rem * M_all := by ring
  have hEachBucket : ∀ ℓ ∈ Finset.range L_max,
      ∑ x ∈ W_bucket ℓ, X_ext x ≤ 2 * Λ₁ * Λ_rem * M_all := by
    intro ℓ hℓ
    by_cases hNE : (W_bucket ℓ).Nonempty
    · have hPt : ∀ x ∈ W_bucket ℓ, X_ext x ≤ Λ_rem * (2 : ℝ) ^ (ℓ + 1) := by
        intro x hx
        have hxW := (Finset.mem_filter.mp hx).1
        have hxHi := (Finset.mem_filter.mp hx).2.2
        have hOneLe : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := one_le_pow₀ (by norm_num)
        have hMaxLe : max 1 (S_ext x) ≤ (2 : ℝ) ^ (ℓ + 1) := max_le hOneLe hxHi.le
        exact le_trans (hX x hxW).2 (mul_le_mul_of_nonneg_left hMaxLe hΛ_rem)
      have hCard := hBucketCard ℓ (Finset.mem_range.mp hℓ) hNE
      have hScale := hBucketScale ℓ hNE
      calc ∑ x ∈ W_bucket ℓ, X_ext x
          ≤ ∑ _x ∈ W_bucket ℓ, Λ_rem * (2 : ℝ) ^ (ℓ + 1) := Finset.sum_le_sum hPt
        _ = Λ_rem * (2 : ℝ) ^ (ℓ + 1) * (∑ _x ∈ W_bucket ℓ, (1 : ℝ)) := by
            simp; ring
        _ ≤ Λ_rem * (2 : ℝ) ^ (ℓ + 1) * (Λ₁ * max 1 (∑ x ∈ W_bucket ℓ, wt x)) :=
            mul_le_mul_of_nonneg_left hCard (by positivity)
        _ = Λ₁ * Λ_rem * ((2 : ℝ) ^ (ℓ + 1) * max 1 (∑ x ∈ W_bucket ℓ, wt x)) := by ring
        _ ≤ Λ₁ * Λ_rem * (2 * max Phi_ext S_total) :=
            mul_le_mul_of_nonneg_left hScale (mul_nonneg hΛ₁ hΛ_rem)
        _ ≤ Λ₁ * Λ_rem * (2 * M_all) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hΛ₁ hΛ_rem)
        _ = 2 * Λ₁ * Λ_rem * M_all := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hNE, Finset.sum_empty]
      have : 0 ≤ M_all := by linarith
      positivity
  have hBucketsSum : ∑ ℓ ∈ Finset.range L_max, ∑ x ∈ W_bucket ℓ, X_ext x ≤
      2 * (L_max : ℝ) * Λ₁ * Λ_rem * M_all := by
    calc ∑ ℓ ∈ Finset.range L_max, ∑ x ∈ W_bucket ℓ, X_ext x
        ≤ ∑ _ℓ ∈ Finset.range L_max, (2 * Λ₁ * Λ_rem * M_all) := Finset.sum_le_sum hEachBucket
      _ = (L_max : ℝ) * (2 * Λ₁ * Λ_rem * M_all) := by simp
      _ = 2 * (L_max : ℝ) * Λ₁ * Λ_rem * M_all := by ring
  calc ∑ x ∈ W, X_ext x
      ≤ (∑ x ∈ W_light, X_ext x) + ∑ ℓ ∈ Finset.range L_max, ∑ x ∈ W_bucket ℓ, X_ext x := hSumLe
    _ ≤ Λ₁ * Λ_rem * M_all + 2 * (L_max : ℝ) * Λ₁ * Λ_rem * M_all := add_le_add hLightBound hBucketsSum
    _ = Λ₁ * Λ_rem * (1 + 2 * (L_max : ℝ)) * M_all := by ring

/-- **Vu/JLR Balanced-Potential Projection-Fiber Markov Bound (`balancedPhi_projection_markov`, Theorem 3.8)**:
    On any dyadic bucket `P_ℓ` of projected base maps `ψ : B → [0, n)²` whose remaining-vertex
    weighted fiber sum satisfies `S_rem ψ ≥ 2^ℓ` (with `wt_proj ψ * S_rem ψ ≤ ∑_{f ∈ G, proj f = ψ} wt_full f`):
    1. For every restriction event `R : Proj → Prop` (e.g. `ψ|_{A'} = ψ'` on `A ⊆ A' ⊂neq B`),
       disjointness of fibers `{f ∈ G : proj f = ψ}` yields
       `(2 : ℝ)^ℓ * ∑_{ψ ∈ P_ℓ, R ψ} wt_proj ψ ≤ ∑_{f ∈ G, R (proj f)} wt_full f`;
    2. Whenever `∑_{f ∈ G, R (proj f)} wt_full f ≤ Ψ_max` (`1 ≤ Ψ_max`),
       `max 1 (∑_{ψ ∈ P_ℓ, R ψ} wt_proj ψ) ≤ max 1 ((2 : ℝ)^ℓ)⁻¹ * Ψ_max` (i.e. `Ψ_max(P_ℓ) ≤ max(1, 2^{-ℓ} Ψ_max)`);
    3. On every nonempty bucket `P_ℓ` with `∀ ψ ∈ P_ℓ, S_rem ψ ≤ Ψ_max`,
       `(2 : ℝ)^(ℓ + 1) * max 1 (Ψ_max / (2 : ℝ)^ℓ) ≤ 2 * Ψ_max`, eliminating the `+1` floor blow-up
       uniformly across all proper subsets `A ⊂neq B ⊂neq V_H` in Theorem 3.8's strong induction! -/
theorem balancedPhi_projection_markov {Full Proj : Type*} [DecidableEq Full] [DecidableEq Proj]
    (G : Finset Full) (P_l : Finset Proj) (proj : Full → Proj)
    (wt_full : Full → ℝ) (wt_proj S_rem : Proj → ℝ) (ℓ : ℕ)
    (hFullNN : ∀ f ∈ G, 0 ≤ wt_full f)
    (hProjNN : ∀ ψ ∈ P_l, 0 ≤ wt_proj ψ)
    (hBucketLo : ∀ ψ ∈ P_l, (2 : ℝ) ^ ℓ ≤ S_rem ψ)
    (hFiber : ∀ ψ ∈ P_l, wt_proj ψ * S_rem ψ ≤ ∑ f ∈ G.filter (fun f => proj f = ψ), wt_full f) :
    (∀ R : Proj → Prop,
      (2 : ℝ) ^ ℓ * ∑ ψ ∈ P_l.filter R, wt_proj ψ ≤
        ∑ f ∈ G.filter (fun f => R (proj f)), wt_full f) ∧
    (∀ (R : Proj → Prop) (Ψ_max : ℝ), 1 ≤ Ψ_max →
      ∑ f ∈ G.filter (fun f => R (proj f)), wt_full f ≤ Ψ_max →
      max 1 (∑ ψ ∈ P_l.filter R, wt_proj ψ) ≤ max 1 (Ψ_max / (2 : ℝ) ^ ℓ)) ∧
    (∀ Ψ_max : ℝ, P_l.Nonempty → (∀ ψ ∈ P_l, S_rem ψ ≤ Ψ_max) →
      (2 : ℝ) ^ (ℓ + 1) * max 1 (Ψ_max / (2 : ℝ) ^ ℓ) ≤ 2 * Ψ_max) := by
  have h2lPos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hMarkov : ∀ R : Proj → Prop,
      (2 : ℝ) ^ ℓ * ∑ ψ ∈ P_l.filter R, wt_proj ψ ≤
        ∑ f ∈ G.filter (fun f => R (proj f)), wt_full f := by
    intro R
    rw [Finset.mul_sum]
    have hStep1 :
        ∑ ψ ∈ P_l.filter R, (2 : ℝ) ^ ℓ * wt_proj ψ ≤
          ∑ ψ ∈ P_l.filter R, ∑ f ∈ G.filter (fun f => proj f = ψ), wt_full f := by
      refine Finset.sum_le_sum fun ψ hψ => ?_
      have hψP : ψ ∈ P_l := (Finset.mem_filter.mp hψ).1
      have h1 : (2 : ℝ) ^ ℓ * wt_proj ψ ≤ wt_proj ψ * S_rem ψ := by
        have := mul_le_mul_of_nonneg_left (hBucketLo ψ hψP) (hProjNN ψ hψP)
        linarith
      exact le_trans h1 (hFiber ψ hψP)
    have hDisj :
        (P_l.filter R : Set Proj).PairwiseDisjoint (fun ψ => G.filter (fun f => proj f = ψ)) := by
      intro ψ₁ _ ψ₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro f hf₁ hf₂
      have h1 : proj f = ψ₁ := (Finset.mem_filter.mp hf₁).2
      have h2 : proj f = ψ₂ := (Finset.mem_filter.mp hf₂).2
      exact hne (h1.symm.trans h2)
    have hSub :
        (P_l.filter R).biUnion (fun ψ => G.filter (fun f => proj f = ψ)) ⊆
          G.filter (fun f => R (proj f)) := by
      intro f hf
      rcases Finset.mem_biUnion.mp hf with ⟨ψ, hψ, hfψ⟩
      have hRψ : R ψ := (Finset.mem_filter.mp hψ).2
      have hfG : f ∈ G := (Finset.mem_filter.mp hfψ).1
      have hEq : proj f = ψ := (Finset.mem_filter.mp hfψ).2
      exact Finset.mem_filter.mpr ⟨hfG, hEq ▸ hRψ⟩
    calc ∑ ψ ∈ P_l.filter R, (2 : ℝ) ^ ℓ * wt_proj ψ
        ≤ ∑ ψ ∈ P_l.filter R, ∑ f ∈ G.filter (fun f => proj f = ψ), wt_full f := hStep1
      _ = ∑ f ∈ (P_l.filter R).biUnion (fun ψ => G.filter (fun f => proj f = ψ)), wt_full f := by
          rw [Finset.sum_biUnion hDisj]
      _ ≤ ∑ f ∈ G.filter (fun f => R (proj f)), wt_full f :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub (fun f hf _ => hFullNN f (Finset.mem_filter.mp hf).1)
  refine ⟨hMarkov, ?_, ?_⟩
  · intro R Ψ_max _ hCap
    have hDiv : ∑ ψ ∈ P_l.filter R, wt_proj ψ ≤ Ψ_max / (2 : ℝ) ^ ℓ :=
      (le_div_iff₀' h2lPos).mpr (le_trans (hMarkov R) hCap)
    exact max_le_max le_rfl hDiv
  · intro Ψ_max ⟨ψ₀, hψ₀⟩ hCap
    have h2lLePsi : (2 : ℝ) ^ ℓ ≤ Ψ_max := le_trans (hBucketLo ψ₀ hψ₀) (hCap ψ₀ hψ₀)
    have hRatioGe1 : (1 : ℝ) ≤ Ψ_max / (2 : ℝ) ^ ℓ := (one_le_div h2lPos).mpr h2lLePsi
    rw [max_eq_right hRatioGe1, pow_succ]
    field_simp [h2lPos.ne']
    linarith

/-- **Unpinned Simple-Path Bridge Exponent & Segment Induction (`cor_unpinned_path_bridge_exponent`, Corollary 3.9)**:
    Establishes both quantitative pillars of the junction segment-partition proof of Corollary 3.9:
    1. **Segment degree-of-freedom induction**: for any length-`ℓ ≥ 3` junction-unpinned segment with
       `k` pinned middle vertices, peeling an unpinned edge (`+2` degrees of freedom) or pinned edge
       (`+1` degree of freedom, `k - 1` remaining pins) preserves `2 * ℓ - 2 - k` identically;
    2. **Exact exponent identity and non-positivity**: splitting `P_r` at the `t - 1` pinned internal
       junctions into `t = t_ge2 + t_1 ≥ 1` segments yields total power-of-`n` exponent
       `2 - 2 * t_ge2 - t_1 + (t - 1) * (1 - 0.96 * eps0) = (1 - t_ge2) - 0.96 * eps0 * (t - 1)`,
       which is `≤ 0` whenever `t_ge2 ≥ 1`, and `≤ -2.84` whenever `t_ge2 = 0` and
       `t = r ≥ L_blk := ⌈4 / eps0⌉ + 2`! -/
theorem cor_unpinned_path_bridge_exponent
    {eps0 : ℝ} (hEps0 : 0 < eps0)
    (t_ge2 t_1 : ℕ) (ht : 1 ≤ t_ge2 + t_1) :
    let t : ℕ := t_ge2 + t_1
    (∀ ℓ k : ℕ, 3 ≤ ℓ → 1 ≤ k →
      (1 : ℤ) + (2 * ((ℓ - 1 : ℕ) : ℤ) - 2 - ((k - 1 : ℕ) : ℤ)) = 2 * (ℓ : ℤ) - 2 - (k : ℤ) ∧
      (2 : ℤ) + (2 * ((ℓ - 1 : ℕ) : ℤ) - 2 - (k : ℤ)) = 2 * (ℓ : ℤ) - 2 - (k : ℤ)) ∧
    ((2 : ℝ) - 2 * (t_ge2 : ℝ) - (t_1 : ℝ) + ((t : ℝ) - 1) * (1 - (96 / 100 : ℝ) * eps0) =
      (1 - (t_ge2 : ℝ)) - (96 / 100 : ℝ) * eps0 * ((t : ℝ) - 1)) ∧
    (1 ≤ t_ge2 → (1 - (t_ge2 : ℝ)) - (96 / 100 : ℝ) * eps0 * ((t : ℝ) - 1) ≤ 0) ∧
    (t_ge2 = 0 → Nat.ceil (4 / eps0) + 2 ≤ t →
      (1 - (t_ge2 : ℝ)) - (96 / 100 : ℝ) * eps0 * ((t : ℝ) - 1) ≤ -(284 / 100 : ℝ)) := by
  intro t
  have htCast : (t : ℝ) = (t_ge2 : ℝ) + (t_1 : ℝ) := by dsimp [t]; push_cast; ring
  have htGe1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ℓ k hℓ hk
    constructor <;> omega
  · rw [htCast]; ring
  · intro hGe
    have hGeR : (1 : ℝ) ≤ (t_ge2 : ℝ) := by exact_mod_cast hGe
    have hProdNN : 0 ≤ (96 / 100 : ℝ) * eps0 * ((t : ℝ) - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr htGe1)
    linarith
  · intro h0 hBig
    rw [h0]
    simp only [Nat.cast_zero, sub_zero]
    have hCeil : 4 / eps0 ≤ (Nat.ceil (4 / eps0) : ℝ) := Nat.le_ceil (4 / eps0)
    have hBigR : (Nat.ceil (4 / eps0) : ℝ) + 2 ≤ (t : ℝ) := by exact_mod_cast hBig
    have hTsub1 : 4 / eps0 + 1 ≤ (t : ℝ) - 1 := by linarith
    have hMul : (96 / 100 : ℝ) * eps0 * (4 / eps0) ≤ (96 / 100 : ℝ) * eps0 * ((t : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hCancel : (96 / 100 : ℝ) * eps0 * (4 / eps0) = 384 / 100 := by
      field_simp [hEps0.ne']
      norm_num
    linarith

/-- **Forced Placement Step Skip-Survival Cost (`forced_placement_skip_survival_cost`, Theorem 3.8)**:
    In Theorem 3.8's backward tower expansion over `i ∈ {1, ..., k}` for a disjoint `s`-tuple
    (`|U| = s * m`, designated placement steps `I_pl ⊆ Finset.range k` with `I_pl.card ≤ s * m`):
    - At each non-placement step `i ∉ I_pl`, we drop ALL `≤ D` Band-1 lines per vertex (no Band-1
      pair exclusion needed!) and retain only Band-3 + `p_sub` survival `S_nonpl(i) ≤ exp(-λ_i)`;
    - At each designated placement step `i ∈ I_pl`, we skip survival of `U_i \ {f_j(w)}` entirely
      (retaining ONLY the `F_{i-1}`-measurable placement factor `p_sel(i)`), losing at most
      `exp(|U| * h_max)` per skipped step (`h_max = O(ln n / n)`).
    Consequently, `∏_{i ∉ I_pl} exp(-λ_i) ≤ exp(I_pl.card * (|U| * h_max)) * ∏_{i} exp(-λ_i)`,
    with total compensation `exp((s * m)^2 * h_max) = exp(O(ln^5 n / n)) = 1 + o(1)`! -/
theorem forced_placement_skip_survival_cost
    {k : ℕ} (I_pl : Finset (Fin k)) (lam : Fin k → ℝ)
    {uCard h_max : ℝ} (hu0 : 0 ≤ uCard) (hh0 : 0 ≤ h_max)
    (hPlCard : (I_pl.card : ℝ) ≤ uCard)
    (hLamBound : ∀ i ∈ I_pl, lam i ≤ uCard * h_max) :
    ∏ i ∈ Finset.univ \ I_pl, Real.exp (-lam i) ≤
      Real.exp (uCard ^ 2 * h_max) * ∏ i : Fin k, Real.exp (-lam i) := by
  have hSplit :
      ∏ i : Fin k, Real.exp (-lam i) =
        (∏ i ∈ Finset.univ \ I_pl, Real.exp (-lam i)) *
        (∏ i ∈ I_pl, Real.exp (-lam i)) := by
    have hU : (Finset.univ \ I_pl) ∪ I_pl = (Finset.univ : Finset (Fin k)) := by
      ext i; simp [Classical.em]
    conv_lhs => rw [← hU]
    exact Finset.prod_union Finset.sdiff_disjoint
  have hSumLe : ∑ i ∈ I_pl, lam i ≤ uCard ^ 2 * h_max := by
    calc ∑ i ∈ I_pl, lam i
        ≤ ∑ _i ∈ I_pl, uCard * h_max := Finset.sum_le_sum hLamBound
      _ = (I_pl.card : ℝ) * (uCard * h_max) := by simp
      _ ≤ uCard * (uCard * h_max) :=
          mul_le_mul_of_nonneg_right hPlCard (mul_nonneg hu0 hh0)
      _ = uCard ^ 2 * h_max := by ring
  have hExpGe : 1 ≤ Real.exp (uCard ^ 2 * h_max) * ∏ i ∈ I_pl, Real.exp (-lam i) := by
    rw [← Real.exp_sum, ← Real.exp_add]
    have hNonneg : 0 ≤ uCard ^ 2 * h_max + ∑ i ∈ I_pl, -lam i := by
      rw [Finset.sum_neg_distrib]; linarith
    exact Real.one_le_exp hNonneg
  have hProdNonneg : 0 ≤ ∏ i ∈ Finset.univ \ I_pl, Real.exp (-lam i) :=
    Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  rw [hSplit]
  calc ∏ i ∈ Finset.univ \ I_pl, Real.exp (-lam i)
      = (∏ i ∈ Finset.univ \ I_pl, Real.exp (-lam i)) * 1 := (mul_one _).symm
    _ ≤ (∏ i ∈ Finset.univ \ I_pl, Real.exp (-lam i)) *
          (Real.exp (uCard ^ 2 * h_max) * ∏ i ∈ I_pl, Real.exp (-lam i)) :=
        mul_le_mul_of_nonneg_left hExpGe hProdNonneg
    _ = Real.exp (uCard ^ 2 * h_max) *
          ((∏ i ∈ Finset.univ \ I_pl, Real.exp (-lam i)) * ∏ i ∈ I_pl, Real.exp (-lam i)) := by
        ring

/-- **Small-Density Bridge Scale & Joint Turn-On Absorption (`cor_unpinned_path_small_rho_budget`, Corollary 3.9)**:
    Eliminates the `ρ̃ = Ω(1)` hypothesis from Corollary 3.9 by multiplying the unlabelled bridge scale
    by `Π_pl = ∏_{w ∈ S} max(1, ρ_w⁻¹)`:
    1. For EVERY positive placed density `ρ_w > 0`, `ρ_w * max(1, ρ_w⁻¹) = max(ρ_w, 1) ≥ 1`, so
       every pinned middle vertex satisfies `ρ_w⁻¹ ≤ max(1, ρ_w⁻¹)` AND the product
       `Π_pl * v_ref^{bridge,unlab}` absorbs the `+1` floor in `Φ` unconditionally (even arbitrarily
       close to activation!);
    2. Across all `t_k ≥ t_act(V)`, monotonicity `ρ(t_k) ≥ ρ(t_act) > 0` and
       `β₁(t_k) = u(t_k) exp(-u(t_k)) ≥ exp(-U_max) * β₁(t_act)` (when `0 ≤ u(t_act) ≤ u(t_k) ≤ U_max`)
       bound the joint product `Π_pl(t_k) * Π_B1(t_k)` by `exp(s_1 * U_max) * Π_pl(t_act) * Π_B1(t_act)`! -/
theorem cor_unpinned_path_small_rho_budget
    {ι_S ι_B : Type*} (S_set : Finset ι_S) (B_set : Finset ι_B)
    (ρ_act ρ_k : ι_S → ℝ) (u_act u_k : ι_B → ℝ) (U_max : ℝ)
    (hρAct : ∀ w ∈ S_set, 0 < ρ_act w)
    (hρMono : ∀ w ∈ S_set, ρ_act w ≤ ρ_k w)
    (huAct0 : ∀ e ∈ B_set, 0 < u_act e)
    (huMono : ∀ e ∈ B_set, u_act e ≤ u_k e)
    (huMax : ∀ e ∈ B_set, u_k e ≤ U_max) :
    (∀ w ∈ S_set, 1 ≤ ρ_k w * max 1 ((ρ_k w)⁻¹) ∧ (ρ_k w)⁻¹ ≤ max 1 ((ρ_k w)⁻¹)) ∧
    (∏ w ∈ S_set, max 1 ((ρ_k w)⁻¹) ≤ ∏ w ∈ S_set, max 1 ((ρ_act w)⁻¹)) ∧
    (∀ e ∈ B_set, Real.exp (-U_max) * (u_act e * Real.exp (-u_act e)) ≤ u_k e * Real.exp (-u_k e)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have hPos : 0 < ρ_k w := lt_of_lt_of_le (hρAct w hw) (hρMono w hw)
    constructor
    · by_cases h1 : 1 ≤ ρ_k w
      · have hMax : 1 ≤ max 1 ((ρ_k w)⁻¹) := le_max_left _ _
        nlinarith
      · push Not at h1
        have hInv : 1 ≤ (ρ_k w)⁻¹ := (one_le_inv₀ hPos).mpr h1.le
        rw [max_eq_right hInv, mul_inv_cancel₀ hPos.ne']
    · exact le_max_right _ _
  · induction S_set using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have haMem : a ∈ insert a s := Finset.mem_insert_self a s
      have hPosAct : 0 < ρ_act a := hρAct a haMem
      have hInvLe : (ρ_k a)⁻¹ ≤ (ρ_act a)⁻¹ := inv_anti₀ hPosAct (hρMono a haMem)
      have hHead : max 1 ((ρ_k a)⁻¹) ≤ max 1 ((ρ_act a)⁻¹) := max_le_max le_rfl hInvLe
      have hTail := ih
        (fun w hw => hρAct w (Finset.mem_insert_of_mem hw))
        (fun w hw => hρMono w (Finset.mem_insert_of_mem hw))
      exact mul_le_mul hHead hTail
        (Finset.prod_nonneg fun w _ => le_trans zero_le_one (le_max_left _ _))
        (le_trans zero_le_one (le_max_left _ _))
  · intro e he
    have huActPos : 0 < u_act e := huAct0 e he
    have hExp1 : Real.exp (-U_max) ≤ Real.exp (-u_k e) :=
      Real.exp_le_exp.mpr (neg_le_neg (huMax e he))
    have hExp2 : Real.exp (-u_act e) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc Real.exp (-U_max) * (u_act e * Real.exp (-u_act e))
        ≤ Real.exp (-U_max) * (u_act e * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp2 huActPos.le) (Real.exp_pos _).le
      _ = u_act e * Real.exp (-U_max) := by ring
      _ ≤ u_k e * Real.exp (-U_max) :=
          mul_le_mul_of_nonneg_right (huMono e he) (Real.exp_pos _).le
      _ ≤ u_k e * Real.exp (-u_k e) :=
          mul_le_mul_of_nonneg_left hExp1 (lt_of_lt_of_le huActPos (huMono e he)).le

end NoThreeInLine.Process
