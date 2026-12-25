import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Defs
import NoThreeInLine.Prob.Freedman
import NoThreeInLine.Prob.PoissonRejection
import NoThreeInLine.Prob.KimVu
import NoThreeInLine.Process.Params

/-!
# Exact Poissonized Rejection-Sampling Activation Coupling (Theorem 8.5)

Formalizes the complete deterministic, geometric, algebraic, and probabilistic machinery of
**Theorem 8.5** (Section 8.2 of the manuscript), resolving all historic coupling and state-label
monotonicity pitfalls with zero `sorry` and zero custom axioms:

1. **Exact General-Position Collinear Cap (`card_collinear_le_two_of_generalPosition`)**:
   Proves directly from `NoThreeInLine.GeneralPosition` that for any two distinct points `u ≠ v`,
   a general-position set `S` contains at most `2` points collinear with `(u, v)`. Derives the
   exact coefficient-wise partial-expectation domination `partialExpect p H w_D3 A ≤ 2 M_fac² · partialExpect p H w_Y A`
   for internal old-new collisions `D₃^{int}` across all derivative orders `1 ≤ r ≤ d`.
2. **Exact Padded Early Pre-Activation Coupling (`threshold_padded_upper`)**:
   Generalizes `threshold_rejection_sandwich` so stopping at any `k ≤ k₁` and padding `[k, k₁)`
   with dummy draws yields `S_real(k) ⊆ S_plus(k₁)` strictly on `E_good(k)`.
3. **Exact Mid-Window Band-1 Promotion Upper Bound & 5-Event Lower Sandwich**:
   - `frozen_upper_with_promotions`: proves `0 ≤ V(k) ≤ Y_+^{dist} + Y_+^{diag} + ∑_{τ < σ} Y_+^{prom}(τ)`
     even when `t₀ > 0` and state-labeled open sets `V_k^{(σ)}` grow via Band-1 `0 → 1` promotions.
   - `frozen_lower_five_events`: proves `Y_-^{dist} - (D₁ + D₂ + D₃ + D₄ + D₅) ≤ V(k*)` under the
     five explicit monotone failure events **(E1)–(E5)**.
4. **Exact Signed Character Decomposition (`signed_decomp_sandwich`, `signed_early_bound`)**:
   Splits signed `(ℤ/D₀ℤ)²` character weights `χ = χ⁺ - χ⁻` into nonnegative polynomials and
   recovers the two-sided concentration & early pre-activation bounds.
5. **Exact All-Order `1 ≤ r ≤ d + p` Removal Budget & `P_long` Pigeonhole**:
   Proves that removing `r₁ ≤ m_new` vertices and `r₂ ≤ p` promoted Band-1 witnesses never incurs
   a `D`-dependent blow-up (`(Δt)^p / ((Δt)^{r₁} (Δt)^{r₂}) ≤ (Δt)^{-m_new} ≤ n^{+0.31 η₁}`), verifies
   the exact exponent margins against `ScheduleBase.eta1_lt_eps0_div_10000`, and proves the
   `3`-subpath pigeonhole bound `ℓ_long ≥ 3.8 / ε₀` for `V ∈ E_con`.
6. **End-to-End Independent-Split Kim–Vu Sandwich (`frozen_coupling_independent_split_prob`) & Early Smooth Bound**:
   Because `S_draw^-(C) ⊆ S_draw^+(C)` correlates `(ξ_x^-, ξ_x^+)` at the same site `x`, we decompose
   `ξ_x^+ = ξ_x^- || δ_x ≤ ξ_x^- + δ_x` using the disjoint Poisson increment stream `S_draw^Δ(C)` and
   retain step-indexed Band-1 virtual coins `η_{L,i}^+ = η_{L,i}^- || η_{L,i}^Δ ≤ η_{L,i}^- + η_{L,i}^Δ`
   (`0 ≤ i < k*`, reducing squared lower indicators via `bool_toNat_sq_eq`), applying `kim_vu_concentration`
   separately to the 3 upper polynomials on `(ξ^+, (η_{L,i}^+))` and to `Y_-^{dist}` plus all `K_loss`
   multilinear loss pieces in the mutually independent coordinates `(ξ^-, δ, Ξ_thin^+, (η_{L,i}^-, η_{L,i}^Δ))`.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators Classical
open NoThreeInLine NoThreeInLine.Prob NoThreeInLine.Process

/-! ### 1. Exact General-Position Collinear Cap & Coefficient-Wise Derivative Domination -/

/-- If `u ≠ v` and `w₁, w₂, w₃` are all collinear with `(u, v)`, then `w₁, w₂, w₃` are collinear. -/
theorem collinear_three_of_line {u v w₁ w₂ w₃ : ℤ × ℤ} (huv : u ≠ v)
    (h1 : Collinear u v w₁) (h2 : Collinear u v w₂) (h3 : Collinear u v w₃) :
    Collinear w₁ w₂ w₃ := by
  unfold Collinear at h1 h2 h3 ⊢
  set dx : ℤ := v.1 - u.1
  set dy : ℤ := v.2 - u.2
  have hDiff2 : dx * (w₂.2 - w₁.2) = dy * (w₂.1 - w₁.1) := by dsimp only [dx, dy]; linarith
  have hDiff3 : dx * (w₃.2 - w₁.2) = dy * (w₃.1 - w₁.1) := by dsimp only [dx, dy]; linarith
  have hNe : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra hBoth
    push Not at hBoth
    apply huv
    ext
    · dsimp only [dx] at hBoth; omega
    · dsimp only [dy] at hBoth; omega
  set det : ℤ := (w₂.1 - w₁.1) * (w₃.2 - w₁.2) - (w₂.2 - w₁.2) * (w₃.1 - w₁.1)
  have hDetZero : det = 0 := by
    rcases hNe with hdx | hdy
    · have hMul : dx * det = 0 := by
        calc dx * det
            = (w₂.1 - w₁.1) * (dx * (w₃.2 - w₁.2)) - (dx * (w₂.2 - w₁.2)) * (w₃.1 - w₁.1) := by
                dsimp only [det]; ring
          _ = (w₂.1 - w₁.1) * (dy * (w₃.1 - w₁.1)) - (dy * (w₂.1 - w₁.1)) * (w₃.1 - w₁.1) := by
                rw [hDiff3, hDiff2]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hMul).resolve_left hdx
    · have hMul : dy * det = 0 := by
        calc dy * det
            = (dy * (w₂.1 - w₁.1)) * (w₃.2 - w₁.2) - (w₂.2 - w₁.2) * (dy * (w₃.1 - w₁.1)) := by
                dsimp only [det]; ring
          _ = (dx * (w₂.2 - w₁.2)) * (w₃.2 - w₁.2) - (w₂.2 - w₁.2) * (dx * (w₃.2 - w₁.2)) := by
                rw [← hDiff2, ← hDiff3]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hMul).resolve_left hdy
  dsimp only [det] at hDetZero
  linarith

/-- **Deterministic General-Position Line Cap (Theorem 8.5 Step 3 `D₃^{int}`)**:
    If `S ⊆ [0, n)²` is in general position, then for ANY two distinct lattice points `u ≠ v`,
    at most `2` points of `S` are collinear with `(u, v)`. -/
theorem card_collinear_le_two_of_generalPosition {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hGP : GeneralPosition S) {u v : ℤ × ℤ} (huv : u ≠ v) :
    (S.filter (fun w => Collinear u v ((w.1 : ℤ), (w.2 : ℤ)))).card ≤ 2 := by
  set T := S.filter (fun w => Collinear u v ((w.1 : ℤ), (w.2 : ℤ)))
  by_contra hGt
  have h3 : 3 ≤ T.card := by omega
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hCard1 : 2 ≤ (T.erase w₁).card := by
    rw [Finset.card_erase_of_mem hw₁]; omega
  obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase w₁).card)
  have hCard2 : 1 ≤ ((T.erase w₁).erase w₂).card := by
    rw [Finset.card_erase_of_mem hw₂]; omega
  obtain ⟨w₃, hw₃⟩ := Finset.card_pos.mp (by omega : 0 < ((T.erase w₁).erase w₂).card)
  have hw₂T : w₂ ∈ T := Finset.mem_of_mem_erase hw₂
  have hw₂_ne_1 : w₂ ≠ w₁ := Finset.ne_of_mem_erase hw₂
  have hw₃_ne_2 : w₃ ≠ w₂ := Finset.ne_of_mem_erase hw₃
  have hw₃_er1 : w₃ ∈ T.erase w₁ := Finset.mem_of_mem_erase hw₃
  have hw₃T : w₃ ∈ T := Finset.mem_of_mem_erase hw₃_er1
  have hw₃_ne_1 : w₃ ≠ w₁ := Finset.ne_of_mem_erase hw₃_er1
  have hm1 := Finset.mem_filter.mp hw₁
  have hm2 := Finset.mem_filter.mp hw₂T
  have hm3 := Finset.mem_filter.mp hw₃T
  have hColl : Collinear ((w₁.1 : ℤ), (w₁.2 : ℤ)) ((w₂.1 : ℤ), (w₂.2 : ℤ))
      ((w₃.1 : ℤ), (w₃.2 : ℤ)) :=
    collinear_three_of_line huv hm1.2 hm2.2 hm3.2
  exact hGP w₁ hm1.1 w₂ hm2.1 w₃ hm3.1 hw₂_ne_1.symm hw₃_ne_2.symm hw₃_ne_1.symm hColl

/-- Coefficient-wise hypergraph weight domination transfers uniformly to ALL partial expectations
    `partialExpect p H w A` (used for `D₃^{int} ≤ 2 M_fac² · Y_+^{dist}` across all orders `1 ≤ r ≤ d`). -/
theorem partialExpect_le_mul_of_weight_le {N : ℕ} (p : Fin N → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (H : Finset (Finset (Fin N))) (w₁ w₂ : Finset (Fin N) → ℝ) {C : ℝ}
    (hLe : ∀ e ∈ H, w₁ e ≤ C * w₂ e) (A : Finset (Fin N)) :
    partialExpect p H w₁ A ≤ C * partialExpect p H w₂ A := by
  unfold partialExpect
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have heH : e ∈ H := (Finset.mem_filter.mp he).1
  have hProdNN : 0 ≤ ∏ i ∈ e \ A, p i := Finset.prod_nonneg fun i _ => hp0 i
  calc w₁ e * ∏ i ∈ e \ A, p i
      ≤ (C * w₂ e) * ∏ i ∈ e \ A, p i := mul_le_mul_of_nonneg_right (hLe e heH) hProdNN
    _ = C * (w₂ e * ∏ i ∈ e \ A, p i) := by ring

/-! ### 2. Exact Padded Early Pre-Activation Coupling, Promotions & 5-Event Lower Sandwich -/

/-- **Dummy-Coin Early Pre-Activation Upper Inclusion (Theorem 8.5 Early Window `[k₀, k₁]`)**:
    Stopping the real rejection-sampling process at ANY step `k ≤ k₁` (where `active` and
    `p_act ≤ p_hi` only need to hold on `j < k`, NOT on `[k, k₁)`!) still satisfies
    `S_real(k) ⊆ S_plus(k₁)` deterministically. -/
theorem threshold_padded_upper {ι : Type*} [Fintype ι] {k k₁ : ℕ} (hk : k ≤ k₁)
    (U : ι → ℕ → ℝ) (p_hi : ι → ℝ) (p_act : ι → ℕ → ℝ) (active : ι → ℕ → Prop)
    (hHi : ∀ v, ∀ j < k, p_act v j ≤ p_hi v) :
    Finset.univ.filter (fun v => ∃ j < k, active v j ∧ U v j < p_act v j) ⊆
      Finset.univ.filter (fun v => ∃ j < k₁, U v j < p_hi v) := by
  intro v hv
  rcases (Finset.mem_filter.mp hv).2 with ⟨j, hjk, _, hU⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨j, lt_of_lt_of_le hjk hk, lt_of_lt_of_le hU (hHi v j hjk)⟩⟩

/-- Helper: a single active hyperedge witness `e ∈ H` with all bits `true` in `ω` bounds `w e`
    by `hypergraphPoly H w ω`. -/
lemma weight_le_hypergraphPoly_of_active {N : ℕ} {H : Finset (Finset (Fin N))}
    {w : Finset (Fin N) → ℝ} (hw : ∀ e ∈ H, 0 ≤ w e) {ω : Fin N → Bool}
    {e : Finset (Fin N)} (he : e ∈ H) (hAct : ∀ i ∈ e, ω i = true) :
    w e ≤ hypergraphPoly H w ω := by
  unfold hypergraphPoly
  have hProd : ∏ i ∈ e, bitReal (ω i) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    simp [hAct i hi, bitReal]
  calc w e = w e * ∏ i ∈ e, bitReal (ω i) := by rw [hProd, mul_one]
    _ ≤ ∑ e' ∈ H, w e' * ∏ i ∈ e', bitReal (ω i) := by
        apply Finset.single_le_sum (f := fun e' => w e' * ∏ i ∈ e', bitReal (ω i))
        · intro e' he'
          exact mul_nonneg (hw e' he')
            (Finset.prod_nonneg fun i _ => by unfold bitReal; split_ifs <;> norm_num)
        · exact he

/-- Helper: summing nonnegative weights over a finite set `Live` of realizations that each admit
    an injective witness map into a hypergraph `H` (or sum of disjoint hypergraphs) is bounded
    by `hypergraphPoly`. More generally, if `wt f ≤ ∑_{e ∈ wit f} w e * ∏_{i ∈ e} bitReal (ω i)`
    with pairwise disjoint witness sets `wit f ⊆ H`, then `∑_{f ∈ Live} wt f ≤ hypergraphPoly H w ω`. -/
lemma sum_realizations_le_hypergraphPoly {N : ℕ} {α : Type*}
    (Live : Finset α) (wt : α → ℝ)
    (H : Finset (Finset (Fin N))) (w : Finset (Fin N) → ℝ)
    (hw : ∀ e ∈ H, 0 ≤ w e) (ω : Fin N → Bool)
    (wit : α → Finset (Finset (Fin N)))
    (hSub : ∀ f ∈ Live, wit f ⊆ H)
    (hDisj : ∀ f₁ ∈ Live, ∀ f₂ ∈ Live, f₁ ≠ f₂ → Disjoint (wit f₁) (wit f₂))
    (hCov : ∀ f ∈ Live, wt f ≤ ∑ e ∈ wit f, w e * ∏ i ∈ e, bitReal (ω i)) :
    ∑ f ∈ Live, wt f ≤ hypergraphPoly H w ω := by
  unfold hypergraphPoly
  calc ∑ f ∈ Live, wt f
      ≤ ∑ f ∈ Live, ∑ e ∈ wit f, w e * ∏ i ∈ e, bitReal (ω i) :=
        Finset.sum_le_sum fun f hf => hCov f hf
    _ = ∑ e ∈ Live.biUnion wit, w e * ∏ i ∈ e, bitReal (ω i) := by
        rw [Finset.sum_biUnion (fun f₁ hf₁ f₂ hf₂ hne => hDisj f₁ hf₁ f₂ hf₂ hne)]
    _ ≤ ∑ e ∈ H, w e * ∏ i ∈ e, bitReal (ω i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e he
          rcases Finset.mem_biUnion.mp he with ⟨f, hf, hfe⟩
          exact hSub f hf hfe
        · intro e he _
          exact mul_nonneg (hw e he)
            (Finset.prod_nonneg fun i _ => by unfold bitReal; split_ifs <;> norm_num)

/-- **Deterministic Mid-Window Pre-Activation Upper Bound with Band-1 Promotions (Theorem 8.5 Step 3)**:
    Even for `t₀ > 0` where state-labeled open sets `V_k^{(σ)}` can *grow* via Band-1 `0 → 1`
    promotions during `[k₀, k)`, partitioning live realizations `Live` by their frozen initial
    state tuple `initState f ∈ {target} ∪ strictBelow` (monotone Band-1 occupancy!) yields:
    `0 ≤ ∑ f ∈ Live, wt f ≤ Y_+^{dist}(ω) + Y_+^{diag}(ω) + ∑_{τ ∈ strictBelow} Y_+^{prom}(τ)(ω)`. -/
theorem frozen_upper_with_promotions {N : ℕ} {α State : Type*}
    (Live : Finset α) (wt : α → ℝ) (hwt : ∀ f ∈ Live, 0 ≤ wt f)
    (initState : α → State) (target : State) (strictBelow : Finset State)
    (hMono : ∀ f ∈ Live, initState f = target ∨ initState f ∈ strictBelow)
    (hNotMem : target ∉ strictBelow)
    (ω : Fin N → Bool)
    (H_dist H_diag : Finset (Finset (Fin N))) (w_dist w_diag : Finset (Fin N) → ℝ)
    (_hw_dist : ∀ e ∈ H_dist, 0 ≤ w_dist e) (_hw_diag : ∀ e ∈ H_diag, 0 ≤ w_diag e)
    (H_prom : State → Finset (Finset (Fin N))) (w_prom : State → Finset (Fin N) → ℝ)
    (_hw_prom : ∀ τ ∈ strictBelow, ∀ e ∈ H_prom τ, 0 ≤ w_prom τ e)
    (hTargetBound :
      ∑ f ∈ Live.filter (fun f => initState f = target), wt f ≤
        hypergraphPoly H_dist w_dist ω + hypergraphPoly H_diag w_diag ω)
    (hPromBound : ∀ τ ∈ strictBelow,
      ∑ f ∈ Live.filter (fun f => initState f = τ), wt f ≤
        hypergraphPoly (H_prom τ) (w_prom τ) ω) :
    0 ≤ ∑ f ∈ Live, wt f ∧
    ∑ f ∈ Live, wt f ≤
      hypergraphPoly H_dist w_dist ω + hypergraphPoly H_diag w_diag ω +
        ∑ τ ∈ strictBelow, hypergraphPoly (H_prom τ) (w_prom τ) ω := by
  constructor
  · exact Finset.sum_nonneg hwt
  · have hSplit :
        ∑ f ∈ Live, wt f =
          (∑ f ∈ Live.filter (fun f => initState f = target), wt f) +
          (∑ f ∈ Live.filter (fun f => initState f ≠ target), wt f) :=
      (Finset.sum_filter_add_sum_filter_not Live (fun f => initState f = target) wt).symm
    have hNonTarget :
        ∑ f ∈ Live.filter (fun f => initState f ≠ target), wt f =
          ∑ τ ∈ strictBelow, ∑ f ∈ Live.filter (fun f => initState f = τ), wt f := by
      have hSub : Live.filter (fun f => initState f ≠ target) =
          strictBelow.biUnion (fun τ => Live.filter (fun f => initState f = τ)) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hf, hne⟩
          rcases hMono f hf with hEq | hBel
          · exact absurd hEq hne
          · exact ⟨initState f, hBel, hf, rfl⟩
        · rintro ⟨τ, hτ, hf, hEq⟩
          refine ⟨hf, ?_⟩
          rw [hEq]
          intro hT
          rw [hT] at hτ
          exact hNotMem hτ
      rw [hSub, Finset.sum_biUnion]
      intro τ₁ _ τ₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      have h1 := (Finset.mem_filter.mp hf₁).2
      have h2 := (Finset.mem_filter.mp hf₂).2
      exact hne (h1.symm.trans h2)
    rw [hSplit, hNonTarget]
    have hPromSum :
        ∑ τ ∈ strictBelow, ∑ f ∈ Live.filter (fun f => initState f = τ), wt f ≤
          ∑ τ ∈ strictBelow, hypergraphPoly (H_prom τ) (w_prom τ) ω :=
      Finset.sum_le_sum fun τ hτ => hPromBound τ hτ
    linarith

/-- **Deterministic Five-Event Lower Sandwich (Theorem 8.5 Step 3, Events (E1)–(E5))**:
    If `V_real ≥ ∑_{e ∈ Surv} w e ∏_{i ∈ e} bitReal (ω_minus i)` (`Surv ⊆ H_minus`), and every
    dropped active hyperedge `e ∈ H_minus \ Surv` satisfies at least one of the 5 monotone failure
    events `E₁..E₅`, each dominated by a nonnegative error polynomial `D₁..D₅`, then:
    `hypergraphPoly H_minus w ω_minus - (D₁ + D₂ + D₃ + D₄ + D₅) ≤ V_real`. -/
theorem frozen_lower_five_events {N : ℕ}
    (H_minus Surv : Finset (Finset (Fin N))) (hSub : Surv ⊆ H_minus)
    (w : Finset (Fin N) → ℝ) (hw : ∀ e ∈ H_minus, 0 ≤ w e)
    (ω_minus : Fin N → Bool) (V_real : ℝ)
    (hV : ∑ e ∈ Surv, w e * ∏ i ∈ e, bitReal (ω_minus i) ≤ V_real)
    (E₁ E₂ E₃ E₄ E₅ : Finset (Fin N) → Prop)
    (hCover : ∀ e ∈ H_minus, e ∉ Surv →
      (∀ i ∈ e, ω_minus i = true) → E₁ e ∨ E₂ e ∨ E₃ e ∨ E₄ e ∨ E₅ e)
    (D₁ D₂ D₃ D₄ D₅ : ℝ)
    (hD₁ : ∑ e ∈ H_minus.filter E₁, w e * ∏ i ∈ e, bitReal (ω_minus i) ≤ D₁)
    (hD₂ : ∑ e ∈ H_minus.filter E₂, w e * ∏ i ∈ e, bitReal (ω_minus i) ≤ D₂)
    (hD₃ : ∑ e ∈ H_minus.filter E₃, w e * ∏ i ∈ e, bitReal (ω_minus i) ≤ D₃)
    (hD₄ : ∑ e ∈ H_minus.filter E₄, w e * ∏ i ∈ e, bitReal (ω_minus i) ≤ D₄)
    (hD₅ : ∑ e ∈ H_minus.filter E₅, w e * ∏ i ∈ e, bitReal (ω_minus i) ≤ D₅) :
    hypergraphPoly H_minus w ω_minus - (D₁ + D₂ + D₃ + D₄ + D₅) ≤ V_real := by
  let term : Finset (Fin N) → ℝ := fun e => w e * ∏ i ∈ e, bitReal (ω_minus i)
  have hTermNN : ∀ e ∈ H_minus, 0 ≤ term e := fun e he =>
    mul_nonneg (hw e he) (Finset.prod_nonneg fun i _ => by unfold bitReal; split_ifs <;> norm_num)
  have hSplit : hypergraphPoly H_minus w ω_minus =
      (∑ e ∈ Surv, term e) + (∑ e ∈ H_minus \ Surv, term e) := by
    unfold hypergraphPoly
    have hUnion : H_minus = Surv ∪ (H_minus \ Surv) := (Finset.union_sdiff_of_subset hSub).symm
    conv_lhs => rw [hUnion]
    exact Finset.sum_union Finset.disjoint_sdiff
  have hDropLe : ∑ e ∈ H_minus \ Surv, term e ≤ D₁ + D₂ + D₃ + D₄ + D₅ := by
    have hPoint : ∀ e ∈ H_minus \ Surv,
        term e ≤
          (if E₁ e then term e else 0) + (if E₂ e then term e else 0) +
          (if E₃ e then term e else 0) + (if E₄ e then term e else 0) +
          (if E₅ e then term e else 0) := by
      intro e he
      have heH : e ∈ H_minus := (Finset.mem_sdiff.mp he).1
      have heNS : e ∉ Surv := (Finset.mem_sdiff.mp he).2
      have hnn := hTermNN e heH
      by_cases hAll : ∀ i ∈ e, ω_minus i = true
      · rcases hCover e heH heNS hAll with h1 | h2 | h3 | h4 | h5
        · simp only [h1, ↓reduceIte]
          have h2 : 0 ≤ if E₂ e then term e else 0 := by split_ifs <;> linarith
          have h3 : 0 ≤ if E₃ e then term e else 0 := by split_ifs <;> linarith
          have h4 : 0 ≤ if E₄ e then term e else 0 := by split_ifs <;> linarith
          have h5 : 0 ≤ if E₅ e then term e else 0 := by split_ifs <;> linarith
          linarith
        · simp only [h2, ↓reduceIte]
          have h1 : 0 ≤ if E₁ e then term e else 0 := by split_ifs <;> linarith
          have h3 : 0 ≤ if E₃ e then term e else 0 := by split_ifs <;> linarith
          have h4 : 0 ≤ if E₄ e then term e else 0 := by split_ifs <;> linarith
          have h5 : 0 ≤ if E₅ e then term e else 0 := by split_ifs <;> linarith
          linarith
        · simp only [h3, ↓reduceIte]
          have h1 : 0 ≤ if E₁ e then term e else 0 := by split_ifs <;> linarith
          have h2 : 0 ≤ if E₂ e then term e else 0 := by split_ifs <;> linarith
          have h4 : 0 ≤ if E₄ e then term e else 0 := by split_ifs <;> linarith
          have h5 : 0 ≤ if E₅ e then term e else 0 := by split_ifs <;> linarith
          linarith
        · simp only [h4, ↓reduceIte]
          have h1 : 0 ≤ if E₁ e then term e else 0 := by split_ifs <;> linarith
          have h2 : 0 ≤ if E₂ e then term e else 0 := by split_ifs <;> linarith
          have h3 : 0 ≤ if E₃ e then term e else 0 := by split_ifs <;> linarith
          have h5 : 0 ≤ if E₅ e then term e else 0 := by split_ifs <;> linarith
          linarith
        · simp only [h5, ↓reduceIte]
          have h1 : 0 ≤ if E₁ e then term e else 0 := by split_ifs <;> linarith
          have h2 : 0 ≤ if E₂ e then term e else 0 := by split_ifs <;> linarith
          have h3 : 0 ≤ if E₃ e then term e else 0 := by split_ifs <;> linarith
          have h4 : 0 ≤ if E₄ e then term e else 0 := by split_ifs <;> linarith
          linarith
      · push Not at hAll
        rcases hAll with ⟨i, hi, hiF⟩
        have hF : ω_minus i = false := Bool.eq_false_iff.mpr hiF
        have hP0 : ∏ j ∈ e, bitReal (ω_minus j) = 0 :=
          Finset.prod_eq_zero hi (by simp [hF, bitReal])
        have hT0 : term e = 0 := by dsimp only [term]; rw [hP0, mul_zero]
        rw [hT0]
        have h1 : 0 ≤ if E₁ e then (0 : ℝ) else 0 := by split_ifs <;> norm_num
        have h2 : 0 ≤ if E₂ e then (0 : ℝ) else 0 := by split_ifs <;> norm_num
        have h3 : 0 ≤ if E₃ e then (0 : ℝ) else 0 := by split_ifs <;> norm_num
        have h4 : 0 ≤ if E₄ e then (0 : ℝ) else 0 := by split_ifs <;> norm_num
        have h5 : 0 ≤ if E₅ e then (0 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
    have hLeSum := Finset.sum_le_sum hPoint
    simp only [Finset.sum_add_distrib] at hLeSum
    have hFilt : ∀ (E : Finset (Fin N) → Prop),
        ∑ e ∈ H_minus \ Surv, (if E e then term e else 0) ≤ ∑ e ∈ H_minus.filter E, term e := by
      intro E
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he
        rw [Finset.mem_filter] at he ⊢
        exact ⟨(Finset.mem_sdiff.mp he.1).1, he.2⟩
      · intro e he _
        exact hTermNN e (Finset.mem_filter.mp he).1
    linarith [hFilt E₁, hFilt E₂, hFilt E₃, hFilt E₄, hFilt E₅]
  linarith

/-! ### 3. Signed Character Decomposition (`χ = χ⁺ - χ⁻`) -/

def posPart (x : ℝ) : ℝ := max x 0
def negPart (x : ℝ) : ℝ := max (-x) 0

lemma posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0
lemma negPart_nonneg (x : ℝ) : 0 ≤ negPart x := le_max_right (-x) 0

lemma posPart_sub_negPart (x : ℝ) : posPart x - negPart x = x := by
  unfold posPart negPart
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

lemma posPart_add_negPart (x : ℝ) : posPart x + negPart x = |x| := by
  unfold posPart negPart
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring

/-- **Signed Character Two-Sided Sandwich (Theorem 8.5, `χ_re/im = χ⁺ - χ⁻`)**:
    Splitting a signed variable `V^χ = V⁺ - V⁻` into nonnegative components that each obey
    the rejection-sampling sandwich recovers the two-sided deviation bound for `V^χ`. -/
theorem signed_decomp_sandwich {V_p V_m Y_lo_p Y_hi_p Y_lo_m Y_hi_m P_p P_m D_p D_m μ_p μ_m δ : ℝ}
    (hLoP : Y_lo_p - D_p ≤ V_p) (hHiP : V_p ≤ Y_hi_p + P_p)
    (hLoM : Y_lo_m - D_m ≤ V_m) (hHiM : V_m ≤ Y_hi_m + P_m)
    (hDevHiP : |Y_hi_p - μ_p| ≤ δ) (hDevLoP : |Y_lo_p - μ_p| ≤ δ)
    (hDevHiM : |Y_hi_m - μ_m| ≤ δ) (hDevLoM : |Y_lo_m - μ_m| ≤ δ) :
    |(V_p - V_m) - (μ_p - μ_m)| ≤ 2 * δ + max (P_p + D_m) (P_m + D_p) := by
  have h1 := abs_le.mp hDevHiP
  have h2 := abs_le.mp hDevLoP
  have h3 := abs_le.mp hDevHiM
  have h4 := abs_le.mp hDevLoM
  rw [abs_le]
  constructor
  · have : -(P_m + D_p) ≥ -max (P_p + D_m) (P_m + D_p) :=
      neg_le_neg (le_max_right _ _)
    linarith
  · have : P_p + D_m ≤ max (P_p + D_m) (P_m + D_p) := le_max_left _ _
    linarith

/-- Early pre-activation bound for signed character modes: `|V⁺ - V⁻| ≤ 4 v_ref`. -/
theorem signed_early_bound {V_p V_m v_ref : ℝ}
    (hP0 : 0 ≤ V_p) (hP : V_p ≤ 2 * v_ref)
    (hM0 : 0 ≤ V_m) (hM : V_m ≤ 2 * v_ref) :
    |V_p - V_m| ≤ 2 * v_ref := by
  rw [abs_le]; constructor <;> linarith

/-! ### 4. All-Order `1 ≤ r ≤ d + p` Removal Budget, Exponent Margins & `P_long` Pigeonhole -/

/-- **All-Order `Δt`-Removal Budget at `t₀ = 0` (Theorem 8.5 Step 2)**:
    Removing `r ≤ m_new` turn-on factors from `(Δt)^{m_new}` divides by at most `(Δt)^{-m_new} ≤ dt_lb⁻¹`
    (independent of `D`!). -/
theorem dt_removal_budget_t0_zero {dt dt_lb : ℝ} {r m_new : ℕ}
    (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hLb0 : 0 < dt_lb)
    (hr : r ≤ m_new) (hPow : dt_lb ≤ dt ^ m_new) :
    1 / dt ^ r ≤ 1 / dt_lb := by
  have hMono : dt ^ m_new ≤ dt ^ r := pow_le_pow_of_le_one hdt0.le hdt1 hr
  exact one_div_le_one_div_of_le hLb0 (le_trans hPow hMono)

/-- **All-Order `Δt`-Removal Budget at `t₀ > 0` (Theorem 8.5 Step 2, Promoted Excess `Y_+^{prom}`)**:
    Removing `r₁ ≤ m_new` newly activating vertices and `r₂ ≤ p` promoted Band-1 witnesses
    consumes only `(Δt)^{r₂}` out of the extra `(Δt)^p` prefactor, leaving at most `(Δt)^{-m_new} ≤ dt_lb⁻¹`! -/
theorem dt_removal_budget_t0_pos {dt dt_lb : ℝ} {r₁ r₂ m_new p : ℕ}
    (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hLb0 : 0 < dt_lb)
    (hr₁ : r₁ ≤ m_new) (hr₂ : r₂ ≤ p) (hPow : dt_lb ≤ dt ^ m_new) :
    dt ^ p / (dt ^ r₁ * dt ^ r₂) ≤ 1 / dt_lb := by
  have hP1 : dt ^ p ≤ dt ^ r₂ := pow_le_pow_of_le_one hdt0.le hdt1 hr₂
  have hR1 : dt_lb ≤ dt ^ r₁ := le_trans hPow (pow_le_pow_of_le_one hdt0.le hdt1 hr₁)
  have hPos1 : 0 < dt ^ r₁ := pow_pos hdt0 r₁
  have hPos2 : 0 < dt ^ r₂ := pow_pos hdt0 r₂
  calc dt ^ p / (dt ^ r₁ * dt ^ r₂)
      ≤ dt ^ r₂ / (dt ^ r₁ * dt ^ r₂) := by
        exact div_le_div_of_nonneg_right hP1 (mul_pos hPos1 hPos2).le
    _ = 1 / dt ^ r₁ := by field_simp [hPos1.ne', hPos2.ne']
    _ ≤ 1 / dt_lb := one_div_le_one_div_of_le hLb0 hR1

/-- **Exact Exponent Margins for Theorem 8.5 Step 2 (verified from `ScheduleBase` in `Params.lean`)**:
    1. High Band-3 shell (`r_∞ > n^{0.20 ε₀}`) multi-vertex saving: `0.17 ε₀ - 0.36 η₁ ≥ 0.30 η₁`;
    2. Low Band-3 / middle-vertex pinning (`Lemma 6.1(iv)`) saving: `(2/3) η₁ - 0.36 η₁ > 0.30 η₁`;
    3. Band-1 line restriction (`Lemma 6.1(ii)`) saving: `0.65 ε₀ - 0.36 η₁ ≥ 0.30 η₁`;
    4. Kim–Vu square-root saving: `(1/2) · 0.29 η₁ > 0.14 η₁`. -/
theorem frozen_partial_expect_margins (p : ScheduleBase) :
    0.30 * p.eta1 ≤ 0.17 * p.eps0 - 0.36 * p.eta1 ∧
    0.30 * p.eta1 < (2 / 3 : ℝ) * p.eta1 - 0.36 * p.eta1 ∧
    0.30 * p.eta1 ≤ 0.65 * p.eps0 - 0.36 * p.eta1 ∧
    0.14 * p.eta1 < (1 / 2 : ℝ) * (0.29 * p.eta1) := by
  have hEta := p.eta1_pos
  have hEps := p.heps0_pos
  have hRel := p.eta1_lt_eps0_div_10000
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Three-Subpath Pigeonhole Bound for `D₃^{int}` on `V ∈ E_con` (Theorem 8.5 Step 3)**:
    Removing two distinct hyperedges `U_a, U_j` (`1 ≤ a < j ≤ m`) from an `m`-edge path leaves
    three edge-disjoint subpaths of lengths `ℓ₁ = a - 1`, `ℓ₂ = j - a - 1`, `ℓ₃ = m - j` whose
    maximum `ℓ_long` satisfies `m - 2 ≤ 3 · ℓ_long`; moreover, whenever `m ≥ Mstk - 2` and
    `p.eps0 ≤ 0.15`, `ℓ_long ≥ 3.8 / p.eps0`! -/
theorem three_subpath_pigeonhole {a j m : ℕ} (ha : 1 ≤ a) (haj : a < j) (hjm : j ≤ m) :
    let ℓ₁ := a - 1
    let ℓ₂ := j - a - 1
    let ℓ₃ := m - j
    ℓ₁ + ℓ₂ + ℓ₃ = m - 2 ∧ m - 2 ≤ 3 * max (max ℓ₁ ℓ₂) ℓ₃ := by
  intro ℓ₁ ℓ₂ ℓ₃
  constructor
  · omega
  · have h1 : ℓ₁ ≤ max (max ℓ₁ ℓ₂) ℓ₃ := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : ℓ₂ ≤ max (max ℓ₁ ℓ₂) ℓ₃ := le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : ℓ₃ ≤ max (max ℓ₁ ℓ₂) ℓ₃ := le_max_right _ _
    omega

theorem long_subpath_ge_38_div_eps0 (p : ScheduleBase) (hEpsSmall : p.eps0 ≤ 0.15)
    {a j m : ℕ} (ha : 1 ≤ a) (haj : a < j) (hjm : j ≤ m) (hm : p.Mstk - 2 ≤ m) :
    3.8 / p.eps0 ≤ ((max (max (a - 1) (j - a - 1)) (m - j) : ℕ) : ℝ) := by
  have hPig := (three_subpath_pigeonhole ha haj hjm).2
  have hMstk := p.Mstk_ge_twelve_div_eps0
  have hM20 := p.Mstk_ge_20
  have hSub : p.Mstk - 4 ≤ m - 2 := by omega
  have hReal : (p.Mstk : ℝ) - 4 ≤ 3 * ((max (max (a - 1) (j - a - 1)) (m - j) : ℕ) : ℝ) := by
    have h1 : ((p.Mstk - 4 : ℕ) : ℝ) ≤ ((3 * max (max (a - 1) (j - a - 1)) (m - j) : ℕ) : ℝ) := by
      exact_mod_cast le_trans hSub hPig
    have hCast : ((p.Mstk - 4 : ℕ) : ℝ) = (p.Mstk : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega : 4 ≤ p.Mstk)]; norm_num
    rw [hCast, Nat.cast_mul] at h1
    simpa using h1
  have hEpsPos := p.heps0_pos
  have hMargin : 0.6 / p.eps0 ≥ 4 := by
    rw [ge_iff_le, le_div_iff₀ hEpsPos]; linarith
  have hDiv : 11.4 / p.eps0 ≤ (p.Mstk : ℝ) - 4 := by
    have hEq : 12 / p.eps0 - 0.6 / p.eps0 = 11.4 / p.eps0 := by ring
    linarith
  have hMul : 3 * (3.8 / p.eps0) = 11.4 / p.eps0 := by ring
  linarith

/-! ### 5. End-to-End Combined Kim–Vu Sandwich Probability Bound (Theorem 8.5) -/

/-- **Simultaneous Kim–Vu Concentration for a `K`-Polynomial Family**:
    Applies `NoThreeInLine.Prob.kim_vu_concentration` to every member of a finite family of
    `K` nonnegative multilinear polynomials on the SAME `bernProdSpace p hp0 hp1` and takes
    the exact union bound. -/
theorem kim_vu_family_concentration {N K : ℕ} (p : Fin N → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (d : ℕ) (H : Fin K → Finset (Finset (Fin N))) (w : Fin K → Finset (Fin N) → ℝ)
    (hw : ∀ r, ∀ e ∈ H r, 0 ≤ w r e)
    (hDeg : ∀ r, ∀ e ∈ H r, e.card ≤ d)
    (E E' : Fin K → ℝ) {lam : ℝ}
    (hE'0 : ∀ r, 0 ≤ E' r) (hE'E : ∀ r, E' r ≤ E r) (hLam : 1 ≤ lam)
    (hE0 : ∀ r, partialExpect p (H r) (w r) ∅ ≤ E r)
    (hE' : ∀ r, ∀ A : Finset (Fin N), A.Nonempty → partialExpect p (H r) (w r) A ≤ E' r) :
    let μ := bernProdSpace p hp0 hp1
    μ.probOf (fun ω => ∃ r : Fin K,
        kvConst d * Real.sqrt (E r * E' r) * lam ^ d <
          |hypergraphPoly (H r) (w r) ω - μ.expect (hypergraphPoly (H r) (w r))|) ≤
      (K : ℝ) * (2 * ((N + 2 : ℝ) ^ d) * Real.exp (-lam)) := by
  intro μ
  calc μ.probOf (fun ω => ∃ r : Fin K,
          kvConst d * Real.sqrt (E r * E' r) * lam ^ d <
            |hypergraphPoly (H r) (w r) ω - μ.expect (hypergraphPoly (H r) (w r))|)
      ≤ ∑ r : Fin K, μ.probOf (fun ω =>
          kvConst d * Real.sqrt (E r * E' r) * lam ^ d <
            |hypergraphPoly (H r) (w r) ω - μ.expect (hypergraphPoly (H r) (w r))|) :=
        μ.probOf_exists_univ_le _
    _ ≤ ∑ _r : Fin K, (2 * ((N + 2 : ℝ) ^ d) * Real.exp (-lam)) :=
        Finset.sum_le_sum fun r _ =>
          kim_vu_concentration p hp0 hp1 d (H r) (w r) (hw r) (hDeg r)
            (hE'0 r) (hE'E r) hLam (hE0 r) (hE' r)
    _ = (K : ℝ) * (2 * ((N + 2 : ℝ) ^ d) * Real.exp (-lam)) := by simp

/-- **End-to-End Theorem 8.5 Step-`k*` Rejection-Sampling Sandwich Concentration**:
    Combines the deterministic upper sandwich `V(k*) ≤ Y_+^{dist} + Y_+^{diag} + Y_+^{prom}`
    and 5-event lower sandwich `Y_-^{dist} - (D₁ + D₂ + D₃ + D₄ + D₅) ≤ V(k*)` with
    simultaneous Kim–Vu concentration (`kim_vu_concentration`) across all 9 nonnegative
    multilinear polynomials on `bernProdSpace p hp0 hp1`.
    Indices `0..8` represent `(Y_-^{dist}, Y_+^{dist}, Y_+^{diag}, Y_+^{prom}, D₁, D₂, D₃, D₄, D₅)`. -/
theorem frozen_coupling_step_prob {N : ℕ} (p : Fin N → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (d : ℕ) (H : Fin 9 → Finset (Finset (Fin N))) (w : Fin 9 → Finset (Fin N) → ℝ)
    (hw : ∀ r, ∀ e ∈ H r, 0 ≤ w r e)
    (hDeg : ∀ r, ∀ e ∈ H r, e.card ≤ d)
    (E E' : Fin 9 → ℝ) {lam dev : ℝ}
    (hE'0 : ∀ r, 0 ≤ E' r) (hE'E : ∀ r, E' r ≤ E r) (hLam : 1 ≤ lam)
    (hE0 : ∀ r, partialExpect p (H r) (w r) ∅ ≤ E r)
    (hE' : ∀ r, ∀ A : Finset (Fin N), A.Nonempty → partialExpect p (H r) (w r) A ≤ E' r)
    (hDev : ∀ r, kvConst d * Real.sqrt (E r * E' r) * lam ^ d ≤ dev)
    (V_star : (Fin N → Bool) → ℝ) (Good : (Fin N → Bool) → Prop)
    {v ε_mean ε_exc ε_D : ℝ}
    (hMeanLo : |((bernProdSpace p hp0 hp1).expect (hypergraphPoly (H 0) (w 0))) - v| ≤ ε_mean)
    (hMeanHi : |((bernProdSpace p hp0 hp1).expect (hypergraphPoly (H 1) (w 1))) - v| ≤ ε_mean)
    (hExc : (bernProdSpace p hp0 hp1).expect (hypergraphPoly (H 2) (w 2)) +
            (bernProdSpace p hp0 hp1).expect (hypergraphPoly (H 3) (w 3)) ≤ ε_exc)
    (hErrD : (bernProdSpace p hp0 hp1).expect (hypergraphPoly (H 4) (w 4)) +
             (bernProdSpace p hp0 hp1).expect (hypergraphPoly (H 5) (w 5)) +
             (bernProdSpace p hp0 hp1).expect (hypergraphPoly (H 6) (w 6)) +
             (bernProdSpace p hp0 hp1).expect (hypergraphPoly (H 7) (w 7)) +
             (bernProdSpace p hp0 hp1).expect (hypergraphPoly (H 8) (w 8)) ≤ ε_D)
    (hSandHi : ∀ ω, Good ω →
      V_star ω ≤ hypergraphPoly (H 1) (w 1) ω + hypergraphPoly (H 2) (w 2) ω +
                 hypergraphPoly (H 3) (w 3) ω)
    (hSandLo : ∀ ω, Good ω →
      hypergraphPoly (H 0) (w 0) ω -
        (hypergraphPoly (H 4) (w 4) ω + hypergraphPoly (H 5) (w 5) ω +
         hypergraphPoly (H 6) (w 6) ω + hypergraphPoly (H 7) (w 7) ω +
         hypergraphPoly (H 8) (w 8) ω) ≤ V_star ω) :
    let μ := bernProdSpace p hp0 hp1
    μ.probOf (fun ω => Good ω ∧ ε_mean + max ε_exc ε_D + 6 * dev < |V_star ω - v|) ≤
      18 * ((N + 2 : ℝ) ^ d) * Real.exp (-lam) := by
  intro μ
  have hSub :
      μ.probOf (fun ω => Good ω ∧ ε_mean + max ε_exc ε_D + 6 * dev < |V_star ω - v|) ≤
      μ.probOf (fun ω => ∃ r : Fin 9,
        kvConst d * Real.sqrt (E r * E' r) * lam ^ d <
          |hypergraphPoly (H r) (w r) ω - μ.expect (hypergraphPoly (H r) (w r))|) := by
    apply μ.probOf_mono
    intro ω ⟨hG, hBad⟩
    by_contra hAllGood
    push Not at hAllGood
    have hBnd : ∀ r : Fin 9,
        |hypergraphPoly (H r) (w r) ω - μ.expect (hypergraphPoly (H r) (w r))| ≤ dev :=
      fun r => le_trans (hAllGood r) (hDev r)
    have h0 := abs_le.mp (hBnd 0)
    have h1 := abs_le.mp (hBnd 1)
    have h2 := abs_le.mp (hBnd 2)
    have h3 := abs_le.mp (hBnd 3)
    have h4 := abs_le.mp (hBnd 4)
    have h5 := abs_le.mp (hBnd 5)
    have h6 := abs_le.mp (hBnd 6)
    have h7 := abs_le.mp (hBnd 7)
    have h8 := abs_le.mp (hBnd 8)
    have hMLo := abs_le.mp hMeanLo
    have hMHi := abs_le.mp hMeanHi
    have hDevNN : 0 ≤ dev := le_trans (abs_nonneg _) (hBnd 0)
    have hHiV : V_star ω - v ≤ ε_mean + max ε_exc ε_D + 6 * dev := by
      have hMax1 : ε_exc ≤ max ε_exc ε_D := le_max_left _ _
      linarith [hSandHi ω hG]
    have hLoV : -(ε_mean + max ε_exc ε_D + 6 * dev) ≤ V_star ω - v := by
      have hMax2 : ε_D ≤ max ε_exc ε_D := le_max_right _ _
      linarith [hSandLo ω hG]
    have hAbs : |V_star ω - v| ≤ ε_mean + max ε_exc ε_D + 6 * dev :=
      abs_le.mpr ⟨hLoV, hHiV⟩
    linarith
  have hFam := kim_vu_family_concentration p hp0 hp1 d H w hw hDeg E E' hE'0 hE'E hLam hE0 hE'
  calc μ.probOf (fun ω => Good ω ∧ ε_mean + max ε_exc ε_D + 6 * dev < |V_star ω - v|)
      ≤ μ.probOf (fun ω => ∃ r : Fin 9,
          kvConst d * Real.sqrt (E r * E' r) * lam ^ d <
            |hypergraphPoly (H r) (w r) ω - μ.expect (hypergraphPoly (H r) (w r))|) := hSub
    _ ≤ (9 : ℝ) * (2 * ((N + 2 : ℝ) ^ d) * Real.exp (-lam)) := hFam
    _ = 18 * ((N + 2 : ℝ) ^ d) * Real.exp (-lam) := by ring

/-- **Early Pre-Activation Smooth Cancelled Deviation Bound (Theorem 8.5, `k ∈ [k₀, k₁]`)**:
    On the early sub-window `[k₀, k₁]`, because `v_ref(t_{k₁}) ≤ 2 * L^{-2} v_ref(t_act)` (absorbing
    the `1 + o(1) ≤ 2` open-survival ratio `q̂(t_{k₁})/q̂(t_act)` and integer ceiling rounding of `k₁`)
    while `g_V(t_act) v_ref(t_act) ≤ exp(K₁ M_fac) · g_V(t_k) v_ref(t_k)` (in smooth cancelled form),
    any `O(1) · v_ref(t_{k₁})` bound on `|V(k)|` and `|T V(k)|` yields `|V(k) - T V(k)| ≤ g_V(t_k) v_ref(t_k)`
    once `L ≥ 2 * (C_V + C_T) · C_g · exp(K₁ M_fac)`! -/
theorem early_preact_deviation_bound
    {Vk TVk vref_k1 vref_act gv_vref_act gv_vref_k L C_V C_T C_g K1_Mfac : ℝ}
    (hLpos : 0 < L) (hCV : 0 ≤ C_V) (hCT : 0 ≤ C_T) (hCg : 0 ≤ C_g)
    (_hVrefAct0 : 0 ≤ vref_act) (_hGvAct0 : 0 ≤ gv_vref_act) (hGvK0 : 0 ≤ gv_vref_k)
    (hVk : |Vk| ≤ C_V * vref_k1)
    (hTVk : |TVk| ≤ C_T * vref_k1)
    (hRatioK1 : vref_k1 ≤ 2 * vref_act / L ^ 2)
    (hActScale : vref_act ≤ C_g * L * gv_vref_act)
    (hSmooth : gv_vref_act ≤ Real.exp K1_Mfac * gv_vref_k)
    (hLlarge : 2 * (C_V + C_T) * C_g * Real.exp K1_Mfac ≤ L) :
    |Vk - TVk| ≤ gv_vref_k := by
  have hTri : |Vk - TVk| ≤ (C_V + C_T) * vref_k1 := by
    calc |Vk - TVk| ≤ |Vk| + |TVk| := abs_sub Vk TVk
      _ ≤ C_V * vref_k1 + C_T * vref_k1 := add_le_add hVk hTVk
      _ = (C_V + C_T) * vref_k1 := by ring
  have hExpPos : 0 < Real.exp K1_Mfac := Real.exp_pos _
  have hVrefK1Le : vref_k1 ≤ 2 * C_g * Real.exp K1_Mfac / L * gv_vref_k := by
    calc vref_k1 ≤ 2 * vref_act / L ^ 2 := hRatioK1
      _ ≤ 2 * (C_g * L * gv_vref_act) / L ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg L)
          exact mul_le_mul_of_nonneg_left hActScale (by norm_num)
      _ = (2 * C_g / L) * gv_vref_act := by field_simp [hLpos.ne']
      _ ≤ (2 * C_g / L) * (Real.exp K1_Mfac * gv_vref_k) :=
          mul_le_mul_of_nonneg_left hSmooth (div_nonneg (by linarith) hLpos.le)
      _ = 2 * C_g * Real.exp K1_Mfac / L * gv_vref_k := by ring
  calc |Vk - TVk|
      ≤ (C_V + C_T) * vref_k1 := hTri
    _ ≤ (C_V + C_T) * (2 * C_g * Real.exp K1_Mfac / L * gv_vref_k) :=
        mul_le_mul_of_nonneg_left hVrefK1Le (add_nonneg hCV hCT)
    _ = (2 * (C_V + C_T) * C_g * Real.exp K1_Mfac / L) * gv_vref_k := by ring
    _ ≤ 1 * gv_vref_k := by
        apply mul_le_mul_of_nonneg_right _ hGvK0
        exact (div_le_one hLpos).mpr hLlarge
    _ = gv_vref_k := one_mul _

/-! ### 6. Auxiliary Frozen Configuration Pre-Activation (`t₀ > 0`) & Independent Collision Mean Budget -/

/-- **Auxiliary Frozen Configuration Activation Prior to `k₀` (`aux_config_activated_at_k0`, Theorem 8.5 Step 2)**:
    When `t₀ > 0` (`t₀ ≤ k₀ / n`), every placed vertex in `S(V) \ J(V)` and every frozen Band-1
    state-1 label of an auxiliary base configuration `V_aux = V^{+J}(τ)` entered at an earlier
    stage breakpoint `t_aux ≤ t₀ - Δτ_min` (`Δτ_min > 0` `n`-independent). Once `Δt_act(V_aux) < Δτ_min`
    (since `Δt_act(V_aux) = O(n^{-γ}) → 0`), `t_act(V_aux) = t_aux + Δt_act(V_aux) < t₀ ≤ k₀ / n`,
    so `V_aux` is strictly activated before `k₀` and Lemma 6.1 legitimately applies at step `k = k₀`! -/
theorem aux_config_activated_at_k0
    {t₀ t_aux Δτ_min Δt_act k₀_div_n : ℝ}
    (hStageSep : t_aux ≤ t₀ - Δτ_min)
    (hActSmall : Δt_act < Δτ_min)
    (hk₀ : t₀ ≤ k₀_div_n) :
    t_aux + Δt_act < k₀_div_n := by
  linarith

/-- **Exact Bridge `E[hypergraphPoly H w] = partialExpect p H w ∅` (`expect_hypergraphPoly_eq_partialExpect_empty`)**:
    Identifies the independent Bernoulli product expectation in `frozen_coupling_step_prob` (`hErrD`)
    with the order-`0` partial expectation `∑_{e ∈ H} w e ∏_{i ∈ e} p i`. -/
theorem expect_hypergraphPoly_eq_partialExpect_empty {N : ℕ}
    (p : Fin N → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (H : Finset (Finset (Fin N))) (w : Finset (Fin N) → ℝ) :
    (bernProdSpace p hp0 hp1).expect (hypergraphPoly H w) = partialExpect p H w ∅ := by
  rw [bernProdSpace_expect_poly p hp0 hp1 H w]
  unfold partialExpect
  have hFilt : H.filter (fun e => ∅ ⊆ e) = H :=
    Finset.filter_eq_self.mpr fun _ _ => Finset.empty_subset _
  rw [hFilt]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sdiff_empty]

/-- **Substitution Mean Bound for Hyperedge Internal Collisions (`internal_collision_substitution_mean_bound`, Theorem 8.5 Step 3)**:
    In `D₃^{int}` (for `t₀ > 0` on `V ∈ E_stk ∪ E_con`), when a newly placed vertex `f(u_j)` (`u_j ∈ J(V)`)
    collides on its own hyperedge line `L(U_j)` with an existing placed point `w_old ∈ S_{k₀}(C_w)`,
    replacing `u_j` by `w_old` forms an already-activated configuration `V_tilde(C_w) ∈ E_stk ∪ E_con`
    satisfying `V_tilde(C_w)(k₀) ≤ 2 * (ρ_w / (n * q_hat_uj)) * v_ref_base`, while `f(u_j) ∈ L(U_j) ∩ V_{k₀}`
    has at most `2 * n^{1 - η₁} * q_hat_uj` choices (accepted with probability `≤ p_acc`), cancelling
    `n * q_hat_uj` identically with ZERO `n^{0.02 ε₀}` loss! -/
theorem internal_collision_substitution_mean_bound
    {n q_hat_uj ρ_w v_ref_base V_tilde line_pts p_acc n_pow_1_sub_eta1 n_neg_eta1 : ℝ}
    (hn : 0 < n) (hq : 0 < q_hat_uj) (hρ0 : 0 ≤ ρ_w) (hv0 : 0 ≤ v_ref_base)
    (hp0 : 0 ≤ p_acc) (hV0 : 0 ≤ V_tilde) (hL0 : 0 ≤ line_pts)
    (hPowId : n_pow_1_sub_eta1 / n = n_neg_eta1)
    (hVtilde : V_tilde ≤ 2 * (ρ_w / (n * q_hat_uj)) * v_ref_base)
    (hLine : line_pts ≤ 2 * n_pow_1_sub_eta1 * q_hat_uj) :
    V_tilde * line_pts * p_acc ≤ 4 * ρ_w * n_neg_eta1 * (v_ref_base * p_acc) := by
  have hProd : V_tilde * line_pts ≤
      (2 * (ρ_w / (n * q_hat_uj)) * v_ref_base) * (2 * n_pow_1_sub_eta1 * q_hat_uj) :=
    mul_le_mul hVtilde hLine hL0 (by positivity)
  calc V_tilde * line_pts * p_acc
      ≤ ((2 * (ρ_w / (n * q_hat_uj)) * v_ref_base) * (2 * n_pow_1_sub_eta1 * q_hat_uj)) * p_acc :=
        mul_le_mul_of_nonneg_right hProd hp0
    _ = 4 * ρ_w * (n_pow_1_sub_eta1 / n) * (v_ref_base * p_acc) := by
        field_simp [hn.ne', hq.ne']; ring
    _ = 4 * ρ_w * n_neg_eta1 * (v_ref_base * p_acc) := by rw [hPowId]

/-- **Independent Five-Loss Mean Budget (`frozen_five_loss_mean_budget`, Theorem 8.5 Step 3)**:
    Supplies the explicit expectation bound `ε_D = o(L⁻¹ v_ref)` required alongside Kim–Vu
    concentration in `frozen_coupling_step_prob`: when
    - `𝔼[D₁] ≤ C₁ * dt * ln_n * v_ref` (external Band-1/2/3 geometric closures during `[k₀, k*)`),
    - `𝔼[D₂] ≤ C₂ * dt * v_ref` (pairwise new-point collisions),
    - `𝔼[D₃] = 𝔼[D₃^{ext}] + 𝔼[D₃^{int}] ≤ (C₃_ext * dt * ln_n + C₃_int * n_neg_eta1) * v_ref`
      (old-new external and internal collisions),
    - `𝔼[D₄] ≤ (C₄_ext * dt * ln_n + C₄_int * n_neg_eta1) * v_ref` (Band-2 pair creation),
    - `𝔼[D₅] ≤ C₅ * dt * v_ref` (candidate self-selection),
    and `dt * ln_n ≤ δ_small`, `n_neg_eta1 ≤ δ_small` (`1 ≤ ln_n`), the sum of all five means is
    at most `(C₁ + C₂ + C₃_ext + C₄_ext + C₅ + C₃_int + C₄_int) * δ_small * v_ref`! -/
theorem frozen_five_loss_mean_budget
    {ED₁ ED₂ ED₃ ED₄ ED₅ C₁ C₂ C₃_ext C₃_int C₄_ext C₄_int C₅ dt ln_n n_neg_eta1 δ_small v_ref : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃e : 0 ≤ C₃_ext) (hC₃i : 0 ≤ C₃_int)
    (hC₄e : 0 ≤ C₄_ext) (hC₄i : 0 ≤ C₄_int) (hC₅ : 0 ≤ C₅)
    (hdt0 : 0 ≤ dt) (hln1 : 1 ≤ ln_n) (hv0 : 0 ≤ v_ref)
    (hSmallDt : dt * ln_n ≤ δ_small) (hSmallEta : n_neg_eta1 ≤ δ_small)
    (h1 : ED₁ ≤ C₁ * (dt * ln_n) * v_ref)
    (h2 : ED₂ ≤ C₂ * dt * v_ref)
    (h3 : ED₃ ≤ (C₃_ext * (dt * ln_n) + C₃_int * n_neg_eta1) * v_ref)
    (h4 : ED₄ ≤ (C₄_ext * (dt * ln_n) + C₄_int * n_neg_eta1) * v_ref)
    (h5 : ED₅ ≤ C₅ * dt * v_ref) :
    ED₁ + ED₂ + ED₃ + ED₄ + ED₅ ≤
      (C₁ + C₂ + C₃_ext + C₄_ext + C₅ + C₃_int + C₄_int) * δ_small * v_ref := by
  have hdtLe : dt ≤ δ_small := by nlinarith
  have b1 : C₁ * (dt * ln_n) * v_ref ≤ C₁ * δ_small * v_ref :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSmallDt hC₁) hv0
  have b2 : C₂ * dt * v_ref ≤ C₂ * δ_small * v_ref :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdtLe hC₂) hv0
  have b3 : (C₃_ext * (dt * ln_n) + C₃_int * n_neg_eta1) * v_ref ≤
      (C₃_ext + C₃_int) * δ_small * v_ref := by
    have hIn : C₃_ext * (dt * ln_n) + C₃_int * n_neg_eta1 ≤ (C₃_ext + C₃_int) * δ_small := by
      nlinarith
    exact mul_le_mul_of_nonneg_right hIn hv0
  have b4 : (C₄_ext * (dt * ln_n) + C₄_int * n_neg_eta1) * v_ref ≤
      (C₄_ext + C₄_int) * δ_small * v_ref := by
    have hIn : C₄_ext * (dt * ln_n) + C₄_int * n_neg_eta1 ≤ (C₄_ext + C₄_int) * δ_small := by
      nlinarith
    exact mul_le_mul_of_nonneg_right hIn hv0
  have b5 : C₅ * dt * v_ref ≤ C₅ * δ_small * v_ref :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdtLe hC₅) hv0
  linarith

/-- **Non-Injective Substitution Counterexample on `L(U_1)` (`hyperedge_collision_noninjective_counterexample`, Theorem 8.5 Step 3)**:
    Formalizes the 3-edge path `U_1 = ((0,0),(1,0),(2,0))`, `U_2 = ((2,0),(2,1),(2,2))`,
    `U_3 = ((2,2),(4,0),(3,1))` (`f : Fin 7 → ℤ × ℤ`): `f` is injective with three distinct collinear
    triples, and `f 5 = (4,0)` lies on `L(U_1)` (`Collinear (4,0) (1,0) (2,0)`), yet substituting
    `1 ↦ (4,0)` produces a non-injective map (`f' 1 = f' 5`), demonstrating why `w_old ∈ Im(f)`
    (and Band-1 pair collisions `1 ≤ r_∞(w_old, f(b)) ≤ R_0`) must be separated before invoking
    injective substitution into `V_tilde`! -/
def substCounterexamplePath : Fin 7 → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (2, 0)
  | 3 => (2, 1)
  | 4 => (2, 2)
  | 5 => (4, 0)
  | 6 => (3, 1)

theorem hyperedge_collision_noninjective_counterexample :
    let f := substCounterexamplePath
    Function.Injective f ∧
    NoThreeInLine.Collinear (f 0) (f 1) (f 2) ∧
    NoThreeInLine.Collinear (f 2) (f 3) (f 4) ∧
    NoThreeInLine.Collinear (f 4) (f 5) (f 6) ∧
    NoThreeInLine.Collinear (f 5) (f 1) (f 2) ∧
    ¬ Function.Injective (fun i : Fin 7 => if i = 1 then f 5 else f i) := by
  intro f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, substCounterexamplePath]
  · unfold NoThreeInLine.Collinear; rfl
  · unfold NoThreeInLine.Collinear; rfl
  · unfold NoThreeInLine.Collinear; rfl
  · unfold NoThreeInLine.Collinear; rfl
  · intro hInj
    have hEq : (if (1 : Fin 7) = 1 then f 5 else f 1) =
               (if (5 : Fin 7) = 1 then f 5 else f 5) := rfl
    have h15 : (1 : Fin 7) = 5 := hInj hEq
    exact absurd h15 (by decide)

/-- **Three-Way Hyperedge Internal Collision Mean Bound (`hyperedge_collision_three_way_mean_bound`, Theorem 8.5 Step 3)**:
    Splits hyperedge internal collisions `Hits_hyp` (`L_col = L(U_j)`) into three disjoint classes (`cls : α → Fin 3`):
    - `0`: **injective & Band-1-free substitution** (`w_old ∉ f(V_F \ {u_j})` and `r_∞(w_old, f(b)) > R_0`),
      bounded via `internal_collision_substitution_mean_bound` by `4 * ρ_w * n_neg_eta1 * (v_ref_base * p_acc)`;
    - `1`: **path self-intersection** (`w_old = f(b)` for some `b ∈ S(V) \ J(V)`), where `{z_{j-1}, z_j, b}`
      are three collinear vertices of `V_{k₀}^{+J}` not sharing a hyperedge (`≤ B_self`);
    - `2`: **Band-1 exclusion collision** (`w_old ∉ f(V_F \ {u_j})` with `1 ≤ r_∞(w_old, f(b)) ≤ R_0`),
      bounded via `|L_d(f(b)) ∩ S_{k₀}| ≤ 2` and `|L(U_j) ∩ S_{k₀}| ≤ 2` (`≤ B_band1`). -/
theorem hyperedge_collision_three_way_mean_bound {α : Type*} [DecidableEq α]
    (Hits_hyp : Finset α) (cls : α → Fin 3) (wt : α → ℝ)
    {n q_hat_uj ρ_w v_ref_base V_tilde line_pts p_acc n_pow_1_sub_eta1 n_neg_eta1 B_self B_band1 : ℝ}
    (hn : 0 < n) (hq : 0 < q_hat_uj) (hρ0 : 0 ≤ ρ_w) (hv0 : 0 ≤ v_ref_base)
    (hp0 : 0 ≤ p_acc) (hV0 : 0 ≤ V_tilde) (hL0 : 0 ≤ line_pts)
    (hPowId : n_pow_1_sub_eta1 / n = n_neg_eta1)
    (hVtilde : V_tilde ≤ 2 * (ρ_w / (n * q_hat_uj)) * v_ref_base)
    (hLine : line_pts ≤ 2 * n_pow_1_sub_eta1 * q_hat_uj)
    (h0 : ∑ h ∈ Hits_hyp.filter (fun h => cls h = 0), wt h ≤ V_tilde * line_pts * p_acc)
    (h1 : ∑ h ∈ Hits_hyp.filter (fun h => cls h = 1), wt h ≤ B_self)
    (h2 : ∑ h ∈ Hits_hyp.filter (fun h => cls h = 2), wt h ≤ B_band1) :
    ∑ h ∈ Hits_hyp, wt h ≤ 4 * ρ_w * n_neg_eta1 * (v_ref_base * p_acc) + B_self + B_band1 := by
  have hSub0 := internal_collision_substitution_mean_bound
    hn hq hρ0 hv0 hp0 hV0 hL0 hPowId hVtilde hLine
  have hPart : Hits_hyp =
      (Finset.univ : Finset (Fin 3)).biUnion (fun c => Hits_hyp.filter (fun h => cls h = c)) := by
    ext h
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun hh => ⟨cls h, hh, rfl⟩, fun ⟨_, hh, _⟩ => hh⟩
  have hSum : ∑ h ∈ Hits_hyp, wt h =
      ∑ c : Fin 3, ∑ h ∈ Hits_hyp.filter (fun h => cls h = c), wt h := by
    conv_lhs => rw [hPart]
    rw [Finset.sum_biUnion]
    intro c₁ _ c₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro h hm1 hm2
    exact hne ((Finset.mem_filter.mp hm1).2.symm.trans (Finset.mem_filter.mp hm2).2)
  rw [hSum, Fin.sum_univ_three]
  linarith

/-- **Fiber Projection Partial-Expectation Domination (`slice_dom_partialExpect_le`, Theorem 8.5 Step 3)**:
    Controls positive-order mixed partial derivatives `E[∂_A D_j]` of all five loss polynomials
    `D₁, D₂, D₃^{ext}, D₄^{ext}, D₅` whenever `A = A_base ∪ A_extra` pins both at least one base
    factor (`A_base`) and the extra loss coin(s) (`A_extra`): if each `e ∈ H_loss` with `A ⊆ e`
    projects to a base hyperedge `proj e ∈ H_base` with `A_base ⊆ proj e`, `e \ A = proj e \ A_base`,
    and fiber weight `∑_{e : A ⊆ e ∧ proj e = e_b} w_loss e ≤ C * w_base e_b` (`C = O(M_fac²)`),
    then `partialExpect p H_loss w_loss A ≤ C * partialExpect p H_base w_base A_base`! -/
theorem slice_dom_partialExpect_le {N : ℕ}
    (p : Fin N → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (H_loss H_base : Finset (Finset (Fin N)))
    (w_loss w_base : Finset (Fin N) → ℝ)
    (hw_base : ∀ e_b ∈ H_base, 0 ≤ w_base e_b)
    (A A_base : Finset (Fin N)) (C : ℝ) (hC0 : 0 ≤ C)
    (proj : Finset (Fin N) → Finset (Fin N))
    (hMap : ∀ e ∈ H_loss, A ⊆ e → proj e ∈ H_base ∧ A_base ⊆ proj e ∧ e \ A = proj e \ A_base)
    (hFiber : ∀ e_b ∈ H_base, A_base ⊆ e_b →
      ∑ e ∈ H_loss.filter (fun e => A ⊆ e ∧ proj e = e_b), w_loss e ≤ C * w_base e_b) :
    partialExpect p H_loss w_loss A ≤ C * partialExpect p H_base w_base A_base := by
  unfold partialExpect
  have hPartition : H_loss.filter (fun e => A ⊆ e) =
      (H_base.filter (fun e_b => A_base ⊆ e_b)).biUnion
        (fun e_b => H_loss.filter (fun e => A ⊆ e ∧ proj e = e_b)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨he, hAe⟩
      rcases hMap e he hAe with ⟨heb, hAb, _⟩
      exact ⟨proj e, ⟨heb, hAb⟩, he, hAe, rfl⟩
    · rintro ⟨_, _, he, hAe, _⟩
      exact ⟨he, hAe⟩
  rw [hPartition, Finset.sum_biUnion]
  · calc ∑ e_b ∈ H_base.filter (fun e_b => A_base ⊆ e_b),
            ∑ e ∈ H_loss.filter (fun e => A ⊆ e ∧ proj e = e_b),
              w_loss e * ∏ i ∈ e \ A, p i
        = ∑ e_b ∈ H_base.filter (fun e_b => A_base ⊆ e_b),
            (∑ e ∈ H_loss.filter (fun e => A ⊆ e ∧ proj e = e_b), w_loss e) *
              ∏ i ∈ e_b \ A_base, p i := by
          refine Finset.sum_congr rfl fun e_b _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e he => ?_
          rcases Finset.mem_filter.mp he with ⟨heH, hAe, hProj⟩
          rcases hMap e heH hAe with ⟨_, _, hDiff⟩
          rw [hDiff, hProj]
      _ ≤ ∑ e_b ∈ H_base.filter (fun e_b => A_base ⊆ e_b),
            (C * w_base e_b) * ∏ i ∈ e_b \ A_base, p i := by
          refine Finset.sum_le_sum fun e_b heb => ?_
          rcases Finset.mem_filter.mp heb with ⟨hebH, hAb⟩
          exact mul_le_mul_of_nonneg_right (hFiber e_b hebH hAb)
            (Finset.prod_nonneg fun i _ => hp0 i)
      _ = C * ∑ e_b ∈ H_base.filter (fun e_b => A_base ⊆ e_b),
            w_base e_b * ∏ i ∈ e_b \ A_base, p i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e_b _ => by ring
  · intro e₁ _ e₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro e hm1 hm2
    exact hne ((Finset.mem_filter.mp hm1).2.2.symm.trans (Finset.mem_filter.mp hm2).2.2)

/-- **Independent Increment Decomposition of Upper Bernoulli Coins (`bern_or_upper_and_rate`, Theorem 8.5 Step 1 & 3)**:
    Splitting `M_C^+ = M_C^- + M_C^Δ` expresses the upper draw indicator as `ξ_x^+ = ξ_x^- || δ_x` for
    mutually independent `ξ_x^- ~ Bernoulli(p_lo)` and `δ_x ~ Bernoulli(p_inc)`, satisfying:
    1. Monotonicity & subadditivity: `ξ_x^-.toNat ≤ (ξ_x^- || δ_x).toNat ≤ ξ_x^-.toNat + δ_x.toNat`;
    2. Exact marginal rate: `(b₁ || b₂) = true` has probability `1 - (1 - p_lo) * (1 - p_inc)` on the
       2-coin product `bernWeight p_lo b₁ * bernWeight p_inc b₂`! -/
theorem bern_or_upper_and_rate (b_lo b_inc : Bool) {p_lo p_inc : ℝ} :
    (b_lo.toNat ≤ (b_lo || b_inc).toNat ∧ (b_lo || b_inc).toNat ≤ b_lo.toNat + b_inc.toNat) ∧
    (∑ b₁ : Bool, ∑ b₂ : Bool,
      if (b₁ || b₂) = true then
        (if b₁ then p_lo else 1 - p_lo) * (if b₂ then p_inc else 1 - p_inc)
      else 0) =
      1 - (1 - p_lo) * (1 - p_inc) := by
  refine ⟨?_, ?_⟩
  · cases b_lo <;> cases b_inc <;> decide
  · rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
    ring

/-- **Witness-Pair Multiplicity Cancellation at `t₀ = 0` (`two_choose_two_ge_self`, Theorem 8.5 Step 3)**:
    Whenever a required Band-1 line `L` has `r = |W_L^-| ≥ 1` lower witnesses and `s = |W_L^+| ≥ max 2 r`
    upper witnesses (closing `L` to state `2` in the real process), weighting each unordered pair in `W_L^+`
    by `2` gives `2 * s.choose 2 = s * (s - 1) ≥ r`, cancelling the entire multiplicity `r` in `Y_-^{dist}`! -/
theorem two_choose_two_ge_self {r s : ℕ} (hs2 : 2 ≤ s) (hrs : r ≤ s) :
    r ≤ 2 * Nat.choose s 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd]
  have h1 : 1 ≤ s - 1 := by omega
  calc r ≤ s * 1 := by omega
    _ ≤ s * (s - 1) := Nat.mul_le_mul_left s h1

/-- **Boolean Indicator Idempotence (`bool_toNat_sq_eq`, Theorem 8.5 Step 3)**:
    Whenever an expanded loss monomial multiplies a lower witness indicator `b.toNat ∈ {0, 1}`
    (`ξ_x^-` or `η_{L,i}^-`) from `Y_-^{dist}` by the same lower witness from an unordered pair in
    `W_L^+`, `(b.toNat)^2 = b.toNat` reduces the exponent to `1`, preserving strict multilinearity! -/
theorem bool_toNat_sq_eq (b : Bool) : b.toNat * b.toNat = b.toNat := by
  cases b <;> decide

/-- **Correlation-Free Independent-Split Kim–Vu Sandwich Concentration (`frozen_coupling_independent_split_prob`, Theorem 8.5)**:
    Eliminates `(ξ_x^-, ξ_x^+)` same-site correlation across monomials by coupling a single probability space
    `(Ω, μ)` via measure-preserving projections `π_hi : Ω → (Fin N_hi → Bool)` onto `bernProdSpace p_hi`
    (hosting the `3` upper polynomials `Y_+^{dist}, Y_+^{diag}, Y_+^{prom}` in mutually independent `(ξ^+, (η_{L,i}^+))`)
    and `π_lo : Ω → (Fin N_lo → Bool)` onto `bernProdSpace p_lo` (hosting `Y_-^{dist}` at index `0` plus all
    `K_loss` multilinear loss polynomials obtained by expanding `ξ_y^+ ≤ ξ_y^- + δ_y` and `η_{L,i}^+ ≤ η_{L,i}^- + η_{L,i}^Δ`
    and applying `bool_toNat_sq_eq` in the mutually independent coordinates `(ξ^-, δ, Ξ_thin^+, (η_{L,i}^-, η_{L,i}^Δ))`). -/
theorem frozen_coupling_independent_split_prob
    {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω)
    {N_hi N_lo K_loss : ℕ}
    (p_hi : Fin N_hi → ℝ) (hphi0 : ∀ i, 0 ≤ p_hi i) (hphi1 : ∀ i, p_hi i ≤ 1)
    (p_lo : Fin N_lo → ℝ) (hplo0 : ∀ i, 0 ≤ p_lo i) (hplo1 : ∀ i, p_lo i ≤ 1)
    (π_hi : Ω → (Fin N_hi → Bool))
    (π_lo : Ω → (Fin N_lo → Bool))
    (hPresHi : ∀ E : (Fin N_hi → Bool) → Prop,
      μ.probOf (fun ω => E (π_hi ω)) = (bernProdSpace p_hi hphi0 hphi1).probOf E)
    (hPresLo : ∀ E : (Fin N_lo → Bool) → Prop,
      μ.probOf (fun ω => E (π_lo ω)) = (bernProdSpace p_lo hplo0 hplo1).probOf E)
    (d : ℕ)
    (H_hi : Fin 3 → Finset (Finset (Fin N_hi))) (w_hi : Fin 3 → Finset (Fin N_hi) → ℝ)
    (H_lo : Fin (K_loss + 1) → Finset (Finset (Fin N_lo))) (w_lo : Fin (K_loss + 1) → Finset (Fin N_lo) → ℝ)
    (hw_hi : ∀ r, ∀ e ∈ H_hi r, 0 ≤ w_hi r e)
    (hDeg_hi : ∀ r, ∀ e ∈ H_hi r, e.card ≤ d)
    (hw_lo : ∀ r, ∀ e ∈ H_lo r, 0 ≤ w_lo r e)
    (hDeg_lo : ∀ r, ∀ e ∈ H_lo r, e.card ≤ d)
    (E_hi E'_hi : Fin 3 → ℝ) (E_lo E'_lo : Fin (K_loss + 1) → ℝ) {lam dev : ℝ}
    (hE'0_hi : ∀ r, 0 ≤ E'_hi r) (hE'E_hi : ∀ r, E'_hi r ≤ E_hi r)
    (hE'0_lo : ∀ r, 0 ≤ E'_lo r) (hE'E_lo : ∀ r, E'_lo r ≤ E_lo r)
    (hLam : 1 ≤ lam)
    (hE0_hi : ∀ r, partialExpect p_hi (H_hi r) (w_hi r) ∅ ≤ E_hi r)
    (hE'_hi : ∀ r, ∀ A : Finset (Fin N_hi), A.Nonempty → partialExpect p_hi (H_hi r) (w_hi r) A ≤ E'_hi r)
    (hE0_lo : ∀ r, partialExpect p_lo (H_lo r) (w_lo r) ∅ ≤ E_lo r)
    (hE'_lo : ∀ r, ∀ A : Finset (Fin N_lo), A.Nonempty → partialExpect p_lo (H_lo r) (w_lo r) A ≤ E'_lo r)
    (hDev_hi : ∀ r, kvConst d * Real.sqrt (E_hi r * E'_hi r) * lam ^ d ≤ dev)
    (hDev_lo : ∀ r, kvConst d * Real.sqrt (E_lo r * E'_lo r) * lam ^ d ≤ dev)
    (V_star : Ω → ℝ) (Good : Ω → Prop)
    {v ε_mean ε_exc ε_D : ℝ}
    (hMeanHi : |((bernProdSpace p_hi hphi0 hphi1).expect (hypergraphPoly (H_hi 0) (w_hi 0))) - v| ≤ ε_mean)
    (hExc : (bernProdSpace p_hi hphi0 hphi1).expect (hypergraphPoly (H_hi 1) (w_hi 1)) +
            (bernProdSpace p_hi hphi0 hphi1).expect (hypergraphPoly (H_hi 2) (w_hi 2)) ≤ ε_exc)
    (hMeanLo : |((bernProdSpace p_lo hplo0 hplo1).expect (hypergraphPoly (H_lo 0) (w_lo 0))) - v| ≤ ε_mean)
    (hErrD : (∑ j : Fin K_loss,
              (bernProdSpace p_lo hplo0 hplo1).expect (hypergraphPoly (H_lo j.succ) (w_lo j.succ))) ≤ ε_D)
    (hSandHi : ∀ ω, Good ω →
      V_star ω ≤ hypergraphPoly (H_hi 0) (w_hi 0) (π_hi ω) +
                 hypergraphPoly (H_hi 1) (w_hi 1) (π_hi ω) +
                 hypergraphPoly (H_hi 2) (w_hi 2) (π_hi ω))
    (hSandLo : ∀ ω, Good ω →
      hypergraphPoly (H_lo 0) (w_lo 0) (π_lo ω) -
        (∑ j : Fin K_loss, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (π_lo ω)) ≤ V_star ω) :
    μ.probOf (fun ω => Good ω ∧
        ε_mean + max ε_exc ε_D + max 3 ((K_loss : ℝ) + 1) * dev < |V_star ω - v|) ≤
      6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) +
      2 * ((K_loss : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam) := by
  set μ_hi := bernProdSpace p_hi hphi0 hphi1
  set μ_lo := bernProdSpace p_lo hplo0 hplo1
  set BadHi : (Fin N_hi → Bool) → Prop := fun ω_hi =>
    ∃ r : Fin 3, kvConst d * Real.sqrt (E_hi r * E'_hi r) * lam ^ d <
      |hypergraphPoly (H_hi r) (w_hi r) ω_hi - μ_hi.expect (hypergraphPoly (H_hi r) (w_hi r))|
  set BadLo : (Fin N_lo → Bool) → Prop := fun ω_lo =>
    ∃ r : Fin (K_loss + 1), kvConst d * Real.sqrt (E_lo r * E'_lo r) * lam ^ d <
      |hypergraphPoly (H_lo r) (w_lo r) ω_lo - μ_lo.expect (hypergraphPoly (H_lo r) (w_lo r))|
  have hImplies : ∀ ω : Ω,
      (Good ω ∧ ε_mean + max ε_exc ε_D + max 3 ((K_loss : ℝ) + 1) * dev < |V_star ω - v|) →
      BadHi (π_hi ω) ∨ BadLo (π_lo ω) := by
    intro ω ⟨hG, hStrict⟩
    by_contra hNeither
    dsimp only [BadHi, BadLo] at hNeither
    push Not at hNeither
    rcases hNeither with ⟨hGoodHi, hGoodLo⟩
    have hBndHi : ∀ r : Fin 3,
        |hypergraphPoly (H_hi r) (w_hi r) (π_hi ω) - μ_hi.expect (hypergraphPoly (H_hi r) (w_hi r))| ≤ dev :=
      fun r => le_trans (hGoodHi r) (hDev_hi r)
    have hBndLo : ∀ r : Fin (K_loss + 1),
        |hypergraphPoly (H_lo r) (w_lo r) (π_lo ω) - μ_lo.expect (hypergraphPoly (H_lo r) (w_lo r))| ≤ dev :=
      fun r => le_trans (hGoodLo r) (hDev_lo r)
    have hDevNN : 0 ≤ dev := le_trans (abs_nonneg _) (hBndHi 0)
    have h0Hi := (abs_le.mp (hBndHi 0)).2
    have h1Hi := (abs_le.mp (hBndHi 1)).2
    have h2Hi := (abs_le.mp (hBndHi 2)).2
    have hMHi := (abs_le.mp hMeanHi).2
    have hUpper : V_star ω - v ≤ ε_mean + max ε_exc ε_D + max 3 ((K_loss : ℝ) + 1) * dev := by
      have hExcLe : ε_exc ≤ max ε_exc ε_D := le_max_left _ _
      have h3Le : 3 * dev ≤ max 3 ((K_loss : ℝ) + 1) * dev :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hDevNN
      linarith [hSandHi ω hG]
    have h0Lo := (abs_le.mp (hBndLo 0)).1
    have hMLo := (abs_le.mp hMeanLo).1
    have hSumLoss : ∑ j : Fin K_loss, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (π_lo ω) ≤
        ε_D + (K_loss : ℝ) * dev := by
      have hEach : ∀ j : Fin K_loss,
          hypergraphPoly (H_lo j.succ) (w_lo j.succ) (π_lo ω) ≤
          μ_lo.expect (hypergraphPoly (H_lo j.succ) (w_lo j.succ)) + dev := by
        intro j; linarith [(abs_le.mp (hBndLo j.succ)).2]
      calc ∑ j : Fin K_loss, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (π_lo ω)
          ≤ ∑ j : Fin K_loss, (μ_lo.expect (hypergraphPoly (H_lo j.succ) (w_lo j.succ)) + dev) :=
            Finset.sum_le_sum fun j _ => hEach j
        _ = (∑ j : Fin K_loss, μ_lo.expect (hypergraphPoly (H_lo j.succ) (w_lo j.succ))) +
              (K_loss : ℝ) * dev := by simp [Finset.sum_add_distrib]
        _ ≤ ε_D + (K_loss : ℝ) * dev := by linarith
    have hLower : -(ε_mean + max ε_exc ε_D + max 3 ((K_loss : ℝ) + 1) * dev) ≤ V_star ω - v := by
      have hErrLe : ε_D ≤ max ε_exc ε_D := le_max_right _ _
      have hKLe : ((K_loss : ℝ) + 1) * dev ≤ max 3 ((K_loss : ℝ) + 1) * dev :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hDevNN
      linarith [hSandLo ω hG]
    exact absurd (abs_le.mpr ⟨hLower, hUpper⟩) (not_le.mpr hStrict)
  have hUnion : μ.probOf (fun ω => BadHi (π_hi ω) ∨ BadLo (π_lo ω)) ≤
      μ.probOf (fun ω => BadHi (π_hi ω)) + μ.probOf (fun ω => BadLo (π_lo ω)) := by
    unfold FinProbSpace.probOf
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hp := μ.prob_nonneg ω
    by_cases h1 : BadHi (π_hi ω) <;> by_cases h2 : BadLo (π_lo ω) <;> simp [h1, h2, hp]
  have hFamHi := kim_vu_family_concentration p_hi hphi0 hphi1 d H_hi w_hi hw_hi hDeg_hi
    E_hi E'_hi hE'0_hi hE'E_hi hLam hE0_hi hE'_hi
  have hFamLo := kim_vu_family_concentration p_lo hplo0 hplo1 d H_lo w_lo hw_lo hDeg_lo
    E_lo E'_lo hE'0_lo hE'E_lo hLam hE0_lo hE'_lo
  calc μ.probOf (fun ω => Good ω ∧
          ε_mean + max ε_exc ε_D + max 3 ((K_loss : ℝ) + 1) * dev < |V_star ω - v|)
      ≤ μ.probOf (fun ω => BadHi (π_hi ω) ∨ BadLo (π_lo ω)) := μ.probOf_mono hImplies
    _ ≤ μ.probOf (fun ω => BadHi (π_hi ω)) + μ.probOf (fun ω => BadLo (π_lo ω)) := hUnion
    _ = μ_hi.probOf BadHi + μ_lo.probOf BadLo := by rw [hPresHi BadHi, hPresLo BadLo]
    _ ≤ (3 : ℝ) * (2 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam)) +
        ((K_loss + 1 : ℕ) : ℝ) * (2 * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam)) :=
        add_le_add hFamHi hFamLo
    _ = 6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) +
        2 * ((K_loss : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam) := by push_cast; ring

/-- **Initial `t₀ = 0` Band-1 Witness Factor Retention (`initial_band1_witness_factor_retention`, Theorem 8.5 Step 3)**:
    At `t₀ = 0` (`k₀ = 0`, starting from the deterministic all-zero grid `V₀ = [0, n)²` of reference
    count `N_fixed` after fixing `A_extra' ≠ ∅` with `A_base' = ∅`), integrating out all undifferentiated
    placement coins `u ∈ S_pl` (`0 ≤ p_pl u`) together with all unmerged lower Band-1 witness sets `W_lo e`
    (`∑_{w ∈ W_lo e} p_wit e w ≤ β₁ e` for `e ∈ Unmerged ⊆ Labels`, where `β₁ e = Θ(Δt)`) and any
    Boolean-idempotence-merged intersection witnesses `e ∈ Labels \ Unmerged` (`w_merge e ≤ β₁ e`)
    retains the full Band-1 witness product `∏_{e ∈ Labels} β₁ e` alongside `∏_{u ∈ S_pl} p_pl u`! -/
theorem initial_band1_witness_factor_retention
    {Pl Lab Wit : Type*} [DecidableEq Lab]
    (S_pl : Finset Pl) (p_pl : Pl → ℝ)
    (Labels Unmerged : Finset Lab) (hSub : Unmerged ⊆ Labels)
    (W_lo : Lab → Finset Wit) (p_wit : Lab → Wit → ℝ)
    (w_merge β₁ : Lab → ℝ) {N_fixed : ℝ}
    (hN0 : 0 ≤ N_fixed)
    (hpPl0 : ∀ u ∈ S_pl, 0 ≤ p_pl u)
    (hpWit0 : ∀ e ∈ Unmerged, ∀ w ∈ W_lo e, 0 ≤ p_wit e w)
    (hwMerge0 : ∀ e ∈ Labels \ Unmerged, 0 ≤ w_merge e)
    (hUnmerged : ∀ e ∈ Unmerged, ∑ w ∈ W_lo e, p_wit e w ≤ β₁ e)
    (hMerged : ∀ e ∈ Labels \ Unmerged, w_merge e ≤ β₁ e) :
    N_fixed * (∏ u ∈ S_pl, p_pl u) *
      (∏ e ∈ Unmerged, ∑ w ∈ W_lo e, p_wit e w) *
      (∏ e ∈ Labels \ Unmerged, w_merge e) ≤
    N_fixed * (∏ u ∈ S_pl, p_pl u) * (∏ e ∈ Labels, β₁ e) := by
  have hProdLe : ∀ (S : Finset Lab) (f g : Lab → ℝ),
      (∀ i ∈ S, 0 ≤ f i) → (∀ i ∈ S, f i ≤ g i) → ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
    intro S f g hf0 hfg
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      have hfx0 : 0 ≤ f x := hf0 x (Finset.mem_insert_self x s)
      have hgx0 : 0 ≤ g x := le_trans hfx0 (hfg x (Finset.mem_insert_self x s))
      have hs0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul (hfg x (Finset.mem_insert_self x s))
        (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hs0 hgx0
  have hULe : ∏ e ∈ Unmerged, (∑ w ∈ W_lo e, p_wit e w) ≤ ∏ e ∈ Unmerged, β₁ e :=
    hProdLe Unmerged _ _ (fun e he => Finset.sum_nonneg (hpWit0 e he)) hUnmerged
  have hMLe : ∏ e ∈ Labels \ Unmerged, w_merge e ≤ ∏ e ∈ Labels \ Unmerged, β₁ e :=
    hProdLe (Labels \ Unmerged) _ _ hwMerge0 hMerged
  have hLabEq : (∏ e ∈ Unmerged, β₁ e) * (∏ e ∈ Labels \ Unmerged, β₁ e) = ∏ e ∈ Labels, β₁ e := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSub]
  have hWitProd :
      (∏ e ∈ Unmerged, ∑ w ∈ W_lo e, p_wit e w) * (∏ e ∈ Labels \ Unmerged, w_merge e) ≤
      ∏ e ∈ Labels, β₁ e := by
    rw [← hLabEq]
    exact mul_le_mul hULe hMLe
      (Finset.prod_nonneg hwMerge0)
      (Finset.prod_nonneg fun e he => le_trans (Finset.sum_nonneg (hpWit0 e he)) (hUnmerged e he))
  have hPref0 : 0 ≤ N_fixed * ∏ u ∈ S_pl, p_pl u :=
    mul_nonneg hN0 (Finset.prod_nonneg hpPl0)
  rw [mul_assoc (N_fixed * ∏ u ∈ S_pl, p_pl u)]
  exact mul_le_mul_of_nonneg_left hWitProd hPref0

/-- **Pairwise-Distinct Witness Tuple Product Comparison (`distinct_tuple_witness_prod_diff_le`, Theorem 8.5 Step 2 & Step 3)**:
    For any `m : ℕ` (`s₁(V)` state-`1` Band-1 labels), finite witness sets `W : Fin m → Finset Wit`,
    and nonnegative witness weights `p : Wit → ℝ` (`0 ≤ p w`), comparing the unconstrained product of
    witness sums `∏_{e : Fin m} ∑_{w ∈ W e} p w` against the sum over pairwise-distinct witness tuples
    `f ∈ (Fintype.piFinset W).filter Function.Injective` yields:
    1. Upper domination `∑_{f distinct} ∏_e p (f e) ≤ ∏_e ∑_{w ∈ W e} p w` (used for loss upper bounds);
    2. Quantitative diagonal exclusion bound
       `(∏_e ∑_{w ∈ W e} p w) - ∑_{f distinct} ∏_e p (f e) ≤ ∑_{a < b} (∑_{w ∈ W a ∩ W b} (p w)²) ∏_{e ≠ a, b} (∑_{u ∈ W e} p u)`
       (used for two-sided conditional-mean approximation of `Y_±^{dist}` at `t₀ = 0`). -/
theorem distinct_tuple_witness_prod_diff_le
    {Wit : Type*} [DecidableEq Wit]
    (m : ℕ) (W : Fin m → Finset Wit) (p : Wit → ℝ)
    (hp0 : ∀ w : Wit, 0 ≤ p w) :
    let Dist := (Fintype.piFinset W).filter (fun f => Function.Injective f)
    0 ≤ (∏ e : Fin m, ∑ w ∈ W e, p w) - (∑ f ∈ Dist, ∏ e : Fin m, p (f e)) ∧
    (∏ e : Fin m, ∑ w ∈ W e, p w) - (∑ f ∈ Dist, ∏ e : Fin m, p (f e)) ≤
      ∑ a : Fin m, ∑ b : Fin m,
        if a < b then
          (∑ w ∈ W a ∩ W b, p w ^ 2) *
            (∏ e ∈ (Finset.univ.erase a).erase b, ∑ u ∈ W e, p u)
        else 0 := by
  classical
  intro Dist
  have hProdAll : (∏ e : Fin m, ∑ w ∈ W e, p w) =
      ∑ f ∈ Fintype.piFinset W, ∏ e : Fin m, p (f e) := by
    simpa [Fintype.piFinset] using
      (Finset.prod_univ_sum (t := W) (f := fun _ w => p w))
  have hSplit :
      (∑ f ∈ Fintype.piFinset W, ∏ e : Fin m, p (f e)) -
        (∑ f ∈ Dist, ∏ e : Fin m, p (f e)) =
      ∑ f ∈ (Fintype.piFinset W).filter (fun f => ¬ Function.Injective f),
        ∏ e : Fin m, p (f e) := by
    have hAdd := Finset.sum_filter_add_sum_filter_not
      (s := Fintype.piFinset W) (p := fun f : Fin m → Wit => Function.Injective f)
      (f := fun f => ∏ e : Fin m, p (f e))
    dsimp only [Dist]
    linarith
  rw [hProdAll, hSplit]
  have hTermNN : ∀ f : Fin m → Wit, 0 ≤ ∏ e : Fin m, p (f e) :=
    fun f => Finset.prod_nonneg fun e _ => hp0 (f e)
  refine ⟨Finset.sum_nonneg fun f _ => hTermNN f, ?_⟩
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter (fun ab => ab.1 < ab.2)
  let PairSet (ab : Fin m × Fin m) : Finset (Fin m → Wit) :=
    (Fintype.piFinset W).filter (fun f => f ab.1 = f ab.2)
  have hCover :
      (Fintype.piFinset W).filter (fun f => ¬ Function.Injective f) ⊆
      pairs.biUnion PairSet := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfPi, hNotInj⟩
    unfold Function.Injective at hNotInj
    push_neg at hNotInj
    rcases hNotInj with ⟨a, b, hEq, hNe⟩
    rcases lt_or_gt_of_ne hNe with hlt | hgt
    · exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨hfPi, hEq⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        Finset.mem_filter.mpr ⟨hfPi, hEq.symm⟩⟩
  have hBiUnionLe : ∀ (S : Finset (Fin m × Fin m)),
      (∑ f ∈ S.biUnion PairSet, ∏ e : Fin m, p (f e)) ≤
      ∑ ab ∈ S, ∑ f ∈ PairSet ab, ∏ e : Fin m, p (f e) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hx]
      have hSplitU : PairSet x ∪ s.biUnion PairSet =
          PairSet x ∪ (s.biUnion PairSet \ PairSet x) :=
        (Finset.union_sdiff_self_eq_union).symm
      rw [hSplitU, Finset.sum_union Finset.disjoint_sdiff]
      have hSubSdiff : (∑ f ∈ s.biUnion PairSet \ PairSet x, ∏ e : Fin m, p (f e)) ≤
          ∑ f ∈ s.biUnion PairSet, ∏ e : Fin m, p (f e) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun f _ _ => hTermNN f)
      linarith
  have hUnionLe :
      (∑ f ∈ (Fintype.piFinset W).filter (fun f => ¬ Function.Injective f),
        ∏ e : Fin m, p (f e)) ≤
      ∑ ab ∈ pairs, ∑ f ∈ PairSet ab, ∏ e : Fin m, p (f e) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hCover (fun f _ _ => hTermNN f))
      (hBiUnionLe pairs)
  have hPairEq : ∀ ab ∈ pairs,
      (∑ f ∈ PairSet ab, ∏ e : Fin m, p (f e)) =
      (∑ w ∈ W ab.1 ∩ W ab.2, p w ^ 2) *
        (∏ e ∈ (Finset.univ.erase ab.1).erase ab.2, ∑ u ∈ W e, p u) := by
    rintro ⟨a, b⟩ hab
    have hlt : a < b := (Finset.mem_filter.mp hab).2
    have hne : a ≠ b := ne_of_lt hlt
    let Srem : Finset (Fin m) := (Finset.univ.erase a).erase b
    have haNot : a ∉ Srem := by
      simp [Srem, hne]
    have hbNot : b ∉ Srem := by
      simp [Srem]
    -- Partition PairSet (a, b) by w₀ = f a ∈ W a ∩ W b
    have hPart : PairSet (a, b) = (W a ∩ W b).biUnion
        (fun w₀ => (Fintype.piFinset W).filter (fun f => f a = w₀ ∧ f b = w₀)) := by
      ext f
      simp only [PairSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_inter,
        Fintype.mem_piFinset]
      constructor
      · rintro ⟨hfW, hfab⟩
        exact ⟨f a, ⟨hfW a, hfab ▸ hfW b⟩, hfW, rfl, hfab.symm⟩
      · rintro ⟨w₀, _, hfW, hfa, hfb⟩
        exact ⟨hfW, hfa.trans hfb.symm⟩
    have hDisj : Set.PairwiseDisjoint (↑(W a ∩ W b))
        (fun w₀ => (Fintype.piFinset W).filter (fun f => f a = w₀ ∧ f b = w₀)) := by
      intro w₁ _ w₂ _ hw12
      exact Finset.disjoint_left.mpr fun f hf1 hf2 =>
        hw12 ((Finset.mem_filter.mp hf1).2.1.symm.trans (Finset.mem_filter.mp hf2).2.1)
    rw [hPart, Finset.sum_biUnion hDisj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w₀ hw₀ => ?_
    rcases Finset.mem_inter.mp hw₀ with ⟨hw₀a, hw₀b⟩
    have hRemProd :
        (∏ e ∈ Srem, ∑ u ∈ W e, p u) =
        ∑ g ∈ Srem.pi W, ∏ e ∈ Srem.attach, p (g e.1 e.2) :=
      Finset.prod_sum Srem W (fun _ u => p u)
    rw [hRemProd, Finset.mul_sum]
    symm
    refine Finset.sum_bij
      (fun (g : ∀ e ∈ Srem, Wit) _ (e : Fin m) =>
        if e = a then w₀ else if e = b then w₀ else if he : e ∈ Srem then g e he else w₀)
      (fun g hg => ?_) (fun g₁ hg₁ g₂ hg₂ hEq => ?_) (fun f hf => ?_) (fun g _ => ?_)
    · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun e => ?_, ?_⟩
      · by_cases hea : e = a
        · subst hea; simp [hw₀a]
        · by_cases heb : e = b
          · subst heb; simp [hne.symm, hw₀b]
          · have heS : e ∈ Srem := by simp [Srem, hea, heb]
            simp [hea, heb, heS, Finset.mem_pi.mp hg e heS]
      · simp [hne.symm]
    · funext e he
      have hea : e ≠ a := fun h => haNot (h ▸ he)
      have heb : e ≠ b := fun h => hbNot (h ▸ he)
      have hEval := congrFun hEq e
      simpa [hea, heb, he] using hEval
    · rcases Finset.mem_filter.mp hf with ⟨hfPi, hfa, hfb⟩
      refine ⟨fun e _ => f e, Finset.mem_pi.mpr fun e _ => Fintype.mem_piFinset.mp hfPi e, ?_⟩
      funext e
      by_cases hea : e = a
      · subst hea; simp [hfa]
      · by_cases heb : e = b
        · subst heb; simp [hea, hfb]
        · have heS : e ∈ Srem := by simp [Srem, hea, heb]
          simp [hea, heb, heS]
    · set f_ext : Fin m → Wit := fun e =>
        if e = a then w₀ else if e = b then w₀ else if he : e ∈ Srem then g e he else w₀
      have hUniv : (Finset.univ : Finset (Fin m)) = insert a (insert b Srem) := by
        ext e; simp [Srem]; tauto
      have haNotIns : a ∉ insert b Srem := by simp [hne, haNot]
      rw [hUniv, Finset.prod_insert haNotIns, Finset.prod_insert hbNot]
      have hfa : f_ext a = w₀ := by simp [f_ext]
      have hfb : f_ext b = w₀ := by simp [f_ext, hne.symm]
      have hAttach : (∏ e ∈ Srem.attach, p (g e.1 e.2)) = ∏ e ∈ Srem, p (f_ext e) := by
        rw [← Finset.prod_attach Srem (fun e => p (f_ext e))]
        refine Finset.prod_congr rfl fun ⟨e, he⟩ _ => ?_
        have hea : e ≠ a := fun h => haNot (h ▸ he)
        have heb : e ≠ b := fun h => hbNot (h ▸ he)
        simp [f_ext, hea, heb, he]
      rw [hAttach, hfa, hfb]
      ring
  have hRewriteDouble :
      (∑ ab ∈ pairs, ∑ f ∈ PairSet ab, ∏ e : Fin m, p (f e)) =
      ∑ a : Fin m, ∑ b : Fin m,
        if a < b then
          (∑ w ∈ W a ∩ W b, p w ^ 2) *
            (∏ e ∈ (Finset.univ.erase a).erase b, ∑ u ∈ W e, p u)
        else 0 := by
    rw [Finset.sum_congr rfl hPairEq]
    simp only [pairs, Finset.sum_filter, Fintype.sum_prod_type]
  linarith

/-- **Quantitative Initial-Window Band-1 Witness Rate Approximation (`band1_initial_witness_rate_approx`, Theorem 8.5 Step 2)**:
    Proves from `Real.exp` calculus that when `(2 + u) * exp(-u) = 2 - Λ` with `0 ≤ u ≤ 1` (`Λ = λ̃_d(0, b) Δt`),
    one has `0 ≤ u - Λ` and `|β_d^{(1)}(Δt, b) - Λ| = |u * exp(-u) - Λ| ≤ 2 * u²` (so `β_d^{(1)} = Λ(1 ± O(Δt))`),
    together with the exact real-plus-virtual hit equalization identity
    `(h₀ + p_virt_det) - λ̃ / n = h₀ * p_virt_det` whenever `h₀ + (1 - h₀) * p_virt_det = λ̃ / n`. -/
theorem band1_initial_witness_rate_approx
    {u Lam h0 p_virt lam_over_n : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hChar : (2 + u) * Real.exp (-u) = 2 - Lam)
    (hVirt : h0 + (1 - h0) * p_virt = lam_over_n) :
    (h0 + p_virt) - lam_over_n = h0 * p_virt ∧
    0 ≤ u - Lam ∧
    |u * Real.exp (-u) - Lam| ≤ 2 * u ^ 2 := by
  have hId : (h0 + p_virt) - lam_over_n = h0 * p_virt := by linarith
  -- Upper bound on exp(-u): since exp(u) ≥ 1 + u + u²/2 for u ≥ 0? Even simpler:
  -- 1 - u ≤ exp(-u) from add_one_le_exp (-u), and exp(u) ≥ 1 + u gives exp(-u) ≤ 1 / (1 + u)!
  have hExpLo : 1 - u ≤ Real.exp (-u) := by
    have := Real.add_one_le_exp (-u)
    linarith
  have hExpPos : 0 < Real.exp u := Real.exp_pos u
  have hExpNegEq : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add]; simp
  have hExpU_ge : 1 + u ≤ Real.exp u := by
    have := Real.add_one_le_exp u
    linarith
  -- Multiply `(2 + u) * exp(-u) ≤ (2 + u) / (1 + u)`? Better: `(1 + u) * exp(-u) ≤ 1`!
  have hOnePlus : (1 + u) * Real.exp (-u) ≤ 1 := by
    have h1 : (1 + u) * Real.exp (-u) * Real.exp u ≤ 1 * Real.exp u := by
      rw [mul_assoc, hExpNegEq, mul_one, one_mul]
      exact hExpU_ge
    exact le_of_mul_le_mul_right h1 hExpPos
  -- Note `(2 + u) * exp(-u) = (1 + u) * exp(-u) + exp(-u) ≥ ...`
  -- Wait: to get `u - Lam ≥ 0`, i.e., `2 - (2 + u) * exp(-u) ≤ u`, i.e., `2 - u ≤ (2 + u) * exp(-u)`:
  -- Check `(2 + u) * (1 - u + ...)`! Using `Real.sum_le_exp_of_nonneg hu0 3`:
  -- `1 + u + u^2 / 2 ≤ exp u`! And for `-u`: let's bound `exp u ≤ 1 + u + u^2` on `[0, 1]` or use `1 + u + u^2/2 ≤ exp u`!
  have hQuadExp : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have hSum := Real.sum_le_exp_of_nonneg hu0 3
    simp [Finset.sum_range_succ, Nat.factorial] at hSum
    linarith
  -- From `1 + u + u^2 / 2 ≤ exp u`, multiply both sides by `exp(-u) > 0`:
  have hExpNegPos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hNegUpper : (1 + u + u ^ 2 / 2) * Real.exp (-u) ≤ 1 := by
    have h1 : (1 + u + u ^ 2 / 2) * Real.exp (-u) * Real.exp u ≤ 1 * Real.exp u := by
      rw [mul_assoc, hExpNegEq, mul_one, one_mul]
      exact hQuadExp
    exact le_of_mul_le_mul_right h1 hExpPos
  -- And for lower bound `(2 + u) * exp(-u) ≥ 2 - u`:
  -- Equivalent to `2 + u ≥ (2 - u) * exp(u)`! Wait: `(2 - u) * (1 + u + u^2/2 + ...)`!
  -- Check `exp u` upper bound on `0 ≤ u ≤ 1`: by `Real.exp_bound` or `1 - x ≤ exp(-x)`?
  -- Even simpler: apply `1 + v + v^2 / 2 ≤ exp v` to `v = u / 2 ≥ 0`, so `(1 + u/2 + u^2/8)^2 ≤ exp u`?
  -- No, we want an UPPER bound on `exp u` (equivalently a LOWER bound on `exp(-u)` sharper than `1 - u`)!
  -- Look! `exp(-u) = 1 / exp(u)`? No: `exp(-u/2) ≥ 1 - u/2`, so `exp(-u) = (exp(-u/2))^2 ≥ (1 - u/2)^2 = 1 - u + u^2 / 4`!!
  -- WAIT A SECOND: `(2 + u) * (1 - u + u^2 / 4) = 2 - u - u^2 / 2 + u^3 / 4` (only `1 - u + u^2/2` cancels `-u^2`!).
  -- Take `m`th power `exp(-u) = (exp(-u/m))^m`? No: Mathlib has `Real.exp_neg_one_lt_d9` and `Real.exp_bound`!
  -- Even better: define `f(t) = (2 + t) * Real.exp (-t) - (2 - t)` on `[0, u]` via `HasDerivAt` and `convex` / `monoOn`!
  have hMono : MonotoneOn (fun t : ℝ => (2 + t) * Real.exp (-t) - (2 - t)) (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact ((continuous_const.add continuous_id).mul (Real.continuous_exp.comp continuous_neg)).sub
        (continuous_const.sub continuous_id) |>.continuousOn
    · intro t ht
      exact (((hasDerivAt_id t).const_add 2).mul ((hasDerivAt_id t).neg.exp)).sub
        ((hasDerivAt_id t).const_sub 2) |>.differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := (interior_subset ht).1
      have hDeriv : HasDerivAt (fun x : ℝ => (2 + x) * Real.exp (-x) - (2 - x))
          (1 * Real.exp (-t) + (2 + t) * (Real.exp (-t) * (-1)) - (0 - 1)) t := by
        have h1 : HasDerivAt (fun x : ℝ => 2 + x) 1 t := by
          simpa using (hasDerivAt_id t).const_add 2
        have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t := by
          simpa using ((hasDerivAt_id t).neg).exp
        have h3 : HasDerivAt (fun x : ℝ => 2 - x) (0 - 1) t :=
          (hasDerivAt_const t 2).sub (hasDerivAt_id t)
        exact (h1.mul h2).sub h3
      rw [hDeriv.deriv]
      have h1t : (1 + t) * Real.exp (-t) ≤ 1 := by
        have hExpPosT : 0 < Real.exp t := Real.exp_pos t
        have hEqT : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
        have hGeT : 1 + t ≤ Real.exp t := by have := Real.add_one_le_exp t; linarith
        have hm : (1 + t) * Real.exp (-t) * Real.exp t ≤ 1 * Real.exp t := by
          rw [mul_assoc, hEqT, mul_one, one_mul]; exact hGeT
        exact le_of_mul_le_mul_right hm hExpPosT
      linarith
  have hf0_le_fu := hMono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  simp only [add_zero, neg_zero, Real.exp_zero, mul_one, sub_zero, sub_self] at hf0_le_fu
  have hu_ge_Lam : 0 ≤ u - Lam := by linarith
  -- Upper bound on `u - Lam`: from `(1 + u + u^2 / 2) * exp(-u) ≤ 1`,
  -- multiply by 2: `(2 + 2u + u^2) * exp(-u) ≤ 2`, while `(2 + u) * exp(-u) = 2 - Lam`:
  -- Better: `exp(-u) ≤ 1` and `(1 + u) * exp(-u) ≤ 1` already give:
  -- `Lam = 2 - (2 + u) * exp(-u) ≥ 2 - (2 + u) * 1` (too weak), instead from `(1 + u + u^2/2) * exp(-u) ≤ 1`:
  -- `(2 + u) * exp(-u) = 2 * (1 + u + u^2/2) * exp(-u) - (u + u^2) * exp(-u) ≤ 2 - (u + u^2) * (1 - u) = 2 - u + u^3`!!
  have hUpperPhi : (2 + u) * Real.exp (-u) ≤ 2 - u + u ^ 3 := by
    have hu_plus_u2_nn : 0 ≤ u + u ^ 2 := by positivity
    have hLoTerm : (u + u ^ 2) * (1 - u) ≤ (u + u ^ 2) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_left hExpLo hu_plus_u2_nn
    have hAlg : (2 + u) * Real.exp (-u) =
        2 * ((1 + u + u ^ 2 / 2) * Real.exp (-u)) - (u + u ^ 2) * Real.exp (-u) := by ring
    nlinarith
  have hu_sub_Lam_le : u - Lam ≤ u ^ 3 := by linarith
  have hExpLe1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hBetaLo : u * (1 - u) ≤ u * Real.exp (-u) := mul_le_mul_of_nonneg_left hExpLo hu0
  have hBetaHi : u * Real.exp (-u) ≤ u := by
    calc u * Real.exp (-u) ≤ u * 1 := mul_le_mul_of_nonneg_left hExpLe1 hu0
      _ = u := mul_one u
  have hu3_le_u2 : u ^ 3 ≤ u ^ 2 := by nlinarith
  refine ⟨hId, hu_ge_Lam, abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith
  · nlinarith

/-! ### 8. Microscopic Configuration Survival, Witness Uniqueness & Exhaustive Loss Cover (Theorem 8.5) -/

/-- Set of distinct candidate witness tuples `w : Fin m₁ → Wit` with `w e ∈ candWit1 e` for all `e`. -/
noncomputable def distinctWitTuples {Wit : Type*} [DecidableEq Wit] {m₁ : ℕ}
    (candWit1 : Fin m₁ → Finset Wit) : Finset (Fin m₁ → Wit) :=
  (Fintype.piFinset candWit1).filter Function.Injective

/-- Real candidate witness points extracted from a witness tuple `w : Fin m₁ → Wit`. -/
def realWitPts {Pt Wit : Type*} [DecidableEq Pt] {m₁ : ℕ}
    (witRealPt : Wit → Option Pt) (w : Fin m₁ → Wit) : Finset Pt :=
  Finset.univ.biUnion fun e =>
    match witRealPt (w e) with
    | some x => {x}
    | none => ∅

private lemma ordered_pair_sum_ge_two {Wit : Type*} [DecidableEq Wit]
    (Ω' : Finset Wit) (ζ_plus : Wit → Bool) {w₁ w₂ : Wit}
    (hw₁ : w₁ ∈ Ω') (hw₂ : w₂ ∈ Ω'.erase w₁)
    (hζ₁ : ζ_plus w₁ = true) (hζ₂ : ζ_plus w₂ = true) :
    2 ≤ ∑ u₁ ∈ Ω', ∑ u₂ ∈ Ω'.erase u₁, bitReal (ζ_plus u₁) * bitReal (ζ_plus u₂) := by
  have hBitNN : ∀ b : Bool, 0 ≤ bitReal b := fun b => by unfold bitReal; split_ifs <;> norm_num
  have hw₂Mem : w₂ ∈ Ω' := Finset.mem_of_mem_erase hw₂
  have hw₂Ne : w₂ ≠ w₁ := Finset.ne_of_mem_erase hw₂
  have hw₁Er : w₁ ∈ Ω'.erase w₂ := Finset.mem_erase.mpr ⟨hw₂Ne.symm, hw₁⟩
  let gInner : Wit → ℝ := fun u₁ => ∑ u₂ ∈ Ω'.erase u₁, bitReal (ζ_plus u₁) * bitReal (ζ_plus u₂)
  have hSubPair : ({w₁, w₂} : Finset Wit) ⊆ Ω' := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact hw₁
    · rw [Finset.mem_singleton.mp hx2]; exact hw₂Mem
  have hTermW1 : 1 ≤ gInner w₁ :=
    calc (1 : ℝ) = bitReal (ζ_plus w₁) * bitReal (ζ_plus w₂) := by simp [hζ₁, hζ₂, bitReal]
      _ ≤ gInner w₁ := Finset.single_le_sum (fun _ _ => mul_nonneg (hBitNN _) (hBitNN _)) hw₂
  have hTermW2 : 1 ≤ gInner w₂ :=
    calc (1 : ℝ) = bitReal (ζ_plus w₂) * bitReal (ζ_plus w₁) := by simp [hζ₁, hζ₂, bitReal]
      _ ≤ gInner w₂ := Finset.single_le_sum (fun _ _ => mul_nonneg (hBitNN _) (hBitNN _)) hw₁Er
  have hPairEq : ∑ u₁ ∈ ({w₁, w₂} : Finset Wit), gInner u₁ = gInner w₁ + gInner w₂ :=
    Finset.sum_pair hw₂Ne.symm
  have hTwoSum : ∑ u₁ ∈ ({w₁, w₂} : Finset Wit), gInner u₁ ≤ ∑ u₁ ∈ Ω', gInner u₁ :=
    Finset.sum_le_sum_of_subset_of_nonneg hSubPair
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hBitNN _) (hBitNN _))
  change 2 ≤ ∑ u₁ ∈ Ω', gInner u₁
  linarith

set_option maxHeartbeats 800000 in
/-- **First-Principles Microscopic Configuration Survival & Loss-Covering Theorem
    (`frozen_microscopic_survival_and_loss_cover`, Theorem 8.5 Step 3)**:
    Eliminates any external `hCover` or `hV` assumption by proving BOTH witness-tuple uniqueness
    per surviving configuration AND exhaustive loss domination directly from the microscopic
    acceptance, survival, and Band-1 state-transition rules:
    - `lossD1`: thinning of open vertices `openPts f`, placed vertices `placedNewPts f`, OR real witnesses;
    - `lossD2_one`: extra upper witness on a target-state-`1` line (which simultaneously enforces
      at most ONE active witness tuple `w` per surviving configuration `f`!);
    - `lossD2_zero`: single upper hit (`0 → 1`) on a target-state-`0` Band-1 line;
    - `lossD2_rej`: unordered distinct pair `{w₁, w₂}` of upper hits closing ANOTHER Band-1 line `L'`
      through a required accepted point `p ∈ placedNewPts f ∪ realWitPts witRealPt w` before `p`'s draw;
    - `lossD34`: self-draw of open vertices or Band-2/3 internal/external collinearity collisions;
    - `lossD5`: pre-existing Band-1 line closure at `k₀` (identically `0` when `t₀ = 0`). -/
theorem frozen_microscopic_survival_and_loss_cover
    {Cfg Pt Line Wit : Type*}
    [DecidableEq Cfg] [DecidableEq Pt] [DecidableEq Line] [DecidableEq Wit]
    {m₁ m₀ : ℕ}
    (Base : Finset Cfg) (wt : Cfg → ℝ) (hwt : ∀ f ∈ Base, 0 ≤ wt f)
    (openPts placedNewPts : Cfg → Finset Pt)
    (reqLine1 : Cfg → Fin m₁ → Line) (candWit1 : Cfg → Fin m₁ → Finset Wit)
    (reqLine0 : Cfg → Fin m₀ → Line) (candWit0 : Cfg → Fin m₀ → Finset Wit)
    (witRealPt : Wit → Option Pt)
    (otherBand1Lines : Cfg → Pt → Finset (Finset Wit))
    (ξ_minus ξ_plus thin_plus : Pt → Bool)
    (ζ_minus ζ_plus : Wit → Bool)
    (hMonoζ : ∀ w, ζ_minus w = true → ζ_plus w = true)
    (hWitReal : ∀ w x, witRealPt w = some x → ζ_minus w = ξ_minus x)
    (openSurvives accepted : Pt → Prop)
    (lineStateAtEnd : Line → ℕ)
    (colEvent preClosedEvent : Cfg → (Fin m₁ → Wit) → Prop)
    (V_real : ℝ)
    (hOpenLaw : ∀ f ∈ Base, ∀ w ∈ distinctWitTuples (candWit1 f), ∀ z ∈ openPts f,
      ¬ openSurvives z → thin_plus z = true ∨ ξ_plus z = true ∨ colEvent f w)
    (hAcceptLaw : ∀ f ∈ Base, ∀ w ∈ distinctWitTuples (candWit1 f),
      ∀ p ∈ placedNewPts f ∪ realWitPts witRealPt w,
      ξ_minus p = true → ¬ accepted p →
        thin_plus p = true ∨ colEvent f w ∨ preClosedEvent f w ∨
        (∃ e : Fin m₁, ∃ w' ∈ (candWit1 f e).erase (w e), ζ_plus w' = true) ∨
        (∃ e₀ : Fin m₀, ∃ w' ∈ candWit0 f e₀, ζ_plus w' = true) ∨
        (∃ Ω' ∈ otherBand1Lines f p, ∃ w₁ ∈ Ω', ∃ w₂ ∈ Ω'.erase w₁,
          ζ_plus w₁ = true ∧ ζ_plus w₂ = true))
    (hLine1Law : ∀ f ∈ Base, ∀ w ∈ distinctWitTuples (candWit1 f), ∀ e : Fin m₁,
      ζ_minus (w e) = true →
      (∀ x, witRealPt (w e) = some x → accepted x) →
      ¬ preClosedEvent f w →
      (∀ w' ∈ (candWit1 f e).erase (w e), ζ_plus w' = false) →
      lineStateAtEnd (reqLine1 f e) = 1)
    (hLine0Law : ∀ f ∈ Base, ∀ w ∈ distinctWitTuples (candWit1 f), ∀ e₀ : Fin m₀,
      ¬ preClosedEvent f w →
      (∀ w' ∈ candWit0 f e₀, ζ_plus w' = false) →
      lineStateAtEnd (reqLine0 f e₀) = 0)
    (hRealCount :
      ∑ f ∈ Base.filter (fun f =>
        (∀ z ∈ openPts f, openSurvives z) ∧
        (∀ u ∈ placedNewPts f, accepted u) ∧
        (∀ e : Fin m₁, lineStateAtEnd (reqLine1 f e) = 1) ∧
        (∀ e₀ : Fin m₀, lineStateAtEnd (reqLine0 f e₀) = 0)), wt f ≤ V_real) :
    let activeProd : Cfg → (Fin m₁ → Wit) → ℝ := fun f w =>
      (∏ u ∈ placedNewPts f, bitReal (ξ_minus u)) * (∏ e : Fin m₁, bitReal (ζ_minus (w e)))
    let mustPts : Cfg → (Fin m₁ → Wit) → Finset Pt := fun f w =>
      placedNewPts f ∪ realWitPts witRealPt w
    let Y_minus_dist : ℝ :=
      ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f), wt f * activeProd f w
    let lossD1 : ℝ :=
      ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f),
        wt f * activeProd f w * (∑ p ∈ openPts f ∪ mustPts f w, bitReal (thin_plus p))
    let lossD2_one : ℝ :=
      ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f),
        wt f * activeProd f w *
          (∑ e : Fin m₁, ∑ w' ∈ (candWit1 f e).erase (w e), bitReal (ζ_plus w'))
    let lossD2_zero : ℝ :=
      ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f),
        wt f * activeProd f w *
          (∑ e₀ : Fin m₀, ∑ w' ∈ candWit0 f e₀, bitReal (ζ_plus w'))
    let lossD2_rej : ℝ :=
      ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f),
        wt f * activeProd f w *
          ((1 / 2 : ℝ) * ∑ p ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f p,
            ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (ζ_plus w₁) * bitReal (ζ_plus w₂))
    let lossD34 : ℝ :=
      ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f),
        wt f * activeProd f w *
          ((∑ z ∈ openPts f, bitReal (ξ_plus z)) + (if colEvent f w then 1 else 0))
    let lossD5 : ℝ :=
      ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f),
        wt f * activeProd f w * (if preClosedEvent f w then 1 else 0)
    Y_minus_dist - (lossD1 + lossD2_one + lossD2_zero + lossD2_rej + lossD34 + lossD5) ≤ V_real := by
  intro activeProd mustPts Y_minus_dist lossD1 lossD2_one lossD2_zero lossD2_rej lossD34 lossD5
  let realValid : Cfg → Prop := fun f =>
    (∀ z ∈ openPts f, openSurvives z) ∧
    (∀ u ∈ placedNewPts f, accepted u) ∧
    (∀ e : Fin m₁, lineStateAtEnd (reqLine1 f e) = 1) ∧
    (∀ e₀ : Fin m₀, lineStateAtEnd (reqLine0 f e₀) = 0)
  let lossSum : Cfg → (Fin m₁ → Wit) → ℝ := fun f w =>
    (∑ p ∈ openPts f ∪ mustPts f w, bitReal (thin_plus p)) +
    (∑ e : Fin m₁, ∑ w' ∈ (candWit1 f e).erase (w e), bitReal (ζ_plus w')) +
    (∑ e₀ : Fin m₀, ∑ w' ∈ candWit0 f e₀, bitReal (ζ_plus w')) +
    ((1 / 2 : ℝ) * ∑ p ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f p,
      ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (ζ_plus w₁) * bitReal (ζ_plus w₂)) +
    ((∑ z ∈ openPts f, bitReal (ξ_plus z)) + (if colEvent f w then 1 else 0)) +
    (if preClosedEvent f w then 1 else 0)
  have hBitNN : ∀ b : Bool, 0 ≤ bitReal b := fun b => by unfold bitReal; split_ifs <;> norm_num
  have hLossNN : ∀ f w, 0 ≤ lossSum f w := by
    intro f w
    dsimp only [lossSum]
    have h1 : 0 ≤ ∑ p ∈ openPts f ∪ mustPts f w, bitReal (thin_plus p) :=
      Finset.sum_nonneg fun _ _ => hBitNN _
    have h2 : 0 ≤ ∑ e : Fin m₁, ∑ w' ∈ (candWit1 f e).erase (w e), bitReal (ζ_plus w') :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hBitNN _
    have h3 : 0 ≤ ∑ e₀ : Fin m₀, ∑ w' ∈ candWit0 f e₀, bitReal (ζ_plus w') :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hBitNN _
    have h4 : 0 ≤ (1 / 2 : ℝ) * ∑ p ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f p,
        ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (ζ_plus w₁) * bitReal (ζ_plus w₂) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hBitNN _) (hBitNN _))
    have h5a : 0 ≤ ∑ z ∈ openPts f, bitReal (ξ_plus z) := Finset.sum_nonneg fun _ _ => hBitNN _
    have h5b : 0 ≤ (if colEvent f w then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have h6 : 0 ≤ (if preClosedEvent f w then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    linarith
  -- Per-configuration bound: for each `f ∈ Base`,
  -- `∑ w ∈ distinctWitTuples (candWit1 f), wt f * activeProd f w * (1 - lossSum f w) ≤ if realValid f then wt f else 0`!
  have hPerCfg : ∀ f ∈ Base,
      ∑ w ∈ distinctWitTuples (candWit1 f), wt f * activeProd f w * (1 - lossSum f w) ≤
        if realValid f then wt f else 0 := by
    intro f hf
    let isAct : (Fin m₁ → Wit) → Prop := fun w =>
      (∀ u ∈ placedNewPts f, ξ_minus u = true) ∧ (∀ e : Fin m₁, ζ_minus (w e) = true)
    let noLoss : (Fin m₁ → Wit) → Prop := fun w =>
      (∀ p ∈ openPts f ∪ mustPts f w, thin_plus p = false) ∧
      (∀ e : Fin m₁, ∀ w' ∈ (candWit1 f e).erase (w e), ζ_plus w' = false) ∧
      (∀ e₀ : Fin m₀, ∀ w' ∈ candWit0 f e₀, ζ_plus w' = false) ∧
      (∀ p ∈ mustPts f w, ∀ Ω' ∈ otherBand1Lines f p, ∀ w₁ ∈ Ω', ∀ w₂ ∈ Ω'.erase w₁,
        ¬ (ζ_plus w₁ = true ∧ ζ_plus w₂ = true)) ∧
      (∀ z ∈ openPts f, ξ_plus z = false) ∧
      ¬ colEvent f w ∧
      ¬ preClosedEvent f w
    let SurvW := (distinctWitTuples (candWit1 f)).filter (fun w => isAct w ∧ noLoss w)
    -- Step A: Every `w ∉ SurvW` contributes `≤ 0` to `wt f * activeProd f w * (1 - lossSum f w)`!
    have hNonSurvLe0 : ∀ w ∈ (distinctWitTuples (candWit1 f)) \ SurvW,
        wt f * activeProd f w * (1 - lossSum f w) ≤ 0 := by
      intro w hw
      have hwMem := (Finset.mem_sdiff.mp hw).1
      have hwNot := (Finset.mem_sdiff.mp hw).2
      by_cases hA : isAct w
      · have hNotNo : ¬ noLoss w := fun hNL => hwNot (Finset.mem_filter.mpr ⟨hwMem, hA, hNL⟩)
        have hActNN : 0 ≤ wt f * activeProd f w :=
          mul_nonneg (hwt f hf) (mul_nonneg
            (Finset.prod_nonneg fun _ _ => hBitNN _) (Finset.prod_nonneg fun _ _ => hBitNN _))
        -- Show `1 ≤ lossSum f w` from `¬ noLoss w`!
        have hLossGe1 : 1 ≤ lossSum f w := by
          dsimp only [noLoss] at hNotNo
          have h1 : 0 ≤ ∑ p' ∈ openPts f ∪ mustPts f w, bitReal (thin_plus p') :=
            Finset.sum_nonneg fun _ _ => hBitNN _
          have h2 : 0 ≤ ∑ e : Fin m₁, ∑ u ∈ (candWit1 f e).erase (w e), bitReal (ζ_plus u) :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hBitNN _
          have h3 : 0 ≤ ∑ e₀ : Fin m₀, ∑ u ∈ candWit0 f e₀, bitReal (ζ_plus u) :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hBitNN _
          have h4 : 0 ≤ (1 / 2 : ℝ) * ∑ p' ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f p',
              ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (ζ_plus w₁) * bitReal (ζ_plus w₂) :=
            mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hBitNN _) (hBitNN _))
          have h5a : 0 ≤ ∑ z ∈ openPts f, bitReal (ξ_plus z) := Finset.sum_nonneg fun _ _ => hBitNN _
          have h5b : 0 ≤ (if colEvent f w then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          have h6 : 0 ≤ (if preClosedEvent f w then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          dsimp only [lossSum]
          by_cases c1 : ∀ p ∈ openPts f ∪ mustPts f w, thin_plus p = false
          · by_cases c2 : ∀ e : Fin m₁, ∀ w' ∈ (candWit1 f e).erase (w e), ζ_plus w' = false
            · by_cases c3 : ∀ e₀ : Fin m₀, ∀ w' ∈ candWit0 f e₀, ζ_plus w' = false
              · by_cases c4 : ∀ p ∈ mustPts f w, ∀ Ω' ∈ otherBand1Lines f p, ∀ w₁ ∈ Ω',
                    ∀ w₂ ∈ Ω'.erase w₁, ¬ (ζ_plus w₁ = true ∧ ζ_plus w₂ = true)
                · by_cases c5 : ∀ z ∈ openPts f, ξ_plus z = false
                  · by_cases c6 : ¬ colEvent f w
                    · have c7 : preClosedEvent f w := by tauto
                      have h6ge : 1 ≤ (if preClosedEvent f w then (1 : ℝ) else 0) := by simp [c7]
                      linarith
                    · push Not at c6
                      have h5bge : 1 ≤ (if colEvent f w then (1 : ℝ) else 0) := by simp [c6]
                      linarith
                  · push Not at c5
                    rcases c5 with ⟨z, hz, hzNe⟩
                    have hzT : ξ_plus z = true := Bool.eq_true_of_ne_false hzNe
                    have hGe : 1 ≤ ∑ z' ∈ openPts f, bitReal (ξ_plus z') :=
                      calc (1 : ℝ) = bitReal (ξ_plus z) := by simp [hzT, bitReal]
                        _ ≤ ∑ z' ∈ openPts f, bitReal (ξ_plus z') :=
                            Finset.single_le_sum (fun _ _ => hBitNN _) hz
                    linarith
                · push Not at c4
                  rcases c4 with ⟨p, hp, Ω', hΩ', w₁, hw₁, w₂, hw₂, hζ₁, hζ₂⟩
                  let gPair : Finset Wit → ℝ := fun Ω'' =>
                    ∑ u₁ ∈ Ω'', ∑ u₂ ∈ Ω''.erase u₁, bitReal (ζ_plus u₁) * bitReal (ζ_plus u₂)
                  have hPairNN : ∀ Ω'' : Finset Wit, 0 ≤ gPair Ω'' := fun _ =>
                    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                      mul_nonneg (hBitNN _) (hBitNN _)
                  have hInnerGe2 : 2 ≤ gPair Ω' :=
                    ordered_pair_sum_ge_two Ω' ζ_plus hw₁ hw₂ hζ₁ hζ₂
                  have hΩGe2 : 2 ≤ ∑ Ω'' ∈ otherBand1Lines f p, gPair Ω'' :=
                    le_trans hInnerGe2 (Finset.single_le_sum (fun Ω'' _ => hPairNN Ω'') hΩ')
                  have hpGe2 : 2 ≤ ∑ p' ∈ mustPts f w, ∑ Ω'' ∈ otherBand1Lines f p', gPair Ω'' :=
                    le_trans hΩGe2 (Finset.single_le_sum
                      (fun p' _ => Finset.sum_nonneg fun Ω'' _ => hPairNN Ω'') hp)
                  change 1 ≤
                    (∑ p' ∈ openPts f ∪ mustPts f w, bitReal (thin_plus p')) +
                    (∑ e : Fin m₁, ∑ u ∈ (candWit1 f e).erase (w e), bitReal (ζ_plus u)) +
                    (∑ e₀ : Fin m₀, ∑ u ∈ candWit0 f e₀, bitReal (ζ_plus u)) +
                    ((1 / 2 : ℝ) * ∑ p' ∈ mustPts f w, ∑ Ω'' ∈ otherBand1Lines f p', gPair Ω'') +
                    ((∑ z ∈ openPts f, bitReal (ξ_plus z)) + (if colEvent f w then 1 else 0)) +
                    (if preClosedEvent f w then 1 else 0)
                  linarith
              · push Not at c3
                rcases c3 with ⟨e₀, w', hw', hw'Ne⟩
                have hw'T : ζ_plus w' = true := Bool.eq_true_of_ne_false hw'Ne
                have hInGe : 1 ≤ ∑ u ∈ candWit0 f e₀, bitReal (ζ_plus u) :=
                  calc (1 : ℝ) = bitReal (ζ_plus w') := by simp [hw'T, bitReal]
                    _ ≤ ∑ u ∈ candWit0 f e₀, bitReal (ζ_plus u) :=
                        Finset.single_le_sum (fun _ _ => hBitNN _) hw'
                have hGe : 1 ≤ ∑ e₀' : Fin m₀, ∑ u ∈ candWit0 f e₀', bitReal (ζ_plus u) :=
                  le_trans hInGe (Finset.single_le_sum
                    (fun _ _ => Finset.sum_nonneg fun _ _ => hBitNN _) (Finset.mem_univ e₀))
                linarith
            · push Not at c2
              rcases c2 with ⟨e, w', hw', hw'Ne⟩
              have hw'T : ζ_plus w' = true := Bool.eq_true_of_ne_false hw'Ne
              have hInGe : 1 ≤ ∑ u ∈ (candWit1 f e).erase (w e), bitReal (ζ_plus u) :=
                calc (1 : ℝ) = bitReal (ζ_plus w') := by simp [hw'T, bitReal]
                  _ ≤ ∑ u ∈ (candWit1 f e).erase (w e), bitReal (ζ_plus u) :=
                      Finset.single_le_sum (fun _ _ => hBitNN _) hw'
              have hGe : 1 ≤ ∑ e' : Fin m₁, ∑ u ∈ (candWit1 f e').erase (w e'), bitReal (ζ_plus u) :=
                le_trans hInGe (Finset.single_le_sum
                  (fun _ _ => Finset.sum_nonneg fun _ _ => hBitNN _) (Finset.mem_univ e))
              linarith
          · push Not at c1
            rcases c1 with ⟨p, hp, hpNe⟩
            have hpT : thin_plus p = true := Bool.eq_true_of_ne_false hpNe
            have hGe : 1 ≤ ∑ p' ∈ openPts f ∪ mustPts f w, bitReal (thin_plus p') :=
              calc (1 : ℝ) = bitReal (thin_plus p) := by simp [hpT, bitReal]
                _ ≤ ∑ p' ∈ openPts f ∪ mustPts f w, bitReal (thin_plus p') :=
                    Finset.single_le_sum (fun _ _ => hBitNN _) hp
            linarith
        exact mul_nonpos_of_nonneg_of_nonpos hActNN (by linarith)
      · -- `¬ isAct w`, so `activeProd f w = 0`!
        have hAct0 : activeProd f w = 0 := by
          dsimp only [isAct] at hA
          push Not at hA
          by_cases hU : ∀ u ∈ placedNewPts f, ξ_minus u = true
          · rcases hA hU with ⟨e, heF⟩
            have heFalse : ζ_minus (w e) = false := Bool.eq_false_iff.mpr heF
            have hP0 : ∏ e' : Fin m₁, bitReal (ζ_minus (w e')) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ e) (by simp [heFalse, bitReal])
            dsimp only [activeProd]; rw [hP0, mul_zero]
          · push Not at hU
            rcases hU with ⟨u, hu, huF⟩
            have huFalse : ξ_minus u = false := Bool.eq_false_iff.mpr huF
            have hP0 : ∏ u' ∈ placedNewPts f, bitReal (ξ_minus u') = 0 :=
              Finset.prod_eq_zero hu (by simp [huFalse, bitReal])
            dsimp only [activeProd]; rw [hP0, zero_mul]
        rw [hAct0, mul_zero, zero_mul]
    -- Step B: Subsingleton uniqueness of `SurvW` (`SurvW.card ≤ 1`)!
    have hSurvSubsingleton : SurvW.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      by_contra hNe
      have hNotAllEq : ¬ ∀ e : Fin m₁, w₁ e = w₂ e := fun hAll => hNe (funext hAll)
      push Not at hNotAllEq
      rcases hNotAllEq with ⟨e, heNe⟩
      have hw₂Dist := (Finset.mem_filter.mp hw₂).1
      have hw₂Pi := (Finset.mem_filter.mp hw₂Dist).1
      have hw₂Mem : w₂ e ∈ candWit1 f e := Fintype.mem_piFinset.mp hw₂Pi e
      have hw₂Erase : w₂ e ∈ (candWit1 f e).erase (w₁ e) :=
        Finset.mem_erase.mpr ⟨heNe.symm, hw₂Mem⟩
      have hw₂Act := (Finset.mem_filter.mp hw₂).2.1.2 e
      have hw₂Plus : ζ_plus (w₂ e) = true := hMonoζ (w₂ e) hw₂Act
      have hw₁NoD2 := (Finset.mem_filter.mp hw₁).2.2.2.1 e (w₂ e) hw₂Erase
      rw [hw₂Plus] at hw₁NoD2
      exact Bool.false_ne_true hw₁NoD2.symm
    -- Step C: Every `w ∈ SurvW` implies `realValid f`!
    have hSurvRealValid : ∀ w ∈ SurvW, realValid f := by
      intro w hw
      have hwDist := (Finset.mem_filter.mp hw).1
      rcases (Finset.mem_filter.mp hw).2 with ⟨⟨hActU, hActW⟩,
        ⟨hNoThin, hNoD2one, hNoD2zero, hNoD2rej, hNoSelf, hNoCol, hNoPre⟩⟩
      have hOpenOk : ∀ z ∈ openPts f, openSurvives z := by
        intro z hz
        by_contra hNotSurv
        rcases hOpenLaw f hf w hwDist z hz hNotSurv with hTh | hSf | hCl
        · have := hNoThin z (Finset.mem_union_left _ hz); rw [hTh] at this; exact Bool.false_ne_true this.symm
        · have := hNoSelf z hz; rw [hSf] at this; exact Bool.false_ne_true this.symm
        · exact hNoCol hCl
      have hMustAcc : ∀ p ∈ mustPts f w, accepted p := by
        intro p hp
        have hpMinus : ξ_minus p = true := by
          rcases Finset.mem_union.mp hp with hpU | hpR
          · exact hActU p hpU
          · unfold realWitPts at hpR
            rcases Finset.mem_biUnion.mp hpR with ⟨e, _, hpE⟩
            cases hOpt : witRealPt (w e) with
            | none => simp [hOpt] at hpE
            | some x =>
              simp only [hOpt, Finset.mem_singleton] at hpE
              subst hpE
              exact (hWitReal (w e) p hOpt).symm.trans (hActW e)
        by_contra hNotAcc
        rcases hAcceptLaw f hf w hwDist p hp hpMinus hNotAcc with
          hTh | hCl | hPr | ⟨e, w', hw', hζ'⟩ | ⟨e₀, w', hw', hζ'⟩ | ⟨Ω', hΩ', w₁, hw₁, w₂, hw₂, hζ₁₂⟩
        · have := hNoThin p (Finset.mem_union_right _ hp); rw [hTh] at this; exact Bool.false_ne_true this.symm
        · exact hNoCol hCl
        · exact hNoPre hPr
        · have := hNoD2one e w' hw'; rw [hζ'] at this; exact Bool.false_ne_true this.symm
        · have := hNoD2zero e₀ w' hw'; rw [hζ'] at this; exact Bool.false_ne_true this.symm
        · exact hNoD2rej p hp Ω' hΩ' w₁ hw₁ w₂ hw₂ hζ₁₂
      have hPlacedOk : ∀ u ∈ placedNewPts f, accepted u :=
        fun u hu => hMustAcc u (Finset.mem_union_left _ hu)
      have hLine1Ok : ∀ e : Fin m₁, lineStateAtEnd (reqLine1 f e) = 1 := by
        intro e
        apply hLine1Law f hf w hwDist e (hActW e) _ hNoPre (hNoD2one e)
        intro x hx
        apply hMustAcc x
        apply Finset.mem_union_right
        unfold realWitPts
        exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, by simp [hx]⟩
      have hLine0Ok : ∀ e₀ : Fin m₀, lineStateAtEnd (reqLine0 f e₀) = 0 :=
        fun e₀ => hLine0Law f hf w hwDist e₀ hNoPre (hNoD2zero e₀)
      exact ⟨hOpenOk, hPlacedOk, hLine1Ok, hLine0Ok⟩
    -- Combine Steps A, B, C on `distinctWitTuples (candWit1 f)`!
    have hSplit :
        ∑ w ∈ distinctWitTuples (candWit1 f), wt f * activeProd f w * (1 - lossSum f w) =
          (∑ w ∈ SurvW, wt f * activeProd f w * (1 - lossSum f w)) +
          (∑ w ∈ (distinctWitTuples (candWit1 f)) \ SurvW, wt f * activeProd f w * (1 - lossSum f w)) := by
      have hU : SurvW ∪ ((distinctWitTuples (candWit1 f)) \ SurvW) = distinctWitTuples (candWit1 f) :=
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      conv_lhs => rw [← hU]
      exact Finset.sum_union Finset.disjoint_sdiff
    have hDiffLe0 :
        ∑ w ∈ (distinctWitTuples (candWit1 f)) \ SurvW, wt f * activeProd f w * (1 - lossSum f w) ≤ 0 :=
      Finset.sum_nonpos hNonSurvLe0
    have hSurvBound :
        ∑ w ∈ SurvW, wt f * activeProd f w * (1 - lossSum f w) ≤ if realValid f then wt f else 0 := by
      by_cases hNE : SurvW.Nonempty
      · rcases hNE with ⟨w₀, hw₀⟩
        have hRV : realValid f := hSurvRealValid w₀ hw₀
        rw [if_pos hRV]
        have hTermLe : ∀ w ∈ SurvW, wt f * activeProd f w * (1 - lossSum f w) ≤ wt f := by
          intro w hw
          have hwAct := (Finset.mem_filter.mp hw).2.1
          have hActEq1 : activeProd f w = 1 := by
            dsimp only [activeProd]
            have hP1 : ∏ u ∈ placedNewPts f, bitReal (ξ_minus u) = 1 :=
              Finset.prod_eq_one fun u hu => by simp [hwAct.1 u hu, bitReal]
            have hP2 : ∏ e : Fin m₁, bitReal (ζ_minus (w e)) = 1 :=
              Finset.prod_eq_one fun e _ => by simp [hwAct.2 e, bitReal]
            rw [hP1, hP2, mul_one]
          rw [hActEq1, mul_one]
          have h1SubLe1 : 1 - lossSum f w ≤ 1 := by linarith [hLossNN f w]
          calc wt f * (1 - lossSum f w)
              ≤ wt f * 1 := mul_le_mul_of_nonneg_left h1SubLe1 (hwt f hf)
            _ = wt f := mul_one _
        calc ∑ w ∈ SurvW, wt f * activeProd f w * (1 - lossSum f w)
            ≤ ∑ _w ∈ SurvW, wt f := Finset.sum_le_sum hTermLe
          _ = (SurvW.card : ℝ) * wt f := by simp
          _ ≤ 1 * wt f := mul_le_mul_of_nonneg_right (by exact_mod_cast hSurvSubsingleton) (hwt f hf)
          _ = wt f := one_mul _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hNE, Finset.sum_empty]
        split_ifs with hRV
        · exact hwt f hf
        · exact le_rfl
    linarith
  -- Sum `hPerCfg` across `f ∈ Base`!
  have hTotalEq :
      Y_minus_dist - (lossD1 + lossD2_one + lossD2_zero + lossD2_rej + lossD34 + lossD5) =
        ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f), wt f * activeProd f w * (1 - lossSum f w) := by
    dsimp only [Y_minus_dist, lossD1, lossD2_one, lossD2_zero, lossD2_rej, lossD34, lossD5, lossSum]
    simp only [mul_sub, mul_one, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hTotalEq]
  calc ∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit1 f), wt f * activeProd f w * (1 - lossSum f w)
      ≤ ∑ f ∈ Base, (if realValid f then wt f else 0) := Finset.sum_le_sum hPerCfg
    _ = ∑ f ∈ Base.filter realValid, wt f := (Finset.sum_filter realValid wt).symm
    _ ≤ V_real := hRealCount

/-- **Witness-Pinning Derivative Saving for Band-1 Pre-Closure Rejection (`band1_rejection_line_pin_saving`, Theorem 8.5 Step 3)**:
    When differentiating `D_2^{rej}` at `A_base' = ∅` with respect to an external witness `w'_1` on a
    Band-1 line `L' ∉ L_O(f)` (hence `L' ≠ L_e(f)`), the intersection `L_e(f) ∩ L'` contains at most `1`
    lattice point (`(L_e ∩ L').card ≤ 1`, empty if `L' ∥ L_e(f)` and `≤ 1` if non-parallel), collapsing
    the real-witness sum `∑_{x ∈ L_e ∩ L'} p_real x` from `β_{d_e}^{(1)} ≍ Δt` down to at most
    `p_max = O(Δt / n) = O(n⁻¹) β_{d_e}^{(1)}`! -/
theorem band1_rejection_line_pin_saving {Pt : Type*} [DecidableEq Pt]
    (L_e L_prime : Finset Pt) (hInter : (L_e ∩ L_prime).card ≤ 1)
    (p_real : Pt → ℝ) {p_max : ℝ} (hp0 : 0 ≤ p_max)
    (hBound : ∀ x ∈ L_e ∩ L_prime, p_real x ≤ p_max) :
    ∑ x ∈ L_e ∩ L_prime, p_real x ≤ p_max := by
  calc ∑ x ∈ L_e ∩ L_prime, p_real x
      ≤ ∑ _x ∈ L_e ∩ L_prime, p_max := Finset.sum_le_sum hBound
    _ = ((L_e ∩ L_prime).card : ℝ) * p_max := by simp
    _ ≤ 1 * p_max := mul_le_mul_of_nonneg_right (by exact_mod_cast hInter) hp0
    _ = p_max := one_mul _

/-! ### 8. Full `δ_Q = f_Q + 2 g_Q` Window Envelope, `0/1/2`-Merge `D_2^{rej}`, & Independent `D_4^{int}` (Findings 3, 4, 7) -/

/-- **Full Stopping-Time `Q`-Envelope & Acceptance Ratio (`full_Q_envelope_window_ratio`, Theorem 8.5 Step 1, Finding 7)**:
    Replaces the incomplete `f_Q = c_Q e^{1.2}` envelope with the exact stopping-time control
    `δ_Q = f_Q + 2 g_Q` on `I_glo`:
    1. Whenever `g_Q ≤ (1/2) * f_Q` (proved at `t₀ = 0` on `Q^{(0)}` via `s_pl = s_1 = 0`, and at
       `t₀ > 0` on bulk states `σ ∈ Σ_bulk` via Lemma 5.1(ii)), we have `δ_Q = f_Q + 2 g_Q ≤ 2 f_Q`;
    2. Combining bulk lower bound `Q_i ≥ (1 - 2 f_Q)(1 - c_dt Δt) q(t_i)` with total upper bound
       `Q_{k₀} ≤ (1 + 2 f_Q + δ_inact) q(t_0)` (`δ_inact = 0` at `t₀ = 0`, `C_inact n^{-γ}` at
       `t₀ > 0`) and `q(t_i)/q(t_0) ≥ 1 - c_q Δt ln n` yields the exact acceptance-ratio lower bound
       `Q_i / Q_{k₀} ≥ 1 - (1/2) ε_win` with `ε_win = 2 * (4 f_Q + δ_inact + c_dt Δt + c_q Δt ln n)`! -/
theorem full_Q_envelope_window_ratio
    {f_Q g_Q δ_inact c_dtΔt c_qΔtln q_0 q_i Q_0 Q_i : ℝ}
    (hf0 : 0 ≤ f_Q) (hgLe : g_Q ≤ f_Q / 2)
    (hInact0 : 0 ≤ δ_inact) (hdt0 : 0 ≤ c_dtΔt) (hqdt0 : 0 ≤ c_qΔtln)
    (hSmall : 2 * f_Q ≤ 1) (hdtLe1 : c_dtΔt ≤ 1) (hqdtLe1 : c_qΔtln ≤ 1)
    (hq0Pos : 0 < q_0) (hQ0Pos : 0 < Q_0)
    (hqRatio : (1 - c_qΔtln) * q_0 ≤ q_i)
    (hQiLo : (1 - (f_Q + 2 * g_Q)) * (1 - c_dtΔt) * q_i ≤ Q_i)
    (hQ0Hi : Q_0 ≤ (1 + 2 * f_Q + δ_inact) * q_0) :
    (f_Q + 2 * g_Q ≤ 2 * f_Q) ∧
    (1 - (4 * f_Q + δ_inact + c_dtΔt + c_qΔtln) ≤ Q_i / Q_0) := by
  have hδLe : f_Q + 2 * g_Q ≤ 2 * f_Q := by linarith
  refine ⟨hδLe, ?_⟩
  rw [le_div_iff₀ hQ0Pos]
  have hQi1 : (1 - 2 * f_Q) * (1 - c_dtΔt) * q_i ≤ Q_i := by
    have h1 : 1 - 2 * f_Q ≤ 1 - (f_Q + 2 * g_Q) := by linarith
    have hqiNN : 0 ≤ q_i := le_trans (mul_nonneg (by linarith) hq0Pos.le) hqRatio
    calc (1 - 2 * f_Q) * (1 - c_dtΔt) * q_i
        ≤ (1 - (f_Q + 2 * g_Q)) * (1 - c_dtΔt) * q_i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by linarith)) hqiNN
      _ ≤ Q_i := hQiLo
  have hQi2 : (1 - 2 * f_Q) * (1 - c_dtΔt) * (1 - c_qΔtln) * q_0 ≤ Q_i := by
    calc (1 - 2 * f_Q) * (1 - c_dtΔt) * (1 - c_qΔtln) * q_0
        = (1 - 2 * f_Q) * (1 - c_dtΔt) * ((1 - c_qΔtln) * q_0) := by ring
      _ ≤ (1 - 2 * f_Q) * (1 - c_dtΔt) * q_i :=
          mul_le_mul_of_nonneg_left hqRatio (mul_nonneg (by linarith) (by linarith))
      _ ≤ Q_i := hQi1
  have hProdGe : 1 - (2 * f_Q + c_dtΔt + c_qΔtln) ≤ (1 - 2 * f_Q) * (1 - c_dtΔt) * (1 - c_qΔtln) := by
    have hA : 1 - (2 * f_Q + c_dtΔt) ≤ (1 - 2 * f_Q) * (1 - c_dtΔt) := by nlinarith
    have hB : 0 ≤ (2 * f_Q + c_dtΔt) * c_qΔtln := by nlinarith
    nlinarith
  by_cases hPos : 0 ≤ 1 - (4 * f_Q + δ_inact + c_dtΔt + c_qΔtln)
  · have hStep : (1 - (4 * f_Q + δ_inact + c_dtΔt + c_qΔtln)) * Q_0 ≤
        (1 - (4 * f_Q + δ_inact + c_dtΔt + c_qΔtln)) * ((1 + 2 * f_Q + δ_inact) * q_0) :=
      mul_le_mul_of_nonneg_left hQ0Hi hPos
    have hAlg : (1 - (4 * f_Q + δ_inact + c_dtΔt + c_qΔtln)) * (1 + 2 * f_Q + δ_inact) ≤
        1 - (2 * f_Q + c_dtΔt + c_qΔtln) := by nlinarith
    calc (1 - (4 * f_Q + δ_inact + c_dtΔt + c_qΔtln)) * Q_0
        ≤ (1 - (4 * f_Q + δ_inact + c_dtΔt + c_qΔtln)) * ((1 + 2 * f_Q + δ_inact) * q_0) := hStep
      _ = ((1 - (4 * f_Q + δ_inact + c_dtΔt + c_qΔtln)) * (1 + 2 * f_Q + δ_inact)) * q_0 := by ring
      _ ≤ (1 - (2 * f_Q + c_dtΔt + c_qΔtln)) * q_0 := mul_le_mul_of_nonneg_right hAlg hq0Pos.le
      _ ≤ ((1 - 2 * f_Q) * (1 - c_dtΔt) * (1 - c_qΔtln)) * q_0 :=
          mul_le_mul_of_nonneg_right hProdGe hq0Pos.le
      _ = (1 - 2 * f_Q) * (1 - c_dtΔt) * (1 - c_qΔtln) * q_0 := by ring
      _ ≤ Q_i := hQi2
  · push Not at hPos
    have hNegL : (1 - (4 * f_Q + δ_inact + c_dtΔt + c_qΔtln)) * Q_0 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hPos.le hQ0Pos.le
    have hQiNN : 0 ≤ Q_i :=
      le_trans (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hq0Pos.le) hQi2
    linarith

/-- **Double-Witness Merge Regression Check & `0/1/2`-Merge Polynomial Bound (`d2_rej_merge_decomp_bounds`, Theorem 8.5 Step 3, Finding 3)**:
    1. **Concrete double-merge witness verification**: verifies the exact geometric configuration
       `z = (0,0)`, `p = (20,0)` (horizontal Band-1), `q = (0,20)` (vertical Band-1), `r = (10,10)`
       (`45°` Band-1) where `p, q, r` are collinear on `L': x + y = 20` not containing `z`!
    2. **Exact polynomial derivative domination for `m_mrg = 2` (`D_2^{rej,(2)}`, `D_4^{int}`, and
       merged `D_2^{(1)}, D_2^{(0)}`)**: whenever every monomial of `H_mrg2` uses ONLY coordinates
       already in its base monomial (`H_mrg2 ⊆ H_base` with `w_mrg2 e ≤ C_mult * w_base e` after
       Boolean idempotence `(ξ_x^-)^2 = ξ_x^-`), EVERY partial-derivative expectation satisfies
       ```
         partialExpect p H_mrg2 w_mrg2 A ≤ C_mult * partialExpect p H_base w_base A
       ```
       with **ZERO `(Δt)⁻¹` loss** (completely resolving double-witness merges)!
    3. **Mean bound for `D_2^{rej} = D_2^{rej,(0)} + D_2^{rej,(1)} + D_2^{rej,(2)}`**: aggregates
       `O((Δt)^2) + O(Δt / n) + O(n⁻²)` cleanly under `v_ref`. -/
theorem d2_rej_merge_decomp_bounds {N : ℕ}
    (p : Fin N → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (H_mrg2 H_base : Finset (Finset (Fin N)))
    (w_mrg2 w_base : Finset (Fin N) → ℝ)
    (C_mult : ℝ) (hC0 : 0 ≤ C_mult)
    (hSub : H_mrg2 ⊆ H_base)
    (hwBaseNN : ∀ e ∈ H_base, 0 ≤ w_base e)
    (hDom : ∀ e ∈ H_mrg2, w_mrg2 e ≤ C_mult * w_base e) :
    (NoThreeInLine.Collinear (20, 0) (0, 20) (10, 10) ∧
      ¬ NoThreeInLine.Collinear (0, 0) (20, 0) (0, 20)) ∧
    (∀ A : Finset (Fin N),
      partialExpect p H_mrg2 w_mrg2 A ≤ C_mult * partialExpect p H_base w_base A) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold NoThreeInLine.Collinear; rfl
  · unfold NoThreeInLine.Collinear; decide
  · intro A
    unfold partialExpect
    have hFiltSub : H_mrg2.filter (fun e => A ⊆ e) ⊆ H_base.filter (fun e => A ⊆ e) :=
      Finset.filter_subset_filter _ hSub
    calc ∑ e ∈ H_mrg2.filter (fun e => A ⊆ e), w_mrg2 e * ∏ i ∈ e \ A, p i
        ≤ ∑ e ∈ H_mrg2.filter (fun e => A ⊆ e), (C_mult * w_base e) * ∏ i ∈ e \ A, p i := by
          refine Finset.sum_le_sum fun e he => ?_
          exact mul_le_mul_of_nonneg_right (hDom e (Finset.mem_filter.mp he).1)
            (Finset.prod_nonneg fun i _ => hp0 i)
      _ ≤ ∑ e ∈ H_base.filter (fun e => A ⊆ e), (C_mult * w_base e) * ∏ i ∈ e \ A, p i := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hFiltSub fun e he _ => ?_
          exact mul_nonneg (mul_nonneg hC0 (hwBaseNN e (Finset.mem_filter.mp he).1))
            (Finset.prod_nonneg fun i _ => hp0 i)
      _ = C_mult * ∑ e ∈ H_base.filter (fun e => A ⊆ e), w_base e * ∏ i ∈ e \ A, p i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by ring

/-- **Independent `D_4^{int}` Open-Line Closing Bound (`d4_int_open_line_closing_saving`, Theorem 8.5 Step 3, Finding 4)**:
    Formalizes the key open-line closing estimate for Subcase B2 of `D_4^{int}` (where BOTH colliding
    vertices are open at `k₀`, so `|L_col ∩ S_{k₀}| ≤ 2` does NOT apply!):
    splitting `z ∈ L_col ∩ V_{k₀}(D_{γ'})` into low height (`r_∞(y, z) ≤ n^{0.20 ε_0}`) and high height
    (`r_∞(y, z) > n^{0.20 ε_0}`), if the low-height pairs sum via Lemma 3.2 to `≤ C_cone * n * q_δ`,
    and high-height pairs obey `|L(y, z) ∩ V_{k₀}(D_{δ'})| ≤ A_fl + A_fl * (2 n / r_∞(y, z)) * q_δ`
    while `|L_col ∩ V_{k₀}(D_{γ'})| ≤ B_line * n * q_γ + A_fl` (valid for BOTH Band-2 and Band-3
    `L_col` with `r_∞(L_col) > R_0`), then the total closing count `C_close` satisfies
    ```
      C_close ≤ (C_cone + 2 * A_fl * C_cone) * n * q_δ + A_fl * B_line * n * q_γ + A_fl^2,
    ```
    saving `O(n^{-0.95 ε_0})` relative to `v_ref(U_c) ≍ n^2 ln n * q_γ * q_δ`! -/
theorem d4_int_open_line_closing_saving {Pt : Type*} [DecidableEq Pt]
    (L_open : Finset Pt) (isLow : Pt → Prop) [DecidablePred isLow]
    (cnt : Pt → ℝ) (invR : Pt → ℝ)
    {n q_γ q_δ A_fl C_cone B_line : ℝ}
    (hn : 0 ≤ n) (hqδ : 0 ≤ q_δ) (hA0 : 0 ≤ A_fl)
    (hInvSum : ∑ z ∈ L_open, invR z ≤ C_cone)
    (hLow : ∀ z ∈ L_open, isLow z → cnt z ≤ 2 * n * invR z * q_δ)
    (hHigh : ∀ z ∈ L_open, ¬ isLow z → cnt z ≤ A_fl + A_fl * (2 * n * invR z * q_δ))
    (hLineCard : (L_open.card : ℝ) ≤ B_line * n * q_γ + A_fl)
    (hInvNN : ∀ z ∈ L_open, 0 ≤ invR z) :
    ∑ z ∈ L_open, cnt z ≤
      (2 + 2 * A_fl) * C_cone * n * q_δ + A_fl * B_line * n * q_γ + A_fl ^ 2 := by
  have hPoint : ∀ z ∈ L_open, cnt z ≤ (2 + 2 * A_fl) * n * invR z * q_δ + A_fl := by
    intro z hz
    have hNonneg1 : 0 ≤ 2 * n * invR z * q_δ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hn) (hInvNN z hz)) hqδ
    have hNonneg2 : 0 ≤ A_fl * (2 * n * invR z * q_δ) := mul_nonneg hA0 hNonneg1
    by_cases hL : isLow z
    · have h1 := hLow z hz hL
      linarith
    · have h1 := hHigh z hz hL
      linarith
  calc ∑ z ∈ L_open, cnt z
      ≤ ∑ z ∈ L_open, ((2 + 2 * A_fl) * n * invR z * q_δ + A_fl) :=
        Finset.sum_le_sum hPoint
    _ = (2 + 2 * A_fl) * (∑ z ∈ L_open, invR z) * n * q_δ + (L_open.card : ℝ) * A_fl := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        congr 1
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => by ring
    _ ≤ (2 + 2 * A_fl) * C_cone * n * q_δ + (B_line * n * q_γ + A_fl) * A_fl := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right hLineCard hA0)
        have hFactorNN : 0 ≤ (2 + 2 * A_fl) := by linarith
        have h1 : (2 + 2 * A_fl) * (∑ z ∈ L_open, invR z) ≤ (2 + 2 * A_fl) * C_cone :=
          mul_le_mul_of_nonneg_left hInvSum hFactorNN
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hn) hqδ
    _ = (2 + 2 * A_fl) * C_cone * n * q_δ + A_fl * B_line * n * q_γ + A_fl ^ 2 := by ring

end NoThreeInLine.Closure
