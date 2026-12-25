import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Prob.Freedman

/-!
# Boundedness and Freedman Concentration Across All DEM Ensembles (Theorem 8.2)

Formalizes **Theorem 8.2** (`thm_boundedness`) from Section 8.1 of the manuscript:
1. Directly instantiates `Freedman.freedman_supermartingale` into a ready-to-use barrier-crossing
   concentration bound parameterized by the Freedman ratio `R_F = λ² / (2 * (V_max + M_step * λ / 3))`;
2. Proves the explicit union bound across any finite family of `M_vars` supermartingales
   (polynomial in `n`) once `R_F ≥ C_log * ln n` (`union_bound_freedman_superpoly`);
3. Verifies the explicit Freedman ratio exponents across all 4 variance mechanisms for
   `E_glo, E_stk, E_con` (`freedman_ratio_ensemble_mechanisms`, `Ω̃(n^{η₁ / 6})`) and for the
   `2^D`-state character energy `Z_{χ, s'}` (`freedman_ratio_char_energy`, `Ω(n^{1 - 0.002 ε₀})`)!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-- **Freedman Ratio Comparison Lemma**:
    If `0 < lam`, `0 ≤ V_max`, `0 ≤ M_step`, and `R_F * (2 * (V_max + M_step * lam / 3)) ≤ lam ^ 2`
    with `0 < V_max + M_step * lam / 3`, then
    `exp(-lam² / (2 * (V_max + M_step * lam / 3))) ≤ exp(-R_F)`! -/
theorem exp_freedman_le_exp_neg_ratio {lam V_max M_step R_F : ℝ}
    (hDen : 0 < V_max + M_step * lam / 3)
    (hRatio : R_F * (2 * (V_max + M_step * lam / 3)) ≤ lam ^ 2) :
    Real.exp (-(lam ^ 2) / (2 * (V_max + M_step * lam / 3))) ≤ Real.exp (-R_F) := by
  apply Real.exp_le_exp.mpr
  have h2Den : 0 < 2 * (V_max + M_step * lam / 3) := by linarith
  have hDiv : R_F ≤ lam ^ 2 / (2 * (V_max + M_step * lam / 3)) :=
    (le_div_iff₀ h2Den).mpr hRatio
  have hNeg : -(lam ^ 2) / (2 * (V_max + M_step * lam / 3)) = -(lam ^ 2 / (2 * (V_max + M_step * lam / 3))) := by
    ring
  linarith

/-- Predictable quadratic variation `∑_{j < k} 𝔼[(ΔX_j)² | ℱ_j]` of an adapted process `X`. -/
noncomputable def quadVar {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω)
    (ℱ : FinFiltration Ω) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (X (j + 1) ω' - X j ω') ^ 2) ω

/-- **Theorem 8.2 Core (`thm_boundedness_freedman_family`)**:
    Given a finite family of `M_vars` adapted supermartingales `(Z_r)` on a finite probability
    space `(Ω, μ)` with discrete filtration `ℱ` (`N` steps, `Z_r 0 = 0`), if every `r` satisfies
    the Freedman hypotheses with one-step cap `M_step`, predictable quadratic variation `≤ V_max`,
    and Freedman ratio `≥ R_F`, then
    ```
      ℙ(∃ r, ∃ k ≤ N, Z_r(k) ≥ lam ∧ quadVar_r(k) ≤ V_max) ≤ M_vars * exp(-R_F)!
    ``` -/
theorem thm_boundedness_freedman_family {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (N : ℕ)
    (Z : ι → ℕ → Ω → ℝ)
    {M_step V_max lam R_F : ℝ}
    (hZ0 : ∀ r : ι, ∀ ω, Z r 0 ω = 0)
    (hAdapt : ∀ r : ι, ∀ k ≤ N, IsMeasurable ℱ k (Z r k))
    (hMpos : 0 < M_step) (hVpos : 0 < V_max) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (V_max + M_step * lam / 3)) ≤ lam ^ 2)
    (hSuper : ∀ r : ι, ∀ i < N,
      ∀ ω, μ.condExp ℱ i (fun ω' => Z r (i + 1) ω' - Z r i ω') ω ≤ 0)
    (hCap : ∀ r : ι, ∀ i < N,
      ∀ ω, Z r (i + 1) ω - Z r i ω ≤ M_step) :
    μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N,
        lam ≤ Z r k ω ∧
        quadVar μ ℱ (Z r) k ω ≤ V_max) ≤
      (Fintype.card ι : ℝ) * Real.exp (-R_F) := by
  have hDen : 0 < V_max + M_step * lam / 3 := by positivity
  have hExpLe := exp_freedman_le_exp_neg_ratio hDen hRatio
  calc μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N,
          lam ≤ Z r k ω ∧
          quadVar μ ℱ (Z r) k ω ≤ V_max)
      ≤ ∑ r : ι, μ.probOf (fun ω => ∃ k ≤ N,
          lam ≤ Z r k ω ∧
          quadVar μ ℱ (Z r) k ω ≤ V_max) :=
        μ.probOf_exists_univ_le _
    _ ≤ ∑ _r : ι, Real.exp (-R_F) := by
        apply Finset.sum_le_sum; intro r _
        have hFr := μ.freedman_supermartingale ℱ N (Z r) (hZ0 r) (hAdapt r)
          hMpos (hCap r) (hSuper r) hLamPos hVpos
        have hEqExp : Real.exp (-(lam ^ 2 / (2 * (V_max + lam * M_step / 3)))) =
            Real.exp (-(lam ^ 2) / (2 * (V_max + M_step * lam / 3))) := by
          congr 1; ring
        rw [hEqExp] at hFr
        exact le_trans hFr hExpLe
    _ = (Fintype.card ι : ℝ) * Real.exp (-R_F) := by simp

/-- **Freedman Ratio Verification for Ensemble Variables `E_glo, E_stk, E_con` (Theorem 8.2(i))**:
    With `lam = c_lam * g * v_ref`, one-step bound `M_step ≤ C_M * g * v_ref / n^{η₁/6}`,
    and predictable quadratic variation `V_max ≤ C_V * (g * v_ref)² / n^{η₁/6}`, the Freedman ratio
    satisfies `R_F ≥ (c_lam² / (2 * (C_V + C_M * c_lam / 3))) * n^{η₁/6}`! -/
theorem freedman_ratio_ensemble_mechanisms
    {c_lam C_V C_M gv n_pow lam V_max M_step : ℝ}
    (hcLam : 0 < c_lam) (hCV : 0 ≤ C_V) (hCM : 0 ≤ C_M) (hDenC : 0 < C_V + C_M * c_lam / 3)
    (hgv : 0 < gv) (hnp : 0 < n_pow)
    (hLam : lam = c_lam * gv)
    (hV : V_max ≤ C_V * gv ^ 2 / n_pow)
    (hM : M_step ≤ C_M * gv / n_pow) :
    let R_F := (c_lam ^ 2 / (2 * (C_V + C_M * c_lam / 3))) * n_pow
    R_F * (2 * (V_max + M_step * lam / 3)) ≤ lam ^ 2 := by
  intro R_F
  have hRFpos : 0 ≤ R_F := by dsimp only [R_F]; positivity
  have hVM : V_max + M_step * lam / 3 ≤ (C_V + C_M * c_lam / 3) * gv ^ 2 / n_pow := by
    rw [hLam]
    have h1 : M_step * (c_lam * gv) / 3 ≤ (C_M * gv / n_pow) * (c_lam * gv) / 3 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_right hM (mul_nonneg hcLam.le hgv.le)
    have hEq : C_V * gv ^ 2 / n_pow + C_M * gv / n_pow * (c_lam * gv) / 3 =
        (C_V + C_M * c_lam / 3) * gv ^ 2 / n_pow := by ring
    linarith
  calc R_F * (2 * (V_max + M_step * lam / 3))
      ≤ R_F * (2 * ((C_V + C_M * c_lam / 3) * gv ^ 2 / n_pow)) :=
        mul_le_mul_of_nonneg_left (by linarith) hRFpos
    _ = (c_lam * gv) ^ 2 := by
        dsimp only [R_F]
        have h3Ne : C_V * 3 + c_lam * C_M ≠ 0 := by nlinarith
        field_simp [hDenC.ne', hnp.ne', h3Ne] <;> ring
    _ = lam ^ 2 := by rw [hLam]

/-- **Freedman Ratio Verification for `2^D`-State Character Energy `Z_{χ, s'}` (Theorem 8.2(ii))**:
    With `lam = c_χ * Φ²`, `V_max ≤ C_V * Φ⁴ / n^{1 - 0.002 ε₀}`, and `M_step ≤ C_M * Φ² / n^{1 - 0.002 ε₀}`,
    the Freedman ratio is `≥ (c_χ² / (2 * (C_V + C_M * c_χ / 3))) * n^{1 - 0.002 ε₀}`! -/
theorem freedman_ratio_char_energy
    {c_χ C_V C_M PhiSq n_pow lam V_max M_step : ℝ}
    (hcχ : 0 < c_χ) (hCV : 0 ≤ C_V) (hCM : 0 ≤ C_M) (hDenC : 0 < C_V + C_M * c_χ / 3)
    (hPhi : 0 < PhiSq) (hnp : 0 < n_pow)
    (hLam : lam = c_χ * PhiSq)
    (hV : V_max ≤ C_V * PhiSq ^ 2 / n_pow)
    (hM : M_step ≤ C_M * PhiSq / n_pow) :
    let R_F := (c_χ ^ 2 / (2 * (C_V + C_M * c_χ / 3))) * n_pow
    R_F * (2 * (V_max + M_step * lam / 3)) ≤ lam ^ 2 :=
  freedman_ratio_ensemble_mechanisms hcχ hCV hCM hDenC hPhi hnp hLam hV hM

/-- **Polynomial Union-Bound Decay**:
    Whenever `M_vars ≤ n ^ d` (`n ≥ 2`) and `R_F ≥ (d + 2) * ln n`, we have
    `M_vars * exp(-R_F) ≤ 1 / n² ≤ 1 / 4`! -/
theorem union_bound_freedman_superpoly {n R_F : ℝ} {M_vars d : ℕ}
    (hn : 2 ≤ n)
    (hVars : (M_vars : ℝ) ≤ n ^ d)
    (hRF : ((d + 2 : ℕ) : ℝ) * Real.log n ≤ R_F) :
    (M_vars : ℝ) * Real.exp (-R_F) ≤ 1 / 4 := by
  have hnPos : 0 < n := by linarith
  have hExp : Real.exp (-R_F) ≤ Real.exp (-(((d + 2 : ℕ) : ℝ) * Real.log n)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hPowEq : Real.exp (-(((d + 2 : ℕ) : ℝ) * Real.log n)) = (n ^ (d + 2))⁻¹ := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hnPos]
  calc (M_vars : ℝ) * Real.exp (-R_F)
      ≤ n ^ d * (n ^ (d + 2))⁻¹ := by
        rw [← hPowEq]
        exact mul_le_mul hVars hExp (Real.exp_pos _).le (pow_nonneg hnPos.le d)
    _ = 1 / n ^ 2 := by
        rw [pow_add]
        have hd : n ^ d ≠ 0 := pow_ne_zero d hnPos.ne'
        have h2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hnPos.ne'
        field_simp [hd, h2]
    _ ≤ 1 / 4 := by
        apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
        nlinarith

/-! ### Four-Way One-Step Band-3 Deletion Decomposition & Cycle-Deletion Control (Theorem 8.3 Step 1) -/

/-- **Four-Way One-Step Band-3 Deletion Partition (`band3_deletion_four_way_bound`, Theorem 8.3 Step 1)**:
    At step `i ∈ [k_act(V), min(I, J_V))` (`i + 1 < J_V`) with `w_{i+1} = x*`, realizations `f ∈ V_i`
    deleted at an open vertex `ζ ∈ O(V)` via `E_del = {x*, w, f(ζ)}` (`w ∈ S_i`, `r_∞(L_del) > n^{η₁}`,
    `x* ∉ f(V_F)`) partition into four classes (`cls : α → Fin 4`):
    - `0` (`B_hyp`): hyperedge coincidence (`L_del ∈ {L(U_1), ..., L(U_m)}` or `L_del = L(E_1)`),
    - `1` (`B_line`): deterministic boundary line coincidence (`L_del ∈ {L_1, L_2}`),
    - `2` (`B_cross`): **cross-incident cycle-creating deletion** (`|L_del ∩ f(V_F)| ≥ 2`, where `L_del`
      hits another vertex `f(b)` with `b ∈ V_F \ {ζ}`, potentially forming a cycle outside `C_forest`
      as in `Geometry.oneStepCycle_not_inCForest`),
    - `3` (`B_pend`): **genuine pendant deletion** (`L_del ∩ f(V_F) = {f(ζ)}`, preserving `C_forest`
      via `Geometry.inCForest_add_pendant_line`). -/
theorem band3_deletion_four_way_bound {α : Type*} [DecidableEq α]
    (DelHits : Finset α) (cls : α → Fin 4) (wt : α → ℝ)
    {B_hyp B_line B_cross B_pend : ℝ}
    (h0 : ∑ h ∈ DelHits.filter (fun h => cls h = 0), wt h ≤ B_hyp)
    (h1 : ∑ h ∈ DelHits.filter (fun h => cls h = 1), wt h ≤ B_line)
    (h2 : ∑ h ∈ DelHits.filter (fun h => cls h = 2), wt h ≤ B_cross)
    (h3 : ∑ h ∈ DelHits.filter (fun h => cls h = 3), wt h ≤ B_pend) :
    ∑ h ∈ DelHits, wt h ≤ B_hyp + B_line + B_cross + B_pend := by
  have hPart : DelHits =
      (Finset.univ : Finset (Fin 4)).biUnion (fun c => DelHits.filter (fun h => cls h = c)) := by
    ext h
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun hh => ⟨cls h, hh, rfl⟩, fun ⟨_, hh, _⟩ => hh⟩
  have hSum : ∑ h ∈ DelHits, wt h =
      ∑ c : Fin 4, ∑ h ∈ DelHits.filter (fun h => cls h = c), wt h := by
    conv_lhs => rw [hPart]
    rw [Finset.sum_biUnion]
    intro c₁ _ c₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro h hm1 hm2
    exact hne ((Finset.mem_filter.mp hm1).2.symm.trans (Finset.mem_filter.mp hm2).2)
  rw [hSum, Fin.sum_univ_four]
  linarith

/-- **Subchain Factorization for Cross-Incident Cycle Deletions on `E_stk` (`cross_deletion_subchain_stk_bound`)**:
    When `L_del` connects `f(α)` (`α ∈ U_a`) and `f(β)` (`β ∈ U_c`, `1 ≤ a < c ≤ m`) on `V ∈ E_stk`,
    walking the already-activated subchains `T_{≤ a}` (`≤ 2 v_1`), `T_{(a, c-1]}` (`≤ 2 v_2`), closing
    `U_c` against the fixed line `L_del = L(x*, f(α))` (`≤ ε_close * v_c`), and walking `T_{> c}` (`≤ 2 v_4`)
    bounds the cross-incident count by `8 * ε_close * v_ref(V)` with zero `n^{0.02 ε₀}` pre-extension loss! -/
theorem cross_deletion_subchain_stk_bound
    {C₁ C₂ C_c C₄ v₁ v₂ v_c v₄ v_ref ε_close : ℝ}
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂) (hCc0 : 0 ≤ C_c) (hC₄0 : 0 ≤ C₄)
    (hv₁0 : 0 ≤ v₁) (hv₂0 : 0 ≤ v₂) (hvc0 : 0 ≤ v_c) (hv₄0 : 0 ≤ v₄) (hε0 : 0 ≤ ε_close)
    (h1 : C₁ ≤ 2 * v₁) (h2 : C₂ ≤ 2 * v₂) (hc : C_c ≤ ε_close * v_c) (h4 : C₄ ≤ 2 * v₄)
    (hProd : v₁ * v₂ * v_c * v₄ = v_ref) :
    C₁ * C₂ * C_c * C₄ ≤ 8 * ε_close * v_ref := by
  have h12 : C₁ * C₂ ≤ (2 * v₁) * (2 * v₂) :=
    mul_le_mul h1 h2 hC₂0 (by positivity)
  have h12c : C₁ * C₂ * C_c ≤ (2 * v₁) * (2 * v₂) * (ε_close * v_c) :=
    mul_le_mul h12 hc hCc0 (by positivity)
  calc C₁ * C₂ * C_c * C₄
      ≤ ((2 * v₁) * (2 * v₂) * (ε_close * v_c)) * (2 * v₄) :=
        mul_le_mul h12c h4 hC₄0 (by positivity)
    _ = 8 * ε_close * (v₁ * v₂ * v_c * v₄) := by ring
    _ = 8 * ε_close * v_ref := by rw [hProd]

/-- **Cauchy–Schwarz Inverse-Height Sum Bound (`sum_inv_sq_cauchy_schwarz`, Theorem 8.3 Step 1 `E_con`)**:
    For boundary placed-vertex cross-incident deletions (`b = u_1` or `u_m` in `S(V)` on `V ∈ E_con`),
    bounds `(∑_{y ∈ S_high} 1 / r_∞(v, y))² ≤ S_high.card * W_i(v)` where
    `W_i(v) = ∑_{y ∈ S_high} 1 / r_∞(v, y)² ≤ C_sq n^{-η₁}` (Lemma 4.5(ii)), yielding
    `∑_{y ∈ S_high} 1 / r_∞(v, y) = O(n^{(1 - η₁)/2})`! -/
theorem sum_inv_sq_cauchy_schwarz {α : Type*} (S_high : Finset α) (inv_r : α → ℝ) :
    (∑ y ∈ S_high, inv_r y) ^ 2 ≤ (S_high.card : ℝ) * ∑ y ∈ S_high, (inv_r y) ^ 2 := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S_high (fun _ => (1 : ℝ)) inv_r
  simpa using hCS

/-- **Additive Floor Retention in Depth-1 Motif Jump Ratio (`window_width_floor_ratio_bound`, Theorem 8.3)**:
    Retains the mandatory additive `n^{0.02 ε₀}` floor in `n^{0.02 ε₀} * max 1 (c_rel * v_motif)` on a
    depth-`1` local motif (which CANNOT be collapsed to `O(n^{-0.97}) * v_motif` when `v_motif = O(n^{0.96 ε₀} ln n) ≪ n`
    near blocking `α ≈ 1 - ε₀`), and divides both additive pieces by the window width `W_V(t_{k'}) ≥ W_floor`
    (feeding into `local_subchain_pendant_stk_bound` for multi-step chains in Theorem 8.3(1)(a),(d)). -/
theorem window_width_floor_ratio_bound
    {J_jump n_eps c_rel v_ref W_V W_floor R_win : ℝ}
    (hn0 : 0 ≤ n_eps) (hc0 : 0 ≤ c_rel) (hv0 : 0 ≤ v_ref)
    (hWfPos : 0 < W_floor) (hWge : W_floor ≤ W_V)
    (hJump : J_jump ≤ n_eps * max 1 (c_rel * v_ref))
    (hWin : v_ref ≤ R_win * W_V) :
    J_jump ≤ n_eps + (n_eps * c_rel) * v_ref ∧
    J_jump / W_V ≤ n_eps / W_floor + n_eps * c_rel * R_win := by
  have hWVPos : 0 < W_V := lt_of_lt_of_le hWfPos hWge
  have hCrNN : 0 ≤ c_rel * v_ref := mul_nonneg hc0 hv0
  have hMaxLe : max 1 (c_rel * v_ref) ≤ 1 + c_rel * v_ref :=
    max_le (by linarith) (by linarith)
  have hAdd : J_jump ≤ n_eps + (n_eps * c_rel) * v_ref := by
    calc J_jump ≤ n_eps * max 1 (c_rel * v_ref) := hJump
      _ ≤ n_eps * (1 + c_rel * v_ref) := mul_le_mul_of_nonneg_left hMaxLe hn0
      _ = n_eps + (n_eps * c_rel) * v_ref := by ring
  refine ⟨hAdd, ?_⟩
  have hDiv1 : n_eps / W_V ≤ n_eps / W_floor :=
    div_le_div_of_nonneg_left hn0 hWfPos hWge
  have hDiv2 : ((n_eps * c_rel) * v_ref) / W_V ≤ n_eps * c_rel * R_win := by
    calc ((n_eps * c_rel) * v_ref) / W_V
        ≤ ((n_eps * c_rel) * (R_win * W_V)) / W_V := by
          apply div_le_div_of_nonneg_right _ hWVPos.le
          exact mul_le_mul_of_nonneg_left hWin (mul_nonneg hn0 hc0)
      _ = n_eps * c_rel * R_win := by
          field_simp [hWVPos.ne']
  calc J_jump / W_V
      ≤ (n_eps + (n_eps * c_rel) * v_ref) / W_V :=
        div_le_div_of_nonneg_right hAdd hWVPos.le
    _ = n_eps / W_V + ((n_eps * c_rel) * v_ref) / W_V := add_div _ _ _
    _ ≤ n_eps / W_floor + n_eps * c_rel * R_win := add_le_add hDiv1 hDiv2

/-- **Three-Role Closing-Step Bound on `U_c` (`closing_step_three_role_bound`, Theorem 8.3(1)(c))**:
    Establishes the uniform closing-step bound `C_c ≤ ε_close * max 1 (1 / ρ_uc) * v_c` across all
    three vertex-role cases of `U_c = (z_{c-1}, u_c, z_c)` (`c ≥ 2`, fixed prefix `y = f(z_{c-1}) ∉ L_del`):
    - `role = 0` (`β = u_c ∈ S, z_c ∈ O`): `≤ 2` placed points on `L_del ∩ S_i`, each splitting `r_∞(L')`
      at `n^{0.20 ε₀}` with additive floor `n_fl ≤ c_fl * (v_c / ρ_uc)`;
    - `role = 1` (`u_c ∈ S, β = z_c ∈ O`): `≤ K_cone` pairs for `r_∞(L_del) ≤ n^{0.20 ε₀}` (Lemma 4.6)
      plus `< n_pre` pairs for `r_∞(L_del) > n^{0.20 ε₀}` (Theorem 3.9), divided by `v_c ≥ v_min * ρ_uc`;
    - `role = 2` (`u_c, z_c ∈ O`): `≤ c_low3 * v_c` for `r_∞(U_c) ≤ n^{0.20 ε₀}` (Lemmas 4.4(iii) + 3.1)
      plus `≤ n_pre * (1 + c_hi3 * v_c)` for `r_∞(U_c) > n^{0.20 ε₀}`, divided by `v_c ≥ v_min2`. -/
theorem closing_step_three_role_bound (role : Fin 3)
    {C_c v_c ρ_uc c_low c_hi c_fl n_fl K_cone n_pre v_min c_low3 c_hi3 v_min2 ε_close : ℝ}
    (hvcPos : 0 < v_c) (hρPos : 0 < ρ_uc) (hε0 : 0 ≤ ε_close)
    (hnpre0 : 0 ≤ n_pre) (hK0 : 0 ≤ K_cone)
    (hvminPos : 0 < v_min) (hvmin2Pos : 0 < v_min2)
    (hRole0 : role = 0 →
      C_c ≤ 2 * (c_low * (v_c / ρ_uc) + n_fl + c_hi * (v_c / ρ_uc)) ∧
      n_fl ≤ c_fl * (v_c / ρ_uc) ∧
      2 * (c_low + c_fl + c_hi) ≤ ε_close)
    (hRole1 : role = 1 →
      C_c ≤ K_cone + n_pre ∧
      v_min * ρ_uc ≤ v_c ∧
      (K_cone + n_pre) / v_min ≤ ε_close)
    (hRole2 : role = 2 →
      C_c ≤ c_low3 * v_c + n_pre * max 1 (c_hi3 * v_c) ∧
      0 ≤ c_hi3 ∧
      v_min2 ≤ v_c ∧
      c_low3 + n_pre / v_min2 + n_pre * c_hi3 ≤ ε_close) :
    C_c ≤ ε_close * max 1 (1 / ρ_uc) * v_c := by
  have hInvLe : 1 / ρ_uc ≤ max 1 (1 / ρ_uc) := le_max_right _ _
  have hOneLe : (1 : ℝ) ≤ max 1 (1 / ρ_uc) := le_max_left _ _
  fin_cases role
  · rcases hRole0 rfl with ⟨hC, hFl, hEps⟩
    have h1 : C_c ≤ 2 * (c_low + c_fl + c_hi) * (1 / ρ_uc) * v_c := by
      calc C_c ≤ 2 * (c_low * (v_c / ρ_uc) + n_fl + c_hi * (v_c / ρ_uc)) := hC
        _ ≤ 2 * ((c_low + c_fl + c_hi) * (v_c / ρ_uc)) := by linarith
        _ = 2 * (c_low + c_fl + c_hi) * (1 / ρ_uc) * v_c := by ring
    calc C_c ≤ 2 * (c_low + c_fl + c_hi) * (1 / ρ_uc) * v_c := h1
      _ ≤ ε_close * (1 / ρ_uc) * v_c := by
          apply mul_le_mul_of_nonneg_right _ hvcPos.le
          exact mul_le_mul_of_nonneg_right hEps (by positivity)
      _ ≤ ε_close * max 1 (1 / ρ_uc) * v_c := by
          apply mul_le_mul_of_nonneg_right _ hvcPos.le
          exact mul_le_mul_of_nonneg_left hInvLe hε0
  · rcases hRole1 rfl with ⟨hC, hVmin, hEps⟩
    have hDivLe : 1 ≤ (1 / ρ_uc) * v_c / v_min := by
      have h1 : v_min ≤ (1 / ρ_uc) * v_c := by
        have : v_min * ρ_uc / ρ_uc ≤ v_c / ρ_uc :=
          div_le_div_of_nonneg_right hVmin hρPos.le
        have hEq1 : v_min * ρ_uc / ρ_uc = v_min := mul_div_cancel_right₀ v_min hρPos.ne'
        have hEq2 : v_c / ρ_uc = (1 / ρ_uc) * v_c := by ring
        linarith
      exact (le_div_iff₀ hvminPos).mpr (by linarith)
    calc C_c ≤ (K_cone + n_pre) * 1 := by linarith
      _ ≤ (K_cone + n_pre) * ((1 / ρ_uc) * v_c / v_min) :=
          mul_le_mul_of_nonneg_left hDivLe (add_nonneg hK0 hnpre0)
      _ = ((K_cone + n_pre) / v_min) * (1 / ρ_uc) * v_c := by ring
      _ ≤ ε_close * (1 / ρ_uc) * v_c := by
          apply mul_le_mul_of_nonneg_right _ hvcPos.le
          exact mul_le_mul_of_nonneg_right hEps (by positivity)
      _ ≤ ε_close * max 1 (1 / ρ_uc) * v_c := by
          apply mul_le_mul_of_nonneg_right _ hvcPos.le
          exact mul_le_mul_of_nonneg_left hInvLe hε0
  · rcases hRole2 rfl with ⟨hC, hchi0, hVmin2, hEps⟩
    have hChiNN : 0 ≤ c_hi3 * v_c := mul_nonneg hchi0 hvcPos.le
    have hMax : max 1 (c_hi3 * v_c) ≤ 1 + c_hi3 * v_c :=
      max_le (by linarith) (by linarith)
    have h1Le : 1 ≤ v_c / v_min2 := (le_div_iff₀ hvmin2Pos).mpr (by linarith)
    have hC2 : C_c ≤ (c_low3 + n_pre / v_min2 + n_pre * c_hi3) * v_c := by
      have hM1 : n_pre * max 1 (c_hi3 * v_c) ≤ n_pre + n_pre * c_hi3 * v_c := by
        calc n_pre * max 1 (c_hi3 * v_c) ≤ n_pre * (1 + c_hi3 * v_c) :=
              mul_le_mul_of_nonneg_left hMax hnpre0
          _ = n_pre + n_pre * c_hi3 * v_c := by ring
      have hM2 : n_pre ≤ (n_pre / v_min2) * v_c := by
        calc n_pre = n_pre * 1 := (mul_one _).symm
          _ ≤ n_pre * (v_c / v_min2) := mul_le_mul_of_nonneg_left h1Le hnpre0
          _ = (n_pre / v_min2) * v_c := by ring
      linarith
    calc C_c ≤ (c_low3 + n_pre / v_min2 + n_pre * c_hi3) * v_c := hC2
      _ ≤ (ε_close * 1) * v_c := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right hEps hvcPos.le
      _ ≤ ε_close * max 1 (1 / ρ_uc) * v_c := by
          apply mul_le_mul_of_nonneg_right _ hvcPos.le
          exact mul_le_mul_of_nonneg_left hOneLe hε0

/-- **Two-Regime Genuine Pendant Bound for Two-Open-Vertex Hyperedge (`pendant_open_two_regime_bound`, Theorem 8.3(1)(d))**:
    When `U_ℓ` has two open vertices `u_ℓ, z_ℓ ∈ O(U_ℓ)` (`{ζ, γ} = {u_ℓ, z_ℓ}`), Theorem 3.9's
    recursive `Φ` is NOT invoked on `({y, x*}, {U_ℓ, E_del})`; instead we split by `r_∞(U_ℓ)` at `n^{0.20 ε₀}`:
    - **Regime A (`r_∞(U_ℓ) > n^{0.20 ε₀}`)**: `∑_{C_w} Y_i(x*; C_w, C_ζ, σ_ζ) ≤ Y_cnt` (`O(n ln n q̂_ζ)`)
      times Eq. (3.15) on `L_ℓ` (`≤ n_fl + c_hi * q_γ`, with `n_fl ≤ c_fl * q_γ`);
    - **Regime B (`n^{η₁} < r_∞(U_ℓ) ≤ n^{0.20 ε₀}`)**: `Z_i^{cone}(x*, L_ℓ) ≤ K_cone` (`⌈100 / η₁⌉`, Lemma 4.7)
      pinning `y_ζ = L(x*, w) ∩ L_ℓ` uniquely per `w`, summed with Lemma 4.5(iii) (`S_low`) over `r_∞(L_ℓ) ≤ n^{0.20 ε₀}`. -/
theorem pendant_open_two_regime_bound
    {C_hit Y_cnt n_fl c_fl c_hi q_γ K_cone S_low v_ℓ ε_open : ℝ}
    (hY0 : 0 ≤ Y_cnt) (hK0 : 0 ≤ K_cone) (hq0 : 0 ≤ q_γ) (hvℓPos : 0 < v_ℓ)
    (hSplit : C_hit ≤ Y_cnt * (n_fl + c_hi * q_γ) + K_cone * S_low)
    (hFl : n_fl ≤ c_fl * q_γ)
    (hBud : (Y_cnt * (c_fl + c_hi) * q_γ + K_cone * S_low) ≤ ε_open * v_ℓ) :
    C_hit ≤ ε_open * v_ℓ := by
  have h1 : Y_cnt * (n_fl + c_hi * q_γ) ≤ Y_cnt * ((c_fl + c_hi) * q_γ) := by
    apply mul_le_mul_of_nonneg_left _ hY0
    linarith
  have h2 : Y_cnt * ((c_fl + c_hi) * q_γ) = Y_cnt * (c_fl + c_hi) * q_γ := by ring
  have _ := hK0; have _ := hq0; have _ := hvℓPos
  linarith

/-- **Local Subchain Factorization for Pendant & Hyperedge-Hit Deletions (`local_subchain_pendant_stk_bound`, Theorem 8.3(1)(a),(d))**:
    Factors `T = T_{≤ ℓ-1} ∘ U_ℓ ∘ T_{> ℓ}` on `{i < I}` into `C_pre ≤ 2 * v_pre`, the local 1-step
    bound `C_hit ≤ ε_hit * max 1 (1 / ρ_u) * v_ℓ` on `U_ℓ` (using `Φ ≡ 1` when `u_ℓ ∈ S, ζ = z_ℓ ∈ O`
    and `pendant_open_two_regime_bound` when `u_ℓ, z_ℓ ∈ O`), and `C_suf ≤ 2 * v_suf` (or `U_aux ∈ E_con^+`),
    giving `C_pre * C_hit * C_suf ≤ 4 * ε_hit * max 1 (1 / ρ_u) * v_ref`. -/
theorem local_subchain_pendant_stk_bound
    {C_pre C_hit C_suf v_pre v_ℓ v_suf v_ref ρ_u n_pre c_mid v_min1 c_regA c_regB ε_hit : ℝ}
    (isPlacedU : Bool)
    (hPre0 : 0 ≤ C_pre) (hHit0 : 0 ≤ C_hit) (hSuf0 : 0 ≤ C_suf)
    (hvPre0 : 0 ≤ v_pre) (hvℓPos : 0 < v_ℓ) (hvSuf0 : 0 ≤ v_suf)
    (hρPos : 0 < ρ_u) (hnpre0 : 0 ≤ n_pre) (hcmid0 : 0 ≤ c_mid)
    (hvmin1Pos : 0 < v_min1) (hε0 : 0 ≤ ε_hit)
    (hPre : C_pre ≤ 2 * v_pre)
    (hSuf : C_suf ≤ 2 * v_suf)
    (hPlaced : isPlacedU = true →
      C_hit ≤ n_pre + c_mid * (v_ℓ / ρ_u) ∧
      v_min1 * ρ_u ≤ v_ℓ ∧
      n_pre / v_min1 + c_mid ≤ ε_hit)
    (hOpen : isPlacedU = false →
      C_hit ≤ (c_regA + c_regB) * v_ℓ ∧
      c_regA + c_regB ≤ ε_hit)
    (hProd : v_pre * v_ℓ * v_suf = v_ref) :
    C_pre * C_hit * C_suf ≤ 4 * ε_hit * max 1 (1 / ρ_u) * v_ref := by
  have _ := hvPre0; have _ := hvSuf0; have _ := hnpre0; have _ := hcmid0
  have hHitLe : C_hit ≤ ε_hit * max 1 (1 / ρ_u) * v_ℓ := by
    have hInvLe : 1 / ρ_u ≤ max 1 (1 / ρ_u) := le_max_right _ _
    have hOneLe : (1 : ℝ) ≤ max 1 (1 / ρ_u) := le_max_left _ _
    cases isPlacedU
    · rcases hOpen rfl with ⟨hCH, hEps⟩
      calc C_hit ≤ (c_regA + c_regB) * v_ℓ := hCH
        _ ≤ (ε_hit * 1) * v_ℓ := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right hEps hvℓPos.le
        _ ≤ ε_hit * max 1 (1 / ρ_u) * v_ℓ := by
            apply mul_le_mul_of_nonneg_right _ hvℓPos.le
            exact mul_le_mul_of_nonneg_left hOneLe hε0
    · rcases hPlaced rfl with ⟨hCH, hVm1, hEps⟩
      have hVmDiv : v_min1 ≤ v_ℓ / ρ_u := by
        have := div_le_div_of_nonneg_right hVm1 hρPos.le
        rwa [mul_div_cancel_right₀ v_min1 hρPos.ne'] at this
      have h1Le : 1 ≤ (v_ℓ / ρ_u) / v_min1 := (le_div_iff₀ hvmin1Pos).mpr (by linarith)
      have hNpre : n_pre ≤ (n_pre / v_min1) * (v_ℓ / ρ_u) := by
        calc n_pre = n_pre * 1 := (mul_one _).symm
          _ ≤ n_pre * ((v_ℓ / ρ_u) / v_min1) := mul_le_mul_of_nonneg_left h1Le hnpre0
          _ = (n_pre / v_min1) * (v_ℓ / ρ_u) := by ring
      calc C_hit ≤ (n_pre / v_min1 + c_mid) * (v_ℓ / ρ_u) := by linarith
        _ = (n_pre / v_min1 + c_mid) * (1 / ρ_u) * v_ℓ := by ring
        _ ≤ ε_hit * (1 / ρ_u) * v_ℓ := by
            apply mul_le_mul_of_nonneg_right _ hvℓPos.le
            exact mul_le_mul_of_nonneg_right hEps (by positivity)
        _ ≤ ε_hit * max 1 (1 / ρ_u) * v_ℓ := by
            apply mul_le_mul_of_nonneg_right _ hvℓPos.le
            exact mul_le_mul_of_nonneg_left hInvLe hε0
  have h12 : C_pre * C_hit ≤ (2 * v_pre) * (ε_hit * max 1 (1 / ρ_u) * v_ℓ) :=
    mul_le_mul hPre hHitLe hHit0 (by positivity)
  calc C_pre * C_hit * C_suf
      ≤ ((2 * v_pre) * (ε_hit * max 1 (1 / ρ_u) * v_ℓ)) * (2 * v_suf) :=
        mul_le_mul h12 hSuf hSuf0 (by positivity)
    _ = 4 * ε_hit * max 1 (1 / ρ_u) * (v_pre * v_ℓ * v_suf) := by ring
    _ = 4 * ε_hit * max 1 (1 / ρ_u) * v_ref := by rw [hProd]

/-- **One-Sided Upper-Barrier Freedman Concentration via Pairwise Deletion Variance (`upper_barrier_freedman_of_pairwise_del`)**:
    For every auxiliary upper-envelope variable `U ∈ E_con^+`, `Z_U^+(i)` has step increment
    `Z (j + 1) ω - Z j ω = Δup j ω - Δdel j ω` where `0 ≤ Δdel j ω` (deletions only move `Z_U^+` downward!)
    and `Δup j ω ≤ B` (only creations/promotions contribute to the upward cap `B`), while predictable
    quadratic variation satisfies `quadVar ≤ 2 * (ν_up + ν_pair)` (`(a - b)² ≤ 2 a² + 2 b²`), proving the
    Freedman tail `exp(-lam² / (2 * (2 * (ν_up + ν_pair) + lam * B / 3)))` without any worst-case downward
    deletion jump cap! -/
theorem upper_barrier_freedman_of_pairwise_del {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (N : ℕ)
    (Z Δup Δdel : ℕ → Ω → ℝ)
    {B ν_up ν_pair lam : ℝ}
    (hZ0 : ∀ ω, Z 0 ω = 0)
    (hAdapt : ∀ k ≤ N, IsMeasurable ℱ k (Z k))
    (hBpos : 0 < B) (hνPos : 0 < 2 * (ν_up + ν_pair)) (hLamPos : 0 < lam)
    (hDecomp : ∀ j < N, ∀ ω, Z (j + 1) ω - Z j ω = Δup j ω - Δdel j ω)
    (hDelNN : ∀ j < N, ∀ ω, 0 ≤ Δdel j ω)
    (hUpCap : ∀ j < N, ∀ ω, Δup j ω ≤ B)
    (hSuper : ∀ j < N, ∀ ω, μ.condExp ℱ j (fun ω' => Z (j + 1) ω' - Z j ω') ω ≤ 0) :
    μ.probOf (fun ω => ∃ k ≤ N,
        lam ≤ Z k ω ∧
        (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Δup j ω') ^ 2) ω ≤ ν_up) ∧
        (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Δdel j ω') ^ 2) ω ≤ ν_pair)) ≤
      Real.exp (-(lam ^ 2 / (2 * (2 * (ν_up + ν_pair) + lam * B / 3)))) := by
  have hCap : ∀ j < N, ∀ ω, Z (j + 1) ω - Z j ω ≤ B := by
    intro j hj ω
    rw [hDecomp j hj ω]
    linarith [hDelNN j hj ω, hUpCap j hj ω]
  have hSub : μ.probOf (fun ω => ∃ k ≤ N,
        lam ≤ Z k ω ∧
        (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Δup j ω') ^ 2) ω ≤ ν_up) ∧
        (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Δdel j ω') ^ 2) ω ≤ ν_pair)) ≤
      μ.probOf (fun ω => ∃ k ≤ N,
        lam ≤ Z k ω ∧ quadVar μ ℱ Z k ω ≤ 2 * (ν_up + ν_pair)) := by
    apply μ.probOf_mono
    intro ω ⟨k, hkN, hLam, hSumUp, hSumDel⟩
    refine ⟨k, hkN, hLam, ?_⟩
    have hStepSq : ∀ j ∈ Finset.range k,
        μ.condExp ℱ j (fun ω' => (Z (j + 1) ω' - Z j ω') ^ 2) ω ≤
        2 * μ.condExp ℱ j (fun ω' => (Δup j ω') ^ 2) ω +
        2 * μ.condExp ℱ j (fun ω' => (Δdel j ω') ^ 2) ω := by
      intro j hj
      have hjLt : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hkN
      have hPt : ∀ ω', (Z (j + 1) ω' - Z j ω') ^ 2 ≤ 2 * (Δup j ω') ^ 2 + 2 * (Δdel j ω') ^ 2 := by
        intro ω'
        rw [hDecomp j hjLt ω']
        nlinarith [sq_nonneg (Δup j ω' + Δdel j ω')]
      calc μ.condExp ℱ j (fun ω' => (Z (j + 1) ω' - Z j ω') ^ 2) ω
          ≤ μ.condExp ℱ j (fun ω' => 2 * (Δup j ω') ^ 2 + 2 * (Δdel j ω') ^ 2) ω :=
            μ.condExp_mono ℱ j hPt ω
        _ = 2 * μ.condExp ℱ j (fun ω' => (Δup j ω') ^ 2) ω +
            2 * μ.condExp ℱ j (fun ω' => (Δdel j ω') ^ 2) ω := by
            rw [μ.condExp_add, μ.condExp_const_mul, μ.condExp_const_mul]
    have hQuad : quadVar μ ℱ Z k ω ≤
        2 * (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Δup j ω') ^ 2) ω) +
        2 * (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Δdel j ω') ^ 2) ω) := by
      unfold quadVar
      calc ∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Z (j + 1) ω' - Z j ω') ^ 2) ω
          ≤ ∑ j ∈ Finset.range k, (2 * μ.condExp ℱ j (fun ω' => (Δup j ω') ^ 2) ω +
              2 * μ.condExp ℱ j (fun ω' => (Δdel j ω') ^ 2) ω) := Finset.sum_le_sum hStepSq
        _ = 2 * (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Δup j ω') ^ 2) ω) +
            2 * (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Δdel j ω') ^ 2) ω) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  exact le_trans hSub (μ.freedman_supermartingale ℱ N Z hZ0 hAdapt hBpos hCap hSuper hLamPos hνPos)

/-- **Cross-Embedding Parallel-Line / Same-Site Pair Factorization (`cross_embedding_parallel_line_pair_sum`, Theorem 8.3)**:
    Given any finite embedding set `U : Finset Emb`, open-slot evaluations `eval₁ eval₂ : Emb → Pt`,
    and fiber key `key : Pt → β` (`key = id` for same-site pairs `y₁ = y₂`, or `key = intercept d` for
    common parallel lines `{L_{d, ξ}}_ξ` partitioning `[0, n)²` in primitive direction `d`), if every
    single-embedding fiber satisfies `(U.filter (fun f => key (eval₁ f) = b)).card ≤ M_key`, then the
    double sum over ALL ordered embedding pairs `(f₁, f₂) ∈ U²` sharing a fiber is at most
    `M_key * U.card` (`ℓ^∞ · ℓ^1` across the disjoint fiber partition)! -/
theorem cross_embedding_parallel_line_pair_sum {Emb Pt β : Type*} [DecidableEq β]
    (U : Finset Emb) (eval₁ eval₂ : Emb → Pt) (key : Pt → β) {M_key : ℝ}
    (hFiber : ∀ b : β, ((U.filter (fun f => key (eval₁ f) = b)).card : ℝ) ≤ M_key) :
    (∑ f₁ ∈ U, ∑ f₂ ∈ U, if key (eval₁ f₁) = key (eval₂ f₂) then (1 : ℝ) else 0) ≤
      M_key * (U.card : ℝ) := by
  rw [Finset.sum_comm]
  have hInner : ∀ f₂ ∈ U,
      (∑ f₁ ∈ U, if key (eval₁ f₁) = key (eval₂ f₂) then (1 : ℝ) else 0) ≤ M_key := by
    intro f₂ _
    rw [← Finset.sum_filter]
    simpa using hFiber (key (eval₂ f₂))
  calc (∑ f₂ ∈ U, ∑ f₁ ∈ U, if key (eval₁ f₁) = key (eval₂ f₂) then (1 : ℝ) else 0)
      ≤ ∑ _f₂ ∈ U, M_key := Finset.sum_le_sum hInner
    _ = (U.card : ℝ) * M_key := by simp
    _ = M_key * (U.card : ℝ) := mul_comm _ _

/-- **Cross-Embedding Deletion Second-Moment Bound via Parallel-Line Partitions (`pairwise_del_second_moment_of_parallel_lines`, Theorem 8.3)**:
    Expands `∑_{ζ₁, ζ₂ ∈ O_slots} ∑_{f₁, f₂ ∈ U} pJoint (eval ζ₁ f₁) (eval ζ₂ f₂)` over ordered
    embedding pairs `(f₁, f₂) ∈ U²` and proves from genuine `Finset` sums that decomposing joint
    step-`i` deletion into same-site (`r_pt`), shared Band-1/Band-2 parallel-line closure (`r_dir d`
    along `intercept d`), and non-Band-1/2 pairs (`r_nonB2`) bounds the cross-embedding deletion
    second moment directly from single-embedding point/line caps (`M_pt`, `M_line`) and `U.card`! -/
theorem pairwise_del_second_moment_of_parallel_lines
    {Emb Slot Pt Dir : Type*} [DecidableEq Pt]
    (U : Finset Emb) (O_slots : Finset Slot) (eval : Slot → Emb → Pt)
    (dirs : Finset Dir) (intercept : Dir → Pt → ℤ)
    (pJoint : Pt → Pt → ℝ) (r_dir : Dir → ℝ)
    {r_pt r_nonB2 M_pt M_line : ℝ}
    (hrPt0 : 0 ≤ r_pt) (hrDir0 : ∀ d ∈ dirs, 0 ≤ r_dir d)
    (hJoint : ∀ y₁ y₂ : Pt,
      pJoint y₁ y₂ ≤
        (if y₁ = y₂ then r_pt else 0) +
        (∑ d ∈ dirs, if intercept d y₁ = intercept d y₂ then r_dir d else 0) +
        r_nonB2)
    (hPtCap : ∀ ζ ∈ O_slots, ∀ y : Pt, ((U.filter (fun f => eval ζ f = y)).card : ℝ) ≤ M_pt)
    (hLineCap : ∀ ζ ∈ O_slots, ∀ d ∈ dirs, ∀ ξ : ℤ,
      ((U.filter (fun f => intercept d (eval ζ f) = ξ)).card : ℝ) ≤ M_line) :
    (∑ ζ₁ ∈ O_slots, ∑ ζ₂ ∈ O_slots, ∑ f₁ ∈ U, ∑ f₂ ∈ U,
        pJoint (eval ζ₁ f₁) (eval ζ₂ f₂)) ≤
      (O_slots.card : ℝ) ^ 2 *
        (r_pt * M_pt * (U.card : ℝ) +
          (∑ d ∈ dirs, r_dir d) * M_line * (U.card : ℝ) +
          r_nonB2 * (U.card : ℝ) ^ 2) := by
  set B_pair : ℝ :=
    r_pt * M_pt * (U.card : ℝ) +
      (∑ d ∈ dirs, r_dir d) * M_line * (U.card : ℝ) +
      r_nonB2 * (U.card : ℝ) ^ 2
  have hPerSlots : ∀ ζ₁ ∈ O_slots, ∀ ζ₂ ∈ O_slots,
      (∑ f₁ ∈ U, ∑ f₂ ∈ U, pJoint (eval ζ₁ f₁) (eval ζ₂ f₂)) ≤ B_pair := by
    intro ζ₁ hζ₁ ζ₂ _
    have hStep1 :
        (∑ f₁ ∈ U, ∑ f₂ ∈ U, pJoint (eval ζ₁ f₁) (eval ζ₂ f₂)) ≤
        (∑ f₁ ∈ U, ∑ f₂ ∈ U, if eval ζ₁ f₁ = eval ζ₂ f₂ then r_pt else 0) +
        (∑ f₁ ∈ U, ∑ f₂ ∈ U, ∑ d ∈ dirs,
          if intercept d (eval ζ₁ f₁) = intercept d (eval ζ₂ f₂) then r_dir d else 0) +
        (∑ _f₁ ∈ U, ∑ _f₂ ∈ U, r_nonB2) := by
      have hIn : ∀ f₁ ∈ U,
          (∑ f₂ ∈ U, pJoint (eval ζ₁ f₁) (eval ζ₂ f₂)) ≤
          (∑ f₂ ∈ U, if eval ζ₁ f₁ = eval ζ₂ f₂ then r_pt else 0) +
          (∑ f₂ ∈ U, ∑ d ∈ dirs,
            if intercept d (eval ζ₁ f₁) = intercept d (eval ζ₂ f₂) then r_dir d else 0) +
          (∑ _f₂ ∈ U, r_nonB2) := by
        intro f₁ _
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun f₂ _ => hJoint _ _
      calc (∑ f₁ ∈ U, ∑ f₂ ∈ U, pJoint (eval ζ₁ f₁) (eval ζ₂ f₂))
          ≤ ∑ f₁ ∈ U, ((∑ f₂ ∈ U, if eval ζ₁ f₁ = eval ζ₂ f₂ then r_pt else 0) +
              (∑ f₂ ∈ U, ∑ d ∈ dirs,
                if intercept d (eval ζ₁ f₁) = intercept d (eval ζ₂ f₂) then r_dir d else 0) +
              (∑ _f₂ ∈ U, r_nonB2)) := Finset.sum_le_sum hIn
        _ = _ := by simp only [Finset.sum_add_distrib]
    have hDiag :
        (∑ f₁ ∈ U, ∑ f₂ ∈ U, if eval ζ₁ f₁ = eval ζ₂ f₂ then r_pt else 0) ≤
        r_pt * M_pt * (U.card : ℝ) := by
      have hRw : (∑ f₁ ∈ U, ∑ f₂ ∈ U, if eval ζ₁ f₁ = eval ζ₂ f₂ then r_pt else 0) =
          r_pt * (∑ f₁ ∈ U, ∑ f₂ ∈ U, if eval ζ₁ f₁ = eval ζ₂ f₂ then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f₂ _ => ?_
        split_ifs <;> ring
      rw [hRw, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (cross_embedding_parallel_line_pair_sum U (eval ζ₁) (eval ζ₂) id (hPtCap ζ₁ hζ₁)) hrPt0
    have hLines :
        (∑ f₁ ∈ U, ∑ f₂ ∈ U, ∑ d ∈ dirs,
          if intercept d (eval ζ₁ f₁) = intercept d (eval ζ₂ f₂) then r_dir d else 0) ≤
        (∑ d ∈ dirs, r_dir d) * M_line * (U.card : ℝ) := by
      have hSwap :
          (∑ f₁ ∈ U, ∑ f₂ ∈ U, ∑ d ∈ dirs,
            if intercept d (eval ζ₁ f₁) = intercept d (eval ζ₂ f₂) then r_dir d else 0) =
          ∑ d ∈ dirs, r_dir d *
            (∑ f₁ ∈ U, ∑ f₂ ∈ U,
              if intercept d (eval ζ₁ f₁) = intercept d (eval ζ₂ f₂) then (1 : ℝ) else 0) := by
        trans (∑ f₁ ∈ U, ∑ d ∈ dirs, ∑ f₂ ∈ U,
          if intercept d (eval ζ₁ f₁) = intercept d (eval ζ₂ f₂) then r_dir d else 0)
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f₂ _ => ?_
          split_ifs <;> ring
      rw [hSwap]
      calc (∑ d ∈ dirs, r_dir d *
              (∑ f₁ ∈ U, ∑ f₂ ∈ U,
                if intercept d (eval ζ₁ f₁) = intercept d (eval ζ₂ f₂) then (1 : ℝ) else 0))
          ≤ ∑ d ∈ dirs, r_dir d * (M_line * (U.card : ℝ)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            exact mul_le_mul_of_nonneg_left
              (cross_embedding_parallel_line_pair_sum U (eval ζ₁) (eval ζ₂) (intercept d)
                (hLineCap ζ₁ hζ₁ d hd)) (hrDir0 d hd)
        _ = (∑ d ∈ dirs, r_dir d) * (M_line * (U.card : ℝ)) := (Finset.sum_mul ..).symm
        _ = (∑ d ∈ dirs, r_dir d) * M_line * (U.card : ℝ) := by ring
    have hNonB2 : (∑ _f₁ ∈ U, ∑ _f₂ ∈ U, r_nonB2) = r_nonB2 * (U.card : ℝ) ^ 2 := by
      simp [sq, mul_comm, mul_left_comm]
    dsimp only [B_pair]
    linarith
  calc (∑ ζ₁ ∈ O_slots, ∑ ζ₂ ∈ O_slots, ∑ f₁ ∈ U, ∑ f₂ ∈ U,
          pJoint (eval ζ₁ f₁) (eval ζ₂ f₂))
      ≤ ∑ _ζ₁ ∈ O_slots, ∑ _ζ₂ ∈ O_slots, B_pair :=
        Finset.sum_le_sum fun ζ₁ hζ₁ => Finset.sum_le_sum fun ζ₂ hζ₂ => hPerSlots ζ₁ hζ₁ ζ₂ hζ₂
    _ = (O_slots.card : ℝ) ^ 2 * B_pair := by simp [sq, mul_assoc]

/-- **Full Three-Term Upper-Barrier Freedman Bound (`upper_barrier_freedman_full_decomp`, Theorem 8.3)**:
    For every auxiliary upper-envelope variable `U ∈ E_con^+`, decomposing the step increment on
    `{i + 1 < J_U}` as `Z (j + 1) ω - Z j ω = Δin j ω - Δcomp j ω - Δout j ω` where:
    - `Δin j ω ≤ B_in` counts step-`j` creations and Band-1 promotions entering `U`,
    - `|Δcomp j ω| ≤ B_comp` bounds the random tracking-and-barrier increment `Δ_j T U + Δ_j(δ_U v_ref)`
      (containing the random open counts `Q_j^{(σ_x)}(D_x)`), and
    - `0 ≤ Δout j ω` counts all embeddings exiting `U` (both via site deletion `f(ζ) ∉ V_{j+1}` AND via
      Band-1 `0 → 1` promotions on `σ_{ζ, d} = 0`),
    yields one-sided upward jump cap `B_in + B_comp` and predictable quadratic variation
    `quadVar ≤ 3 * (ν_in + ν_comp + ν_out)` via `(a - b - c)² ≤ 3 a² + 3 b² + 3 c²`. -/
theorem upper_barrier_freedman_full_decomp {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (N : ℕ)
    (Z Δin Δcomp Δout : ℕ → Ω → ℝ)
    {B_in B_comp ν_in ν_comp ν_out lam : ℝ}
    (hZ0 : ∀ ω, Z 0 ω = 0)
    (hAdapt : ∀ k ≤ N, IsMeasurable ℱ k (Z k))
    (hBpos : 0 < B_in + B_comp) (hνPos : 0 < 3 * (ν_in + ν_comp + ν_out)) (hLamPos : 0 < lam)
    (hDecomp : ∀ j < N, ∀ ω, Z (j + 1) ω - Z j ω = Δin j ω - Δcomp j ω - Δout j ω)
    (hOutNN : ∀ j < N, ∀ ω, 0 ≤ Δout j ω)
    (hInCap : ∀ j < N, ∀ ω, Δin j ω ≤ B_in)
    (hCompCap : ∀ j < N, ∀ ω, |Δcomp j ω| ≤ B_comp)
    (hSuper : ∀ j < N, ∀ ω, μ.condExp ℱ j (fun ω' => Z (j + 1) ω' - Z j ω') ω ≤ 0) :
    μ.probOf (fun ω => ∃ k ≤ N,
        lam ≤ Z k ω ∧
        (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Δin j ω') ^ 2) ω ≤ ν_in) ∧
        (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Δcomp j ω') ^ 2) ω ≤ ν_comp) ∧
        (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Δout j ω') ^ 2) ω ≤ ν_out)) ≤
      Real.exp (-(lam ^ 2 / (2 * (3 * (ν_in + ν_comp + ν_out) + lam * (B_in + B_comp) / 3)))) := by
  have hCap : ∀ j < N, ∀ ω, Z (j + 1) ω - Z j ω ≤ B_in + B_comp := by
    intro j hj ω
    rw [hDecomp j hj ω]
    have hNegComp : -B_comp ≤ Δcomp j ω := (abs_le.mp (hCompCap j hj ω)).1
    linarith [hOutNN j hj ω, hInCap j hj ω]
  have hSub : μ.probOf (fun ω => ∃ k ≤ N,
        lam ≤ Z k ω ∧
        (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Δin j ω') ^ 2) ω ≤ ν_in) ∧
        (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Δcomp j ω') ^ 2) ω ≤ ν_comp) ∧
        (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Δout j ω') ^ 2) ω ≤ ν_out)) ≤
      μ.probOf (fun ω => ∃ k ≤ N,
        lam ≤ Z k ω ∧ quadVar μ ℱ Z k ω ≤ 3 * (ν_in + ν_comp + ν_out)) := by
    apply μ.probOf_mono
    intro ω ⟨k, hkN, hLam, hSumIn, hSumComp, hSumOut⟩
    refine ⟨k, hkN, hLam, ?_⟩
    have hStepSq : ∀ j ∈ Finset.range k,
        μ.condExp ℱ j (fun ω' => (Z (j + 1) ω' - Z j ω') ^ 2) ω ≤
        3 * μ.condExp ℱ j (fun ω' => (Δin j ω') ^ 2) ω +
        3 * μ.condExp ℱ j (fun ω' => (Δcomp j ω') ^ 2) ω +
        3 * μ.condExp ℱ j (fun ω' => (Δout j ω') ^ 2) ω := by
      intro j hj
      have hjLt : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hkN
      have hPt : ∀ ω', (Z (j + 1) ω' - Z j ω') ^ 2 ≤
          3 * (Δin j ω') ^ 2 + 3 * (Δcomp j ω') ^ 2 + 3 * (Δout j ω') ^ 2 := by
        intro ω'
        rw [hDecomp j hjLt ω']
        nlinarith [sq_nonneg (Δin j ω' + Δcomp j ω'), sq_nonneg (Δin j ω' + Δout j ω'),
          sq_nonneg (Δcomp j ω' - Δout j ω')]
      calc μ.condExp ℱ j (fun ω' => (Z (j + 1) ω' - Z j ω') ^ 2) ω
          ≤ μ.condExp ℱ j (fun ω' =>
              3 * (Δin j ω') ^ 2 + 3 * (Δcomp j ω') ^ 2 + 3 * (Δout j ω') ^ 2) ω :=
            μ.condExp_mono ℱ j hPt ω
        _ = 3 * μ.condExp ℱ j (fun ω' => (Δin j ω') ^ 2) ω +
            3 * μ.condExp ℱ j (fun ω' => (Δcomp j ω') ^ 2) ω +
            3 * μ.condExp ℱ j (fun ω' => (Δout j ω') ^ 2) ω := by
            rw [μ.condExp_add, μ.condExp_add, μ.condExp_const_mul, μ.condExp_const_mul,
              μ.condExp_const_mul]
    have hQuad : quadVar μ ℱ Z k ω ≤
        3 * (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Δin j ω') ^ 2) ω) +
        3 * (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Δcomp j ω') ^ 2) ω) +
        3 * (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Δout j ω') ^ 2) ω) := by
      unfold quadVar
      calc ∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (Z (j + 1) ω' - Z j ω') ^ 2) ω
          ≤ ∑ j ∈ Finset.range k,
              (3 * μ.condExp ℱ j (fun ω' => (Δin j ω') ^ 2) ω +
               3 * μ.condExp ℱ j (fun ω' => (Δcomp j ω') ^ 2) ω +
               3 * μ.condExp ℱ j (fun ω' => (Δout j ω') ^ 2) ω) := Finset.sum_le_sum hStepSq
        _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  exact le_trans hSub (μ.freedman_supermartingale ℱ N Z hZ0 hAdapt hBpos hCap hSuper hLamPos hνPos)

end NoThreeInLine.Closure
