import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Process.Params
import NoThreeInLine.DEM.Trend
import NoThreeInLine.Closure.Boundedness
import NoThreeInLine.Closure.FrozenCoupling
import NoThreeInLine.Closure.ConcreteExtTail

/-!
# Concrete `I_con` (Frozen Coupling & `E_con^+`), `I_stk` (Stacking & Character Energy), and Four-Tail Main Assembly

Completes the concrete probabilistic tail architecture on
`markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` (ZERO `sorry`, ZERO `native_decide`,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Exact Four-Rule Stopping-Time Equivalence & Prefix-Fiber Conditional Probability Space**:
   - `or4FailureRule` and `prefixStop_or4_eq_globalStop`: proves that the union of four prefix-adapted
     failure rules `(rExt, rGlo, rCon, rStk)` yields `globalStop` verbatim with strictly adapted `{j < I} ∈ ℱ_j`;
   - `condPrefixProbSpace` and `probOf_prefGood_and_bad_le_of_cond`: exact finite-horizon Law of Total
     Probability over `ℱ_{k₀}`-fibers on `markovPathSpace`, hosting Theorem 8.5's frozen-window coupling!
2. **Concrete Stopped Three-Term Upper-Barrier Freedman Tail (`E_con^+`, Theorem 8.3)**:
   - `stopped_upperBarrier_freedman_family` and `concretePaperSpecFull_upperBarrier_firstFailure_tail`:
     lifts `Boundedness.upper_barrier_freedman_full_decomp` to a stopped family on `concretePaperSpecFull`
     without requiring any worst-case downward deletion jump cap (`Δout ≥ 0` enters only via `ν_out`).
3. **Concrete `I_stk` Stacking & `2^D`-State Character-Energy First-Failure Tails (Theorems 7.1 & 8.2)**:
   - `concretePaperSpecFull_stk_firstFailure_tail`: wires `DEM.trend_stk_nonpos`,
     `Boundedness.freedman_ratio_ensemble_mechanisms`, and `ConcreteStoppingRules.stopped_freedman_firstFailure_bound`
     directly onto `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`;
   - `concretePaperSpecFull_charEnergy_firstFailure_tail`: wires `DEM.char_energy_drift_nonpos` and
     `Boundedness.freedman_ratio_char_energy` onto `concretePaperSpecFull`.
4. **Concrete `I_con` Frozen-Window Rejection-Sampling & Post-Activation First-Failure Tail (Theorem 8.5)**:
   - `concretePaperSpecFull_frozenWindow_tail`: invokes `FrozenCoupling.frozen_coupling_independent_split_prob`
     on every good `ℱ_{k₀}`-fiber `condPrefixProbSpace` and integrates via Law of Total Probability;
   - `concretePaperSpecFull_con_complete_tail`: combines frozen-window activation (`rConWin`), auxiliary
     upper-envelope (`rConUp` / `E_con^+`), and post-activation tracking (`rConPost` via `DEM.trend_glo_con_nonpos`)
     into a single concrete first-failure bound for `I_con`.
5. **Concrete Four-Tail Main Assembly (`concretePaperSpecFull_thm14_prob_one`, `concretePaperSpecFull_paperMainTarget`)**:
   - Eliminates `hNoAbort`, `hGloCoversEmpty`, `ruleGloOpenLower concreteEmptyThresh`, `ruleGloBand1Slack`,
     and `ruleGloTargetLeOne` via `concretePaperSpec_prob_abort_le_four_tails` +
     `prefixStop_glo_core_rules_redundant_of_tracking`, deriving BOTH Theorem 1.4 (`1 - o(1)` completion
     probability) AND verbatim `PaperMainTarget` (`150003 * n ≤ 100000 * S.card`) directly from the
     four concrete first-failure tails on `concretePaperSpecFull`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process NoThreeInLine.Prob
open NoThreeInLine.Prob.FinProbSpace NoThreeInLine.DEM

/-! ### 1. Four-Rule Global Stopping-Time Identity & `ℱ_{k₀}`-Fiber Conditional Space -/

/-- Union of four prefix-adapted failure rules `(rExt, rGlo, rCon, rStk)`. -/
def or4FailureRule {S : Type*} {N : ℕ}
    (rExt rGlo rCon rStk : FailureRule S N) : FailureRule S N :=
  orFailureRule rExt (orFailureRule rGlo (orFailureRule rCon rStk))

/-- Exact identity `prefixStop (or4FailureRule rExt rGlo rCon rStk) = globalStop ...`! -/
theorem prefixStop_or4_eq_globalStop {S : Type*} {N : ℕ}
    (rExt rGlo rCon rStk : FailureRule S N) (ω : Fin (N + 1) → S) :
    prefixStop (or4FailureRule rExt rGlo rCon rStk) ω =
      globalStop (prefixStop rExt) (prefixStop rGlo) (prefixStop rCon) (prefixStop rStk) ω := by
  unfold or4FailureRule globalStop
  rw [prefixStop_orFailureRule, prefixStop_orFailureRule, prefixStop_orFailureRule]

/-- Adaptedness helper: for any `FailureRule`, `decide (j < prefixStop r ω)` is `ℱ_j`-measurable! -/
lemma prefixStop_gt_isMeasurable {S : Type*} {N j : ℕ} (hj : j ≤ N) (r : FailureRule S N) :
    IsMeasurable (pathFiltration S N) j (fun ω => decide (j < prefixStop r ω)) := by
  intro ω₁ ω₂ hEq
  have hLe := prefixStop_le_isMeasurable hj r ω₁ ω₂ hEq
  have hIff : prefixStop r ω₁ ≤ j ↔ prefixStop r ω₂ ≤ j := decide_eq_decide.mp hLe
  dsimp only
  simp only [decide_eq_decide]
  omega

/-- Every trajectory prefix functional `f (pathPrefix ω k)` at `k ≤ N` is `ℱ_k`-measurable. -/
lemma prefixEval_isMeasurable {S α : Type*} {N k : ℕ} (hk : k ≤ N)
    (f : (Fin (k + 1) → S) → α) :
    IsMeasurable (pathFiltration S N) k (fun ω => f (pathPrefix ω ⟨k, Nat.lt_succ_of_le hk⟩)) := by
  intro ω₁ ω₂ hEq
  dsimp only
  have hPref : pathPrefix ω₁ ⟨k, Nat.lt_succ_of_le hk⟩ = pathPrefix ω₂ ⟨k, Nat.lt_succ_of_le hk⟩ :=
    pathPrefix_eq_of_agree le_rfl fun i hi =>
      agree_of_pathFiltration_eq hk hEq i (Fin.le_iff_val_le_val.mp hi)
  rw [hPref]

/-- The `ℱ_{k₀}`-fiber of trajectories sharing prefix `pref₀ : Fin (k₀.1 + 1) → S`. -/
noncomputable def prefixFiber {S : Type*} [Fintype S] {N : ℕ}
    (k₀ : Fin (N + 1)) (pref₀ : Fin (k₀.1 + 1) → S) : Finset (Fin (N + 1) → S) :=
  Finset.univ.filter fun ω => pathPrefix ω k₀ = pref₀

/-- Probability mass of the `ℱ_{k₀}`-fiber `pref₀` under `μ`. -/
noncomputable def prefixFiberProb {S : Type*} [Fintype S] {N : ℕ}
    (μ : FinProbSpace (Fin (N + 1) → S))
    (k₀ : Fin (N + 1)) (pref₀ : Fin (k₀.1 + 1) → S) : ℝ :=
  ∑ ω ∈ prefixFiber k₀ pref₀, μ.prob ω

lemma prefixFiberProb_nonneg {S : Type*} [Fintype S] {N : ℕ}
    (μ : FinProbSpace (Fin (N + 1) → S))
    (k₀ : Fin (N + 1)) (pref₀ : Fin (k₀.1 + 1) → S) :
    0 ≤ prefixFiberProb μ k₀ pref₀ :=
  Finset.sum_nonneg fun ω _ => μ.prob_nonneg ω

/-- Conditional finite probability space `μ(· | pathPrefix ω k₀ = pref₀)` on any positive-probability
    `ℱ_{k₀}`-fiber (hosting Theorem 8.5's frozen-window coupling at freezing step `k₀`)! -/
noncomputable def condPrefixProbSpace {S : Type*} [Fintype S] {N : ℕ}
    (μ : FinProbSpace (Fin (N + 1) → S))
    (k₀ : Fin (N + 1)) (pref₀ : Fin (k₀.1 + 1) → S)
    (hPos : 0 < prefixFiberProb μ k₀ pref₀) :
    FinProbSpace (Fin (N + 1) → S) where
  prob ω := if pathPrefix ω k₀ = pref₀ then μ.prob ω / prefixFiberProb μ k₀ pref₀ else 0
  prob_nonneg ω := by
    split_ifs
    · exact div_nonneg (μ.prob_nonneg ω) hPos.le
    · exact le_rfl
  sum_prob := by
    have hFilt : (∑ ω : Fin (N + 1) → S,
        if pathPrefix ω k₀ = pref₀ then μ.prob ω / prefixFiberProb μ k₀ pref₀ else 0) =
        ∑ ω ∈ prefixFiber k₀ pref₀, μ.prob ω / prefixFiberProb μ k₀ pref₀ := by
      unfold prefixFiber
      rw [← Finset.sum_filter]
    rw [hFilt, ← Finset.sum_div]
    exact div_self hPos.ne'

/-- **Exact Law of Total Probability over `ℱ_{k₀}`-Fibers (`probOf_prefGood_and_bad_le_of_cond`)**:
    If for EVERY prefix `pref₀` satisfying `GoodPref pref₀` with `0 < prefixFiberProb μ k₀ pref₀`,
    the conditional probability of `Bad` given `pathPrefix ω k₀ = pref₀` is `≤ B` (`0 ≤ B`), then
    unconditionally `μ.probOf (fun ω => GoodPref (pathPrefix ω k₀) ∧ Bad ω) ≤ B`! -/
theorem probOf_prefGood_and_bad_le_of_cond {S : Type*} [Fintype S] {N : ℕ}
    (μ : FinProbSpace (Fin (N + 1) → S))
    (k₀ : Fin (N + 1))
    (GoodPref : (Fin (k₀.1 + 1) → S) → Prop)
    (Bad : (Fin (N + 1) → S) → Prop)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hCond : ∀ (pref₀ : Fin (k₀.1 + 1) → S), GoodPref pref₀ →
      ∀ (hPos : 0 < prefixFiberProb μ k₀ pref₀),
        (condPrefixProbSpace μ k₀ pref₀ hPos).probOf Bad ≤ B) :
    μ.probOf (fun ω => GoodPref (pathPrefix ω k₀) ∧ Bad ω) ≤ B := by
  unfold FinProbSpace.probOf
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin (N + 1) → S)))
      (t := (Finset.univ : Finset (Fin (k₀.1 + 1) → S))) (g := fun ω => pathPrefix ω k₀)
      (fun _ _ => Finset.mem_univ _)]
  have hPerFiber : ∀ pref₀ ∈ (Finset.univ : Finset (Fin (k₀.1 + 1) → S)),
      (∑ ω ∈ Finset.univ.filter (fun ω => pathPrefix ω k₀ = pref₀),
        if GoodPref (pathPrefix ω k₀) ∧ Bad ω then μ.prob ω else 0) ≤
      prefixFiberProb μ k₀ pref₀ * B := by
    intro pref₀ _
    by_cases hG : GoodPref pref₀
    · by_cases hPos : 0 < prefixFiberProb μ k₀ pref₀
      · have hEqCond :
            (∑ ω ∈ Finset.univ.filter (fun ω => pathPrefix ω k₀ = pref₀),
              if GoodPref (pathPrefix ω k₀) ∧ Bad ω then μ.prob ω else 0) =
            prefixFiberProb μ k₀ pref₀ * (condPrefixProbSpace μ k₀ pref₀ hPos).probOf Bad := by
          unfold FinProbSpace.probOf condPrefixProbSpace
          dsimp only
          rw [Finset.mul_sum]
          have hFilt :
              (∑ ω : Fin (N + 1) → S,
                prefixFiberProb μ k₀ pref₀ *
                  (if Bad ω then if pathPrefix ω k₀ = pref₀ then μ.prob ω / prefixFiberProb μ k₀ pref₀ else 0 else 0)) =
              ∑ ω ∈ Finset.univ.filter (fun ω => pathPrefix ω k₀ = pref₀),
                prefixFiberProb μ k₀ pref₀ *
                  (if Bad ω then μ.prob ω / prefixFiberProb μ k₀ pref₀ else 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases hP : pathPrefix ω k₀ = pref₀
            · rw [if_pos hP, if_pos hP]
            · rw [if_neg hP, if_neg hP]; split_ifs <;> ring
          rw [hFilt]
          refine Finset.sum_congr rfl fun ω hω => ?_
          have hP : pathPrefix ω k₀ = pref₀ := (Finset.mem_filter.mp hω).2
          by_cases hBad : Bad ω
          · have hBoth : GoodPref (pathPrefix ω k₀) ∧ Bad ω := ⟨hP ▸ hG, hBad⟩
            rw [if_pos hBoth, if_pos hBad, mul_div_cancel₀ _ hPos.ne']
          · have hNot : ¬ (GoodPref (pathPrefix ω k₀) ∧ Bad ω) := fun h => hBad h.2
            rw [if_neg hNot, if_neg hBad, mul_zero]
        rw [hEqCond]
        exact mul_le_mul_of_nonneg_left (hCond pref₀ hG hPos) hPos.le
      · have hZero : prefixFiberProb μ k₀ pref₀ = 0 :=
          le_antisymm (not_lt.mp hPos) (prefixFiberProb_nonneg μ k₀ pref₀)
        have hEach0 : ∀ ω ∈ Finset.univ.filter (fun ω => pathPrefix ω k₀ = pref₀),
            (if GoodPref (pathPrefix ω k₀) ∧ Bad ω then μ.prob ω else 0) = 0 := by
          intro ω hω
          have hProb0 : μ.prob ω = 0 := by
            have hLe : μ.prob ω ≤ prefixFiberProb μ k₀ pref₀ :=
              Finset.single_le_sum (fun ω' _ => μ.prob_nonneg ω') hω
            linarith [μ.prob_nonneg ω]
          split_ifs
          · exact hProb0
          · rfl
        rw [Finset.sum_eq_zero hEach0, hZero, zero_mul]
    · have hEach0 : ∀ ω ∈ Finset.univ.filter (fun ω => pathPrefix ω k₀ = pref₀),
          (if GoodPref (pathPrefix ω k₀) ∧ Bad ω then μ.prob ω else 0) = 0 := by
        intro ω hω
        have hP : pathPrefix ω k₀ = pref₀ := (Finset.mem_filter.mp hω).2
        have hNot : ¬ (GoodPref (pathPrefix ω k₀) ∧ Bad ω) := fun h => hG (hP ▸ h.1)
        rw [if_neg hNot]
      rw [Finset.sum_eq_zero hEach0]
      exact mul_nonneg (prefixFiberProb_nonneg μ k₀ pref₀) hB0
  have hSumFiber : (∑ pref₀ : Fin (k₀.1 + 1) → S, prefixFiberProb μ k₀ pref₀) = 1 := by
    unfold prefixFiberProb prefixFiber
    rw [Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin (N + 1) → S)))
      (t := (Finset.univ : Finset (Fin (k₀.1 + 1) → S))) (g := fun ω => pathPrefix ω k₀)
      (fun _ _ => Finset.mem_univ _)]
    exact μ.sum_prob
  refine le_trans (Finset.sum_le_sum fun pref₀ hpref => ?_)
    (by rw [← Finset.sum_mul, hSumFiber, one_mul])
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) (hPerFiber pref₀ hpref)
  by_cases h : GoodPref (pathPrefix ω k₀) ∧ Bad ω
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

/-! ### 2. Concrete Stopped Three-Term Upper-Barrier Freedman Tail (`E_con^+`, Theorem 8.3) -/

/-- **Stopped Three-Term Upper-Barrier Freedman Family Bound (`stopped_upperBarrier_freedman_family`, Theorem 8.3)**:
    Lifts `Boundedness.upper_barrier_freedman_full_decomp` to a finite family stopped at an arbitrary
    adapted stopping time `I` (`{j < I} ∈ ℱ_j`), requiring the decomposition `ΔZ = Δin - Δcomp - Δout`
    (`Δout ≥ 0`, `Δin ≤ B_in`, `|Δcomp| ≤ B_comp`), negative drift, and predictable quadratic variation
    bounds `(ν_in, ν_comp, ν_out)` ONLY on `{j < I}`! -/
theorem stopped_upperBarrier_freedman_family {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (N : ℕ)
    (I : Ω → ℕ)
    (hIAdapt : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (j < I ω)))
    (Z Δin Δcomp Δout : ι → ℕ → Ω → ℝ)
    {B_in B_comp ν_in ν_comp ν_out lam R_F : ℝ}
    (hZ0 : ∀ r : ι, ∀ ω, Z r 0 ω = 0)
    (hAdapt : ∀ r : ι, ∀ k ≤ N, IsMeasurable ℱ k (Z r k))
    (hB_in0 : 0 ≤ B_in) (hB_comp0 : 0 ≤ B_comp)
    (hBpos : 0 < B_in + B_comp) (hνPos : 0 < 3 * (ν_in + ν_comp + ν_out)) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (3 * (ν_in + ν_comp + ν_out) + (B_in + B_comp) * lam / 3)) ≤ lam ^ 2)
    (hDecompGood : ∀ r : ι, ∀ j < N, ∀ ω, j < I ω →
      Z r (j + 1) ω - Z r j ω = Δin r j ω - Δcomp r j ω - Δout r j ω)
    (hOutNNGood : ∀ r : ι, ∀ j < N, ∀ ω, j < I ω → 0 ≤ Δout r j ω)
    (hInCapGood : ∀ r : ι, ∀ j < N, ∀ ω, j < I ω → Δin r j ω ≤ B_in)
    (hCompCapGood : ∀ r : ι, ∀ j < N, ∀ ω, j < I ω → |Δcomp r j ω| ≤ B_comp)
    (hSuperGood : ∀ r : ι, ∀ j < N, ∀ ω, j < I ω →
      μ.condExp ℱ j (fun ω' => Z r (j + 1) ω' - Z r j ω') ω ≤ 0)
    (hQuadInGood : ∀ r : ι, ∀ k ≤ N, ∀ ω, k ≤ I ω →
      (∑ j ∈ Finset.range k,
        if j < I ω then μ.condExp ℱ j (fun ω' => (Δin r j ω') ^ 2) ω else 0) ≤ ν_in)
    (hQuadCompGood : ∀ r : ι, ∀ k ≤ N, ∀ ω, k ≤ I ω →
      (∑ j ∈ Finset.range k,
        if j < I ω then μ.condExp ℱ j (fun ω' => (Δcomp r j ω') ^ 2) ω else 0) ≤ ν_comp)
    (hQuadOutGood : ∀ r : ι, ∀ k ≤ N, ∀ ω, k ≤ I ω →
      (∑ j ∈ Finset.range k,
        if j < I ω then μ.condExp ℱ j (fun ω' => (Δout r j ω') ^ 2) ω else 0) ≤ ν_out) :
    μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧ lam ≤ Z r k ω) ≤
      (Fintype.card ι : ℝ) * Real.exp (-R_F) := by
  have hIndMeas : ∀ j < N, IsMeasurable ℱ j (fun ω => if j < I ω then (1 : ℝ) else 0) := by
    intro j hj ω₁ ω₂ hEq
    have hIff : j < I ω₁ ↔ j < I ω₂ := decide_eq_decide.mp (hIAdapt j hj ω₁ ω₂ hEq)
    change (if j < I ω₁ then (1 : ℝ) else 0) = (if j < I ω₂ then (1 : ℝ) else 0)
    by_cases h1 : j < I ω₁
    · rw [if_pos h1, if_pos (hIff.mp h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hIff.mpr h2))]
  have hDen : 0 < 3 * (ν_in + ν_comp + ν_out) + (B_in + B_comp) * lam / 3 := by positivity
  have hExpLe := exp_freedman_le_exp_neg_ratio hDen hRatio
  calc μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧ lam ≤ Z r k ω)
      ≤ ∑ r : ι, μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧ lam ≤ Z r k ω) :=
        μ.probOf_exists_univ_le _
    _ ≤ ∑ _r : ι, Real.exp (-R_F) := by
        refine Finset.sum_le_sum fun r _ => ?_
        let Zs : ℕ → Ω → ℝ := stoppedIncrements (Z r) I
        let ΔinS : ℕ → Ω → ℝ := fun j ω => if j < I ω then Δin r j ω else 0
        let ΔcompS : ℕ → Ω → ℝ := fun j ω => if j < I ω then Δcomp r j ω else 0
        let ΔoutS : ℕ → Ω → ℝ := fun j ω => if j < I ω then Δout r j ω else 0
        have hUpper := upper_barrier_freedman_full_decomp μ ℱ N Zs ΔinS ΔcompS ΔoutS
          (stoppedIncrements_zero (Z r) I)
          (stoppedIncrements_isMeasurable ℱ (Z r) I (hAdapt r) hIAdapt)
          hBpos hνPos hLamPos
          (fun j hj ω => by
            dsimp only [Zs, ΔinS, ΔcompS, ΔoutS]
            rw [stoppedIncrements_step]
            by_cases hG : j < I ω
            · rw [if_pos hG, if_pos hG, if_pos hG, if_pos hG]; exact hDecompGood r j hj ω hG
            · rw [if_neg hG, if_neg hG, if_neg hG, if_neg hG]; ring)
          (fun j hj ω => by
            dsimp only [ΔoutS]; by_cases hG : j < I ω
            · rw [if_pos hG]; exact hOutNNGood r j hj ω hG
            · rw [if_neg hG])
          (fun j hj ω => by
            dsimp only [ΔinS]; by_cases hG : j < I ω
            · rw [if_pos hG]; exact hInCapGood r j hj ω hG
            · rw [if_neg hG]; exact hB_in0)
          (fun j hj ω => by
            dsimp only [ΔcompS]; by_cases hG : j < I ω
            · rw [if_pos hG]; exact hCompCapGood r j hj ω hG
            · rw [if_neg hG, abs_zero]; exact hB_comp0)
          (fun j hj ω => by
            have hEqFn : (fun ω' => Zs (j + 1) ω' - Zs j ω') =
                (fun ω' => (if j < I ω' then (1 : ℝ) else 0) * (Z r (j + 1) ω' - Z r j ω')) := by
              funext ω'; dsimp only [Zs]; rw [stoppedIncrements_step]; split_ifs <;> ring
            rw [hEqFn, μ.condExp_mul_of_measurable ℱ j (hIndMeas j hj)]
            by_cases hG : j < I ω
            · rw [if_pos hG, one_mul]; exact hSuperGood r j hj ω hG
            · rw [if_neg hG, zero_mul])
        have hEqCondSq : ∀ (f : ℕ → Ω → ℝ) (k : ℕ), k ≤ N → ∀ ω,
            (∑ j ∈ Finset.range k,
              μ.condExp ℱ j (fun ω' => (if j < I ω' then f j ω' else 0) ^ 2) ω) =
            ∑ j ∈ Finset.range k,
              if j < I ω then μ.condExp ℱ j (fun ω' => (f j ω') ^ 2) ω else 0 := by
          intro f k hk ω
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
          have hSq : (fun ω' => (if j < I ω' then f j ω' else 0) ^ 2) =
              (fun ω' => (if j < I ω' then (1 : ℝ) else 0) * (f j ω') ^ 2) := by
            funext ω'; split_ifs <;> ring
          rw [hSq, μ.condExp_mul_of_measurable ℱ j (hIndMeas j hjN)]
          split_ifs <;> ring
        have hMono : μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧ lam ≤ Z r k ω) ≤
            μ.probOf (fun ω => ∃ k ≤ N,
              lam ≤ Zs k ω ∧
              (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (ΔinS j ω') ^ 2) ω ≤ ν_in) ∧
              (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (ΔcompS j ω') ^ 2) ω ≤ ν_comp) ∧
              (∑ j ∈ Finset.range k, μ.condExp ℱ j (fun ω' => (ΔoutS j ω') ^ 2) ω ≤ ν_out)) := by
          refine μ.probOf_mono ?_
          rintro ω ⟨k, hkN, hkI, hLam⟩
          refine ⟨k, hkN, ?_, ?_, ?_, ?_⟩
          · dsimp only [Zs]; rw [stoppedIncrements_eq_sub_of_le (Z r) I hkI, hZ0 r ω, sub_zero]; exact hLam
          · dsimp only [ΔinS]; rw [hEqCondSq (Δin r) k hkN ω]; exact hQuadInGood r k hkN ω hkI
          · dsimp only [ΔcompS]; rw [hEqCondSq (Δcomp r) k hkN ω]; exact hQuadCompGood r k hkN ω hkI
          · dsimp only [ΔoutS]; rw [hEqCondSq (Δout r) k hkN ω]; exact hQuadOutGood r k hkN ω hkI
        have hExpEq :
            Real.exp (-(lam ^ 2 / (2 * (3 * (ν_in + ν_comp + ν_out) + lam * (B_in + B_comp) / 3)))) =
            Real.exp (-(lam ^ 2) / (2 * (3 * (ν_in + ν_comp + ν_out) + (B_in + B_comp) * lam / 3))) := by
          apply congrArg Real.exp; ring
        rw [hExpEq] at hUpper
        exact le_trans (le_trans hMono hUpper) hExpLe
    _ = (Fintype.card ι : ℝ) * Real.exp (-R_F) := by simp

/-- Prefix-adapted barrier-crossing failure rule for a family of prefix-adapted processes `Z_pref`. -/
def ruleBarrierExceed {S ι : Type*} {N : ℕ}
    (Z_pref : ι → (k : Fin (N + 1)) → (Fin (k.1 + 1) → S) → ℝ) (lam : ℝ) :
    FailureRule S N :=
  fun k pref => ∃ r : ι, lam ≤ Z_pref r k pref

/-- Lifts a prefix-adapted process family `Z_pref` to full trajectories `Fin (N + 1) → S`. -/
def liftPrefixProc {S ι : Type*} {N : ℕ}
    (Z_pref : ι → (k : Fin (N + 1)) → (Fin (k.1 + 1) → S) → ℝ)
    (r : ι) (k : ℕ) (ω : Fin (N + 1) → S) : ℝ :=
  if h : k ≤ N then Z_pref r ⟨k, Nat.lt_succ_of_le h⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_le h⟩) else 0

lemma liftPrefixProc_isMeasurable {S ι : Type*} {N : ℕ}
    (Z_pref : ι → (k : Fin (N + 1)) → (Fin (k.1 + 1) → S) → ℝ)
    (r : ι) (k : ℕ) (hk : k ≤ N) :
    IsMeasurable (pathFiltration S N) k (liftPrefixProc Z_pref r k) := by
  intro ω₁ ω₂ hEq
  unfold liftPrefixProc
  rw [dif_pos hk, dif_pos hk]
  have hPref := pathPrefix_eq_of_agree (k := ⟨k, Nat.lt_succ_of_le hk⟩) le_rfl
    fun i hi => agree_of_pathFiltration_eq hk hEq i (Fin.le_iff_val_le_val.mp hi)
  rw [hPref]

/-- **CONCRETE `E_con^+` UPPER-BARRIER FIRST-FAILURE TAIL ON `concretePaperSpecFull` (Theorem 8.3)**:
    Bounds `ℙ(prefixStop rUp ≤ N ∧ prefixStop rUp ≤ prefixStop rStop)` directly on
    `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`! -/
theorem concretePaperSpecFull_upperBarrier_firstFailure_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι : Type*} [Fintype ι]
    (Z_pref : ι → (k : Fin (N + 1)) → (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (Δin Δcomp Δout : ι → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    {B_in B_comp ν_in ν_comp ν_out lam R_F : ℝ}
    (hZ0 : ∀ r : ι, ∀ pref0, Z_pref r 0 pref0 = 0)
    (hB_in0 : 0 ≤ B_in) (hB_comp0 : 0 ≤ B_comp)
    (hBpos : 0 < B_in + B_comp) (hνPos : 0 < 3 * (ν_in + ν_comp + ν_out)) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (3 * (ν_in + ν_comp + ν_out) + (B_in + B_comp) * lam / 3)) ≤ lam ^ 2)
    (hDecompGood : ∀ r : ι, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      liftPrefixProc Z_pref r (j + 1) ω - liftPrefixProc Z_pref r j ω =
        Δin r j ω - Δcomp r j ω - Δout r j ω)
    (hOutNNGood : ∀ r : ι, ∀ j < N, ∀ ω, j < prefixStop rStop ω → 0 ≤ Δout r j ω)
    (hInCapGood : ∀ r : ι, ∀ j < N, ∀ ω, j < prefixStop rStop ω → Δin r j ω ≤ B_in)
    (hCompCapGood : ∀ r : ι, ∀ j < N, ∀ ω, j < prefixStop rStop ω → |Δcomp r j ω| ≤ B_comp)
    (hSuperGood : ∀ r : ι, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.condExp (pathFiltration _ N) j
        (fun ω' => liftPrefixProc Z_pref r (j + 1) ω' - liftPrefixProc Z_pref r j ω') ω ≤ 0)
    (hQuadInGood : ∀ r : ι, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j (fun ω' => (Δin r j ω') ^ 2) ω else 0) ≤ ν_in)
    (hQuadCompGood : ∀ r : ι, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j (fun ω' => (Δcomp r j ω') ^ 2) ω else 0) ≤ ν_comp)
    (hQuadOutGood : ∀ r : ι, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j (fun ω' => (Δout r j ω') ^ 2) ω else 0) ≤ ν_out) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let rUp := ruleBarrierExceed Z_pref lam
    μ.probOf (fun ω => prefixStop rUp ω ≤ N ∧ prefixStop rUp ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι : ℝ) * Real.exp (-R_F) := by
  intro spec μ rUp
  have hTail := stopped_upperBarrier_freedman_family μ (pathFiltration _ N) N
    (prefixStop rStop) (fun j hj => prefixStop_gt_isMeasurable hj.le rStop)
    (liftPrefixProc Z_pref) Δin Δcomp Δout
    (fun r ω => by
      unfold liftPrefixProc
      rw [dif_pos (Nat.zero_le N)]
      exact hZ0 r _)
    (fun r k hk => liftPrefixProc_isMeasurable Z_pref r k hk)
    hB_in0 hB_comp0 hBpos hνPos hLamPos hRatio
    hDecompGood hOutNNGood hInCapGood hCompCapGood hSuperGood
    hQuadInGood hQuadCompGood hQuadOutGood
  refine le_trans (μ.probOf_mono ?_) hTail
  rintro ω ⟨hUpN, hUpLe⟩
  have hEx := (firstFailure_le_iff (fun j => rUp j (pathPrefix ω j))
    ⟨prefixStop rUp ω, Nat.lt_succ_of_le hUpN⟩).mp le_rfl
  rcases hEx with ⟨j, hjLe, r, hLam⟩
  refine ⟨r, j.1, Nat.le_of_lt_succ j.2, le_trans (Fin.le_iff_val_le_val.mp hjLe) hUpLe, ?_⟩
  unfold liftPrefixProc
  rw [dif_pos (Nat.le_of_lt_succ j.2)]
  exact hLam

/-! ### 3. Concrete `I_stk` Stacking & Character-Energy First-Failure Tails (Theorems 7.1 & 8.2) -/

/-- **CONCRETE `I_stk` STACKING ENSEMBLE FIRST-FAILURE TAIL ON `concretePaperSpecFull` (Theorems 7.1 + 8.2)**:
    Directly wires `DEM.trend_stk_nonpos`, `Boundedness.freedman_ratio_ensemble_mechanisms`, and
    `ConcreteStoppingRules.stopped_freedman_firstFailure_bound` onto
    `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`! -/
theorem concretePaperSpecFull_stk_firstFailure_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    (p : ScheduleBase) (q : p.DEMParams)
    {ι_stk : Type*} [Fintype ι_stk]
    (Z_stk : ι_stk → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hZ0 : ∀ r : ι_stk, ∀ pref0, Z_stk r 0 pref0 = 0)
    -- Variation-equation quantities for `DEM.trend_stk_nonpos` on `{j < prefixStop rStop}`
    (eV oV s1V : ι_stk → ℕ)
    (hES : ∀ r, eV r + s1V r ≤ q.Mfac)
    (hO : ∀ r, oV r ≤ q.Mfac)
    (fV gV Ψ' ln_n θLogDeriv rem : ι_stk → ℕ →
      (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hTrendDecomp : ∀ r : ι_stk, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.condExp (pathFiltration _ N) j
        (fun ω' => liftPrefixProc Z_stk r (j + 1) ω' - liftPrefixProc Z_stk r j ω') ω ≤
      (-(0.96 * p.c0 - 2 * q.KC / (q.Bstk : ℝ)) * Ψ' r j ω * ln_n r j ω * fV r j ω +
        (((oV r : ℝ) + 8 * q.KC * Real.exp q.K1 * q.Cstate / (q.Bstk : ℝ) + 0.5) *
            Ψ' r j ω * ln_n r j ω
          - 2 * θLogDeriv r j ω
          - (2 * q.K2 - 2 * (s1V r : ℝ) * p.Cdir)
          + 2 * ((eV r : ℝ) * q.Cstate * p.uMax + (s1V r : ℝ) * p.Cdir)) * gV r j ω +
        rem r j ω))
    (hTrendHyp : ∀ r : ι_stk, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      0 ≤ fV r j ω ∧ 0 ≤ gV r j ω ∧ 1 ≤ Ψ' r j ω ∧ Ψ' r j ω ≤ p.maxPsiDeriv ∧
      1 ≤ ln_n r j ω ∧ 0 ≤ θLogDeriv r j ω ∧
      rem r j ω ≤ 0.50 * p.c0 * Ψ' r j ω * ln_n r j ω * fV r j ω ∧
      (20 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) * ln_n r j ω ≤ θLogDeriv r j ω ∨
       ((oV r : ℝ) + 1) * gV r j ω ≤ 0.20 * p.c0 * fV r j ω))
    -- Freedman mechanism scale parameters (Theorem 8.2(i))
    {c_lam C_V C_M gv n_pow lam V_max M_step : ℝ}
    (hcLam : 0 < c_lam) (hCV : 0 ≤ C_V) (hCM : 0 ≤ C_M) (hDenC : 0 < C_V + C_M * c_lam / 3)
    (hgv : 0 < gv) (hnp : 0 < n_pow)
    (hMpos : 0 < M_step) (hVpos : 0 < V_max)
    (hLamEq : lam = c_lam * gv)
    (hVLe : V_max ≤ C_V * gv ^ 2 / n_pow)
    (hMLe : M_step ≤ C_M * gv / n_pow)
    (hCapGood : ∀ r : ι_stk, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      liftPrefixProc Z_stk r (j + 1) ω - liftPrefixProc Z_stk r j ω ≤ M_step)
    (hQuadGood : ∀ r : ι_stk, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j
            (fun ω' => (liftPrefixProc Z_stk r (j + 1) ω' - liftPrefixProc Z_stk r j ω') ^ 2) ω
        else 0) ≤ V_max) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let rStk := ruleBarrierExceed Z_stk lam
    let R_F := (c_lam ^ 2 / (2 * (C_V + C_M * c_lam / 3))) * n_pow
    μ.probOf (fun ω => prefixStop rStk ω ≤ N ∧ prefixStop rStk ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι_stk : ℝ) * Real.exp (-R_F) := by
  intro spec μ rStk R_F
  have hLamPos : 0 < lam := by rw [hLamEq]; exact mul_pos hcLam hgv
  have hRatio : R_F * (2 * (V_max + M_step * lam / 3)) ≤ lam ^ 2 :=
    freedman_ratio_ensemble_mechanisms hcLam hCV hCM hDenC hgv hnp hLamEq hVLe hMLe
  have hSuperGood : ∀ r : ι_stk, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      μ.condExp (pathFiltration _ N) j
        (fun ω' => liftPrefixProc Z_stk r (j + 1) ω' - liftPrefixProc Z_stk r j ω') ω ≤ 0 := by
    intro r j hj ω hI
    rcases hTrendHyp r j hj ω hI with ⟨hf0, hg0, hΨ1, hΨm, hln1, hθ0, hRem, hReg⟩
    exact le_trans (hTrendDecomp r j hj ω hI)
      (trend_stk_nonpos q (hES r) (hO r) hf0 hg0 hΨ1 hΨm hln1 hθ0 hRem hReg)
  have hFreed := stopped_freedman_firstFailure_bound μ (pathFiltration _ N) N
    (prefixStop rStop) (fun j hj => prefixStop_gt_isMeasurable hj.le rStop)
    (liftPrefixProc Z_stk)
    (fun r ω => by unfold liftPrefixProc; rw [dif_pos (Nat.zero_le N)]; exact hZ0 r _)
    (fun r k hk => liftPrefixProc_isMeasurable Z_stk r k hk)
    hMpos hVpos hLamPos hRatio hSuperGood hCapGood hQuadGood
  refine le_trans (μ.probOf_mono ?_) hFreed
  rintro ω ⟨hStkN, hStkLe⟩
  have hEx := (firstFailure_le_iff (fun j => rStk j (pathPrefix ω j))
    ⟨prefixStop rStk ω, Nat.lt_succ_of_le hStkN⟩).mp le_rfl
  rcases hEx with ⟨j, hjLe, r, hLam⟩
  refine ⟨r, j.1, Nat.le_of_lt_succ j.2, le_trans (Fin.le_iff_val_le_val.mp hjLe) hStkLe, ?_⟩
  unfold liftPrefixProc
  rw [dif_pos (Nat.le_of_lt_succ j.2)]
  exact hLam

/-- **CONCRETE `2^D`-STATE CHARACTER-ENERGY FIRST-FAILURE TAIL ON `concretePaperSpecFull` (Sections 7.2(4) + 8.1)**:
    Directly wires `DEM.char_energy_drift_nonpos` and `Boundedness.freedman_ratio_char_energy` onto
    `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`! -/
theorem concretePaperSpecFull_charEnergy_firstFailure_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι_char : Type*} [Fintype ι_char]
    (Z_char : ι_char → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hZ0 : ∀ r : ι_char, ∀ pref0, Z_char r 0 pref0 = 0)
    (c0 CM Cfl Crho cS cQ L : ℝ)
    (hc0 : 0 < c0) (hCMp : 0 < CM) (hRatioCM : 1 ≤ 4 * CM / c0)
    (hCfl : 0 < Cfl) (hCrho : 0 < Crho) (hcS : 0 < cS) (hcQ : 0 < cQ) (hL : 0 < L)
    (stageOf : ι_char → ℕ)
    (ePow Ψ' drift_mig drift_S drift_rho drift_rem barrier_inc :
      ι_char → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hEnergyDecomp : ∀ r : ι_char, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.condExp (pathFiltration _ N) j
        (fun ω' => liftPrefixProc Z_char r (j + 1) ω' - liftPrefixProc Z_char r j ω') ω ≤
      drift_mig r j ω + drift_S r j ω + drift_rho r j ω + drift_rem r j ω - barrier_inc r j ω)
    (hEnergyHyp : ∀ r : ι_char, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let Φ := PhiStage c0 CM Cfl Crho cS cQ L (ePow r j ω) (stageOf r)
      0 < ePow r j ω ∧ 1 ≤ Ψ' r j ω ∧
      drift_mig r j ω ≤ 0.5 * c0 * Ψ' r j ω * (L ^ 2 / (n : ℝ)) * Φ ^ 2 ∧
      drift_S r j ω ≤ 2 * Cfl * cS * ePow r j ω * Ψ' r j ω * (L ^ 2 / (n : ℝ)) * Φ ∧
      drift_rho r j ω ≤ 2 * (Crho / c0) * cQ * ePow r j ω * (1 / (n : ℝ)) * Φ ∧
      drift_rem r j ω ≤ 0.4 * c0 * Ψ' r j ω * (L ^ 2 / (n : ℝ)) * Φ ^ 2 ∧
      2.4 * c0 * Ψ' r j ω * (L ^ 2 / (n : ℝ)) * Φ ^ 2 ≤ barrier_inc r j ω)
    {c_χ C_V C_M PhiSq n_pow lam V_max M_step : ℝ}
    (hcχ : 0 < c_χ) (hCV : 0 ≤ C_V) (hCM : 0 ≤ C_M) (hDenC : 0 < C_V + C_M * c_χ / 3)
    (hPhi : 0 < PhiSq) (hnp : 0 < n_pow)
    (hMpos : 0 < M_step) (hVpos : 0 < V_max)
    (hLamEq : lam = c_χ * PhiSq)
    (hVLe : V_max ≤ C_V * PhiSq ^ 2 / n_pow)
    (hMLe : M_step ≤ C_M * PhiSq / n_pow)
    (hCapGood : ∀ r : ι_char, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      liftPrefixProc Z_char r (j + 1) ω - liftPrefixProc Z_char r j ω ≤ M_step)
    (hQuadGood : ∀ r : ι_char, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j
            (fun ω' => (liftPrefixProc Z_char r (j + 1) ω' - liftPrefixProc Z_char r j ω') ^ 2) ω
        else 0) ≤ V_max) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let rChar := ruleBarrierExceed Z_char lam
    let R_F := (c_χ ^ 2 / (2 * (C_V + C_M * c_χ / 3))) * n_pow
    μ.probOf (fun ω => prefixStop rChar ω ≤ N ∧ prefixStop rChar ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι_char : ℝ) * Real.exp (-R_F) := by
  intro spec μ rChar R_F
  have hLamPos : 0 < lam := by rw [hLamEq]; exact mul_pos hcχ hPhi
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRatio : R_F * (2 * (V_max + M_step * lam / 3)) ≤ lam ^ 2 :=
    freedman_ratio_char_energy hcχ hCV hCM hDenC hPhi hnp hLamEq hVLe hMLe
  have hSuperGood : ∀ r : ι_char, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      μ.condExp (pathFiltration _ N) j
        (fun ω' => liftPrefixProc Z_char r (j + 1) ω' - liftPrefixProc Z_char r j ω') ω ≤ 0 := by
    intro r j hj ω hI
    rcases hEnergyHyp r j hj ω hI with ⟨hePos, hΨ1, hMig, hS, hRho, hRem, hBar⟩
    exact le_trans (hEnergyDecomp r j hj ω hI)
      (char_energy_drift_nonpos hc0 hCMp hRatioCM hCfl hCrho hcS hcQ hL hePos hΨ1 hnPos
        hMig hS hRho hRem hBar)
  have hFreed := stopped_freedman_firstFailure_bound μ (pathFiltration _ N) N
    (prefixStop rStop) (fun j hj => prefixStop_gt_isMeasurable hj.le rStop)
    (liftPrefixProc Z_char)
    (fun r ω => by unfold liftPrefixProc; rw [dif_pos (Nat.zero_le N)]; exact hZ0 r _)
    (fun r k hk => liftPrefixProc_isMeasurable Z_char r k hk)
    hMpos hVpos hLamPos hRatio hSuperGood hCapGood hQuadGood
  refine le_trans (μ.probOf_mono ?_) hFreed
  rintro ω ⟨hChN, hChLe⟩
  have hEx := (firstFailure_le_iff (fun j => rChar j (pathPrefix ω j))
    ⟨prefixStop rChar ω, Nat.lt_succ_of_le hChN⟩).mp le_rfl
  rcases hEx with ⟨j, hjLe, r, hLam⟩
  refine ⟨r, j.1, Nat.le_of_lt_succ j.2, le_trans (Fin.le_iff_val_le_val.mp hjLe) hChLe, ?_⟩
  unfold liftPrefixProc
  rw [dif_pos (Nat.le_of_lt_succ j.2)]
  exact hLam

/-! ### 4. Concrete `I_con` Frozen-Window Rejection-Sampling & Post-Activation Tails (Theorem 8.5) -/

/-- Prefix-adapted frozen-window failure rule: fires at `k = k₁ r` whenever the evaluation functional
    `V_pref r (pathPrefix ω (k₁ r))` deviates from `v_ref r` by more than `tol r`. -/
def ruleFrozenWindow {S ι : Type*} {N : ℕ}
    (k₁ : ι → Fin (N + 1))
    (V_pref : (r : ι) → (Fin ((k₁ r).1 + 1) → S) → ℝ)
    (v_ref tol : ι → ℝ) : FailureRule S N :=
  fun k pref => ∃ r : ι, ∃ hk : k = k₁ r, tol r < |V_pref r (hk ▸ pref) - v_ref r|

/-- **CONCRETE FROZEN-WINDOW REJECTION-SAMPLING TAIL ON `concretePaperSpecFull` (Theorem 8.5)**:
    For ANY finite family `(r : ι_win)` of activation windows `[k₀ r, k₁ r]` (`k₀ r ≤ k₁ r`),
    if on EVERY good positive-probability `ℱ_{k₀ r}`-fiber `condPrefixProbSpace μ (k₀ r) pref₀ hPos`
    (where no failure of `rStop` has occurred up to `k₀ r`), the real trajectory count `V_pref r`
    admits measure-preserving independent upper/lower Bernoulli projections `(π_hi, π_lo)` satisfying
    `FrozenCoupling.frozen_coupling_independent_split_prob`, then unconditionally on
    `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`:
    ```
      ℙ(prefixStop rWin ≤ N ∧ prefixStop rWin ≤ prefixStop rStop)
        ≤ |ι_win| * (6 * (N_hi + 2)^d * exp(-lam) + 2 * (K_loss + 1) * (N_lo + 2)^d * exp(-lam))!
    ``` -/
theorem concretePaperSpecFull_frozenWindow_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι_win : Type*} [Fintype ι_win]
    (k₀ k₁ : ι_win → Fin (N + 1))
    (hkLt : ∀ r : ι_win, k₀ r < k₁ r)
    (V_pref : (r : ι_win) → (Fin ((k₁ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (v_ref : ι_win → ℝ)
    {N_hi N_lo K_loss d : ℕ} {lam : ℝ}
    (hLam : 1 ≤ lam)
    (ε_mean ε_exc ε_D dev : ι_win → ℝ)
    -- Per-window, per-good-`ℱ_{k₀}`-fiber independent-split Kim–Vu sandwich (Theorem 8.5)
    (hCoupling : ∀ (r : ι_win)
      (pref₀ : Fin ((k₀ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      (∀ j : Fin (N + 1), (hj : j ≤ k₀ r) →
        ¬ rStop j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      ∀ (hPos : 0 < prefixFiberProb μ (k₀ r) pref₀),
        let μ_c := condPrefixProbSpace μ (k₀ r) pref₀ hPos
        ∃ (p_hi : Fin N_hi → ℝ) (hphi0 : ∀ i, 0 ≤ p_hi i) (hphi1 : ∀ i, p_hi i ≤ 1)
          (p_lo : Fin N_lo → ℝ) (hplo0 : ∀ i, 0 ≤ p_lo i) (hplo1 : ∀ i, p_lo i ≤ 1)
          (π_hi : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → (Fin N_hi → Bool))
          (π_lo : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → (Fin N_lo → Bool))
          (H_hi : Fin 3 → Finset (Finset (Fin N_hi))) (w_hi : Fin 3 → Finset (Fin N_hi) → ℝ)
          (H_lo : Fin (K_loss + 1) → Finset (Finset (Fin N_lo))) (w_lo : Fin (K_loss + 1) → Finset (Fin N_lo) → ℝ)
          (E_hi E'_hi : Fin 3 → ℝ) (E_lo E'_lo : Fin (K_loss + 1) → ℝ),
          (∀ E, μ_c.probOf (fun ω => E (π_hi ω)) = (bernProdSpace p_hi hphi0 hphi1).probOf E) ∧
          (∀ E, μ_c.probOf (fun ω => E (π_lo ω)) = (bernProdSpace p_lo hplo0 hplo1).probOf E) ∧
          (∀ j, ∀ e ∈ H_hi j, 0 ≤ w_hi j e) ∧ (∀ j, ∀ e ∈ H_hi j, e.card ≤ d) ∧
          (∀ j, ∀ e ∈ H_lo j, 0 ≤ w_lo j e) ∧ (∀ j, ∀ e ∈ H_lo j, e.card ≤ d) ∧
          (∀ j, 0 ≤ E'_hi j) ∧ (∀ j, E'_hi j ≤ E_hi j) ∧
          (∀ j, 0 ≤ E'_lo j) ∧ (∀ j, E'_lo j ≤ E_lo j) ∧
          (∀ j, partialExpect p_hi (H_hi j) (w_hi j) ∅ ≤ E_hi j) ∧
          (∀ j, ∀ A : Finset (Fin N_hi), A.Nonempty → partialExpect p_hi (H_hi j) (w_hi j) A ≤ E'_hi j) ∧
          (∀ j, partialExpect p_lo (H_lo j) (w_lo j) ∅ ≤ E_lo j) ∧
          (∀ j, ∀ A : Finset (Fin N_lo), A.Nonempty → partialExpect p_lo (H_lo j) (w_lo j) A ≤ E'_lo j) ∧
          (∀ j, kvConst d * Real.sqrt (E_hi j * E'_hi j) * lam ^ d ≤ dev r) ∧
          (∀ j, kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam ^ d ≤ dev r) ∧
          (|((bernProdSpace p_hi hphi0 hphi1).expect (hypergraphPoly (H_hi 0) (w_hi 0))) - v_ref r| ≤ ε_mean r) ∧
          ((bernProdSpace p_hi hphi0 hphi1).expect (hypergraphPoly (H_hi 1) (w_hi 1)) +
           (bernProdSpace p_hi hphi0 hphi1).expect (hypergraphPoly (H_hi 2) (w_hi 2)) ≤ ε_exc r) ∧
          (|((bernProdSpace p_lo hplo0 hplo1).expect (hypergraphPoly (H_lo 0) (w_lo 0))) - v_ref r| ≤ ε_mean r) ∧
          ((∑ j : Fin K_loss,
            (bernProdSpace p_lo hplo0 hplo1).expect (hypergraphPoly (H_lo j.succ) (w_lo j.succ))) ≤ ε_D r) ∧
          (∀ ω, (k₁ r).1 ≤ prefixStop rStop ω →
            V_pref r (pathPrefix ω (k₁ r)) ≤
              hypergraphPoly (H_hi 0) (w_hi 0) (π_hi ω) +
              hypergraphPoly (H_hi 1) (w_hi 1) (π_hi ω) +
              hypergraphPoly (H_hi 2) (w_hi 2) (π_hi ω)) ∧
          (∀ ω, (k₁ r).1 ≤ prefixStop rStop ω →
            hypergraphPoly (H_lo 0) (w_lo 0) (π_lo ω) -
              (∑ j : Fin K_loss, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (π_lo ω)) ≤
              V_pref r (pathPrefix ω (k₁ r)))) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let tol : ι_win → ℝ := fun r =>
      ε_mean r + max (ε_exc r) (ε_D r) + max 3 ((K_loss : ℝ) + 1) * dev r
    let rWin := ruleFrozenWindow k₁ V_pref v_ref tol
    μ.probOf (fun ω => prefixStop rWin ω ≤ N ∧ prefixStop rWin ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι_win : ℝ) *
        (6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) +
         2 * ((K_loss : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam)) := by
  intro spec μ tol rWin
  set B_kv : ℝ :=
    6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) +
    2 * ((K_loss : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam)
  have hB0 : 0 ≤ B_kv := by dsimp only [B_kv]; positivity
  let GoodPref : (r : ι_win) → (Fin ((k₀ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
    fun r pref₀ => ∀ j : Fin (N + 1), (hj : j ≤ k₀ r) →
      ¬ rStop j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)
  have hSub :
      μ.probOf (fun ω => prefixStop rWin ω ≤ N ∧ prefixStop rWin ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => ∃ r : ι_win,
        GoodPref r (pathPrefix ω (k₀ r)) ∧
        ((k₁ r).1 ≤ prefixStop rStop ω ∧ tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r|)) := by
    refine μ.probOf_mono ?_
    rintro ω ⟨hWinN, hWinLe⟩
    have hEx := (firstFailure_le_iff (fun j => rWin j (pathPrefix ω j))
      ⟨prefixStop rWin ω, Nat.lt_succ_of_le hWinN⟩).mp le_rfl
    rcases hEx with ⟨j, hjLe, r, hjk1, hTol⟩
    subst hjk1
    have hk1Le : (k₁ r).1 ≤ prefixStop rStop ω := le_trans (Fin.le_iff_val_le_val.mp hjLe) hWinLe
    refine ⟨r, ?_, hk1Le, hTol⟩
    intro j₀ hj₀ hBad
    have hStopLe : prefixStop rStop ω ≤ j₀.1 :=
      (firstFailure_le_iff (fun j => rStop j (pathPrefix ω j)) j₀).mpr ⟨j₀, le_rfl, by
        have hEqP : (fun i : Fin (j₀.1 + 1) => pathPrefix ω (k₀ r) ⟨i.1,
            Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj₀))⟩) =
            pathPrefix ω j₀ := by funext i; rfl
        rw [← hEqP]; exact hBad⟩
    have hj0Lt : j₀.1 < (k₁ r).1 :=
      lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hj₀) (Fin.lt_iff_val_lt_val.mp (hkLt r))
    omega
  calc μ.probOf (fun ω => prefixStop rWin ω ≤ N ∧ prefixStop rWin ω ≤ prefixStop rStop ω)
      ≤ μ.probOf (fun ω => ∃ r : ι_win,
          GoodPref r (pathPrefix ω (k₀ r)) ∧
          ((k₁ r).1 ≤ prefixStop rStop ω ∧ tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r|)) := hSub
    _ ≤ ∑ r : ι_win, μ.probOf (fun ω =>
          GoodPref r (pathPrefix ω (k₀ r)) ∧
          ((k₁ r).1 ≤ prefixStop rStop ω ∧ tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r|)) :=
        μ.probOf_exists_univ_le _
    _ ≤ ∑ _r : ι_win, B_kv := by
        refine Finset.sum_le_sum fun r _ => ?_
        refine probOf_prefGood_and_bad_le_of_cond μ (k₀ r) (GoodPref r)
          (fun ω => (k₁ r).1 ≤ prefixStop rStop ω ∧ tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r|)
          hB0 fun pref₀ hG hPos => ?_
        rcases hCoupling r pref₀ hG hPos with
          ⟨p_hi, hphi0, hphi1, p_lo, hplo0, hplo1, π_hi, π_lo,
           H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo,
           hPresHi, hPresLo, hw_hi, hDeg_hi, hw_lo, hDeg_lo,
           hE'0_hi, hE'E_hi, hE'0_lo, hE'E_lo, hE0_hi, hE'_hi, hE0_lo, hE'_lo,
           hDev_hi, hDev_lo, hMeanHi, hExc, hMeanLo, hErrD, hSandHi, hSandLo⟩
        exact frozen_coupling_independent_split_prob (condPrefixProbSpace μ (k₀ r) pref₀ hPos)
          p_hi hphi0 hphi1 p_lo hplo0 hplo1 π_hi π_lo hPresHi hPresLo d
          H_hi w_hi H_lo w_lo hw_hi hDeg_hi hw_lo hDeg_lo
          E_hi E'_hi E_lo E'_lo hE'0_hi hE'E_hi hE'0_lo hE'E_lo hLam
          hE0_hi hE'_hi hE0_lo hE'_lo hDev_hi hDev_lo
          (fun ω => V_pref r (pathPrefix ω (k₁ r)))
          (fun ω => (k₁ r).1 ≤ prefixStop rStop ω)
          hMeanHi hExc hMeanLo hErrD hSandHi hSandLo
    _ = (Fintype.card ι_win : ℝ) * B_kv := by simp

/-- **CONCRETE POST-ACTIVATION `E_con` SUPERMARTINGALE FIRST-FAILURE TAIL (`concretePaperSpecFull_conPost_firstFailure_tail`)**:
    Wires `DEM.trend_glo_con_nonpos` (with bulk exponent `PV > 0`, e.g. `PV = q.delta = 1/100`),
    `Boundedness.freedman_ratio_ensemble_mechanisms`, and `stopped_freedman_firstFailure_bound`
    directly onto `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`! -/
theorem concretePaperSpecFull_conPost_firstFailure_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    (p : ScheduleBase) (q : p.DEMParams)
    {ι_post : Type*} [Fintype ι_post]
    (Z_post : ι_post → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hZ0 : ∀ r : ι_post, ∀ pref0, Z_post r 0 pref0 = 0)
    (eV oV s1V : ι_post → ℕ)
    (hES : ∀ r, eV r + s1V r ≤ q.Mfac)
    (hO : ∀ r, oV r ≤ q.Mfac)
    (PV : ι_post → ℝ) (hPV : ∀ r, 0 < PV r)
    (fV gV Ψ' ln_n θLogDeriv rem : ι_post → ℕ →
      (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hTrendDecomp : ∀ r : ι_post, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.condExp (pathFiltration _ N) j
        (fun ω' => liftPrefixProc Z_post r (j + 1) ω' - liftPrefixProc Z_post r j ω') ω ≤
      (-(PV r * p.c0) * Ψ' r j ω * ln_n r j ω * fV r j ω +
        (((oV r : ℝ) + 1) * Ψ' r j ω * ln_n r j ω
          - 2 * θLogDeriv r j ω
          - (2 * q.K2 - 2 * (s1V r : ℝ) * p.Cdir)
          + 2 * ((eV r : ℝ) * q.Cstate * p.uMax + (s1V r : ℝ) * p.Cdir)) * gV r j ω +
        rem r j ω))
    (hTrendHyp : ∀ r : ι_post, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      0 ≤ fV r j ω ∧ 0 ≤ gV r j ω ∧ 1 ≤ Ψ' r j ω ∧ Ψ' r j ω ≤ p.maxPsiDeriv ∧
      1 ≤ ln_n r j ω ∧ 0 ≤ θLogDeriv r j ω ∧
      rem r j ω ≤ 0.60 * PV r * p.c0 * Ψ' r j ω * ln_n r j ω * fV r j ω ∧
      (20 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) * ln_n r j ω ≤ θLogDeriv r j ω ∨
       ((oV r : ℝ) + 1) * gV r j ω ≤ 0.25 * PV r * p.c0 * fV r j ω))
    {c_lam C_V C_M gv n_pow lam V_max M_step : ℝ}
    (hcLam : 0 < c_lam) (hCV : 0 ≤ C_V) (hCM : 0 ≤ C_M) (hDenC : 0 < C_V + C_M * c_lam / 3)
    (hgv : 0 < gv) (hnp : 0 < n_pow)
    (hMpos : 0 < M_step) (hVpos : 0 < V_max)
    (hLamEq : lam = c_lam * gv)
    (hVLe : V_max ≤ C_V * gv ^ 2 / n_pow)
    (hMLe : M_step ≤ C_M * gv / n_pow)
    (hCapGood : ∀ r : ι_post, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      liftPrefixProc Z_post r (j + 1) ω - liftPrefixProc Z_post r j ω ≤ M_step)
    (hQuadGood : ∀ r : ι_post, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j
            (fun ω' => (liftPrefixProc Z_post r (j + 1) ω' - liftPrefixProc Z_post r j ω') ^ 2) ω
        else 0) ≤ V_max) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let rPost := ruleBarrierExceed Z_post lam
    let R_F := (c_lam ^ 2 / (2 * (C_V + C_M * c_lam / 3))) * n_pow
    μ.probOf (fun ω => prefixStop rPost ω ≤ N ∧ prefixStop rPost ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι_post : ℝ) * Real.exp (-R_F) := by
  intro spec μ rPost R_F
  have hLamPos : 0 < lam := by rw [hLamEq]; exact mul_pos hcLam hgv
  have hRatio : R_F * (2 * (V_max + M_step * lam / 3)) ≤ lam ^ 2 :=
    freedman_ratio_ensemble_mechanisms hcLam hCV hCM hDenC hgv hnp hLamEq hVLe hMLe
  have hSuperGood : ∀ r : ι_post, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      μ.condExp (pathFiltration _ N) j
        (fun ω' => liftPrefixProc Z_post r (j + 1) ω' - liftPrefixProc Z_post r j ω') ω ≤ 0 := by
    intro r j hj ω hI
    rcases hTrendHyp r j hj ω hI with ⟨hf0, hg0, hΨ1, hΨm, hln1, hθ0, hRem, hReg⟩
    exact le_trans (hTrendDecomp r j hj ω hI)
      (trend_glo_con_nonpos q (hES r) (hO r) (hPV r) hf0 hg0 hΨ1 hΨm hln1 hθ0 hRem hReg)
  have hFreed := stopped_freedman_firstFailure_bound μ (pathFiltration _ N) N
    (prefixStop rStop) (fun j hj => prefixStop_gt_isMeasurable hj.le rStop)
    (liftPrefixProc Z_post)
    (fun r ω => by unfold liftPrefixProc; rw [dif_pos (Nat.zero_le N)]; exact hZ0 r _)
    (fun r k hk => liftPrefixProc_isMeasurable Z_post r k hk)
    hMpos hVpos hLamPos hRatio hSuperGood hCapGood hQuadGood
  refine le_trans (μ.probOf_mono ?_) hFreed
  rintro ω ⟨hPostN, hPostLe⟩
  have hEx := (firstFailure_le_iff (fun j => rPost j (pathPrefix ω j))
    ⟨prefixStop rPost ω, Nat.lt_succ_of_le hPostN⟩).mp le_rfl
  rcases hEx with ⟨j, hjLe, r, hLam⟩
  refine ⟨r, j.1, Nat.le_of_lt_succ j.2, le_trans (Fin.le_iff_val_le_val.mp hjLe) hPostLe, ?_⟩
  unfold liftPrefixProc
  rw [dif_pos (Nat.le_of_lt_succ j.2)]
  exact hLam

/-- **First-Failure Union Bound for Composite Failure Rules (`probOf_prefixStop_or_firstFailure_le`)**:
    For any composite prefix rule `orFailureRule r₁ r₂`, its first-failure probability against `rStop`
    is bounded by the sum of the two individual first-failure probabilities against `rStop`! -/
theorem probOf_prefixStop_or_firstFailure_le {S : Type*} [Fintype S] {N : ℕ}
    (μ : FinProbSpace (Fin (N + 1) → S))
    (r₁ r₂ rStop : FailureRule S N) :
    μ.probOf (fun ω =>
        prefixStop (orFailureRule r₁ r₂) ω ≤ N ∧
        prefixStop (orFailureRule r₁ r₂) ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => prefixStop r₁ ω ≤ N ∧ prefixStop r₁ ω ≤ prefixStop rStop ω) +
      μ.probOf (fun ω => prefixStop r₂ ω ≤ N ∧ prefixStop r₂ ω ≤ prefixStop rStop ω) := by
  have hSub :
      μ.probOf (fun ω =>
        prefixStop (orFailureRule r₁ r₂) ω ≤ N ∧
        prefixStop (orFailureRule r₁ r₂) ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω =>
        (prefixStop r₁ ω ≤ N ∧ prefixStop r₁ ω ≤ prefixStop rStop ω) ∨
        (prefixStop r₂ ω ≤ N ∧ prefixStop r₂ ω ≤ prefixStop rStop ω)) := by
    refine μ.probOf_mono ?_
    rintro ω ⟨hN, hLe⟩
    rw [prefixStop_orFailureRule] at hN hLe
    rcases le_total (prefixStop r₁ ω) (prefixStop r₂ ω) with h12 | h21
    · rw [min_eq_left h12] at hN hLe; exact Or.inl ⟨hN, hLe⟩
    · rw [min_eq_right h21] at hN hLe; exact Or.inr ⟨hN, hLe⟩
  exact le_trans hSub (μ.probOf_or_le _ _)

/-! ### 5. Concrete Four-Tail Main Assembly → Theorem 1.4 & Verbatim `PaperMainTarget` -/

/-- **EXACT CONCRETE FOUR-TAIL ABORT INEQUALITY ON `concretePaperSpecFull` (ZERO EXTRA AUXILIARY STOPS!)**:
    Given four concrete prefix-adapted failure rules `(rExt, rGloTrack, rCon, rStk)` on
    `concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1` where `rGloTrack` deterministically implies
    non-empty active cells (`concreteEmptyThresh`), Band-1 equalizer slack (`ruleGloBand1Slack`),
    and `targetRate < 1` (`ruleGloTargetLeOne`), the `N`-step abort probability of
    `fullThreeBandKernel (concretePaperSpecFull ...)` is bounded UNCONDITIONALLY by the sum of the
    four first-failure probabilities at `I = globalStop (prefixStop rExt) (prefixStop rGloTrack) (prefixStop rCon) (prefixStop rStk)`:
    - ZERO external `hNoAbort`,
    - ZERO external `hGloCoversEmpty`,
    - ZERO auxiliary stopping rules stopping earlier than `I`! -/
theorem concretePaperSpecFull_prob_abort_le_four_paper_tails
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rExt rGloTrack rCon rStk :
      FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    (hTrackImpliesNoEmpty : ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      ¬ rGloTrack k pref → ¬ ruleGloOpenLower (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
        concreteEmptyThresh k pref)
    (hTrackImpliesSlack : ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      ¬ rGloTrack k pref → ¬ ruleGloBand1Slack (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k pref)
    (hTrackImpliesTarget : ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      ¬ rGloTrack k pref → ¬ ruleGloTargetLeOne (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k pref) :
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let rAll := or4FailureRule rExt rGloTrack rCon rStk
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    μ.probOf (fun ω => (ω (Fin.last N)).aborted = true) ≤
      μ.probOf (fun ω => prefixStop rExt ω ≤ N ∧ prefixStop rExt ω ≤ prefixStop rAll ω) +
      μ.probOf (fun ω => prefixStop rGloTrack ω ≤ N ∧ prefixStop rGloTrack ω ≤ prefixStop rAll ω) +
      μ.probOf (fun ω => prefixStop rCon ω ≤ N ∧ prefixStop rCon ω ≤ prefixStop rAll ω) +
      μ.probOf (fun ω => prefixStop rStk ω ≤ N ∧ prefixStop rStk ω ≤ prefixStop rAll ω) := by
  intro N spec rAll μ
  have hBase := concretePaperSpec_prob_abort_le_four_tails hn R0 M_dir RB2
    (concreteHLowMax C0 uMax eta1 n) (concretePSub hn R0 M_dir RB2)
    rExt (orFailureRule (ruleGloTargetLeOne spec) rGloTrack) rCon rStk
  have hGloEq : ∀ ω,
      prefixStop
        (orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
          (orFailureRule (ruleGloBand1Slack spec)
            (orFailureRule (ruleGloTargetLeOne spec) rGloTrack))) ω =
      prefixStop rGloTrack ω := fun ω =>
    prefixStop_glo_core_rules_redundant_of_tracking hn R0 M_dir RB2 C0 uMax eta1
      rGloTrack hTrackImpliesNoEmpty hTrackImpliesSlack hTrackImpliesTarget ω
  have hIEq : ∀ ω,
      globalStop (prefixStop rExt)
        (prefixStop
          (orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
            (orFailureRule (ruleGloBand1Slack spec)
              (orFailureRule (ruleGloTargetLeOne spec) rGloTrack))))
        (prefixStop rCon) (prefixStop rStk) ω =
      prefixStop rAll ω := fun ω => by
    unfold globalStop
    rw [hGloEq ω]
    exact (prefixStop_or4_eq_globalStop rExt rGloTrack rCon rStk ω).symm
  have h1 : μ.probOf (fun ω => prefixStop rExt ω ≤ N ∧ prefixStop rExt ω =
        globalStop (prefixStop rExt)
          (prefixStop (orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
            (orFailureRule (ruleGloBand1Slack spec)
              (orFailureRule (ruleGloTargetLeOne spec) rGloTrack))))
          (prefixStop rCon) (prefixStop rStk) ω) ≤
      μ.probOf (fun ω => prefixStop rExt ω ≤ N ∧ prefixStop rExt ω ≤ prefixStop rAll ω) :=
    μ.probOf_mono fun ω ⟨hN, hEq⟩ => ⟨hN, by rw [hIEq ω] at hEq; exact hEq.le⟩
  have h2 : μ.probOf (fun ω =>
        prefixStop (orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
          (orFailureRule (ruleGloBand1Slack spec)
            (orFailureRule (ruleGloTargetLeOne spec) rGloTrack))) ω ≤ N ∧
        prefixStop (orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
          (orFailureRule (ruleGloBand1Slack spec)
            (orFailureRule (ruleGloTargetLeOne spec) rGloTrack))) ω =
        globalStop (prefixStop rExt)
          (prefixStop (orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
            (orFailureRule (ruleGloBand1Slack spec)
              (orFailureRule (ruleGloTargetLeOne spec) rGloTrack))))
          (prefixStop rCon) (prefixStop rStk) ω) ≤
      μ.probOf (fun ω => prefixStop rGloTrack ω ≤ N ∧ prefixStop rGloTrack ω ≤ prefixStop rAll ω) :=
    μ.probOf_mono fun ω ⟨hN, hEq⟩ => by
      rw [hIEq ω, hGloEq ω] at hEq
      rw [hGloEq ω] at hN
      exact ⟨hN, hEq.le⟩
  have h3 : μ.probOf (fun ω => prefixStop rCon ω ≤ N ∧ prefixStop rCon ω =
        globalStop (prefixStop rExt)
          (prefixStop (orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
            (orFailureRule (ruleGloBand1Slack spec)
              (orFailureRule (ruleGloTargetLeOne spec) rGloTrack))))
          (prefixStop rCon) (prefixStop rStk) ω) ≤
      μ.probOf (fun ω => prefixStop rCon ω ≤ N ∧ prefixStop rCon ω ≤ prefixStop rAll ω) :=
    μ.probOf_mono fun ω ⟨hN, hEq⟩ => ⟨hN, by rw [hIEq ω] at hEq; exact hEq.le⟩
  have h4 : μ.probOf (fun ω => prefixStop rStk ω ≤ N ∧ prefixStop rStk ω =
        globalStop (prefixStop rExt)
          (prefixStop (orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
            (orFailureRule (ruleGloBand1Slack spec)
              (orFailureRule (ruleGloTargetLeOne spec) rGloTrack))))
          (prefixStop rCon) (prefixStop rStk) ω) ≤
      μ.probOf (fun ω => prefixStop rStk ω ≤ N ∧ prefixStop rStk ω ≤ prefixStop rAll ω) :=
    μ.probOf_mono fun ω ⟨hN, hEq⟩ => ⟨hN, by rw [hIEq ω] at hEq; exact hEq.le⟩
  dsimp only at hBase
  change μ.probOf (fun ω => (ω (Fin.last N)).aborted = true) ≤
      μ.probOf (fun ω => prefixStop rExt ω ≤ N ∧ prefixStop rExt ω =
        globalStop (prefixStop rExt)
          (prefixStop (orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
            (orFailureRule (ruleGloBand1Slack spec)
              (orFailureRule (ruleGloTargetLeOne spec) rGloTrack))))
          (prefixStop rCon) (prefixStop rStk) ω) +
      μ.probOf (fun ω =>
        prefixStop (orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
          (orFailureRule (ruleGloBand1Slack spec)
            (orFailureRule (ruleGloTargetLeOne spec) rGloTrack))) ω ≤ N ∧
        prefixStop (orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
          (orFailureRule (ruleGloBand1Slack spec)
            (orFailureRule (ruleGloTargetLeOne spec) rGloTrack))) ω =
        globalStop (prefixStop rExt)
          (prefixStop (orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
            (orFailureRule (ruleGloBand1Slack spec)
              (orFailureRule (ruleGloTargetLeOne spec) rGloTrack))))
          (prefixStop rCon) (prefixStop rStk) ω) +
      μ.probOf (fun ω => prefixStop rCon ω ≤ N ∧ prefixStop rCon ω =
        globalStop (prefixStop rExt)
          (prefixStop (orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
            (orFailureRule (ruleGloBand1Slack spec)
              (orFailureRule (ruleGloTargetLeOne spec) rGloTrack))))
          (prefixStop rCon) (prefixStop rStk) ω) +
      μ.probOf (fun ω => prefixStop rStk ω ≤ N ∧ prefixStop rStk ω =
        globalStop (prefixStop rExt)
          (prefixStop (orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
            (orFailureRule (ruleGloBand1Slack spec)
              (orFailureRule (ruleGloTargetLeOne spec) rGloTrack))))
          (prefixStop rCon) (prefixStop rStk) ω) at hBase
  linarith

/-- **EXACT CONCRETE FOUR-TAIL REALIZATION PACKAGE (`ConcretePaperFullFourTails`)**:
    Fixes the exact Section 4.1–4.3 kernel `concretePaperSpecFull` from `cert_M400_g2.5.txt` and
    reduces BOTH **Theorem 1.4** (`1 - o(1)` completion probability) AND verbatim **`PaperMainTarget`**
    (`∃ N, ∀ n ≥ N, ∃ S, GeneralPosition S ∧ 150003 * n ≤ 100000 * S.card`) SOLELY to supplying the
    four explicit prefix-adapted stopping rules `(rExt, rGloTrack, rCon, rStk)` whose first-failure
    probabilities sum to `o(1)` — ZERO `hNoAbort`, ZERO `hGloCoversEmpty`, ZERO auxiliary drift stops! -/
structure ConcretePaperFullFourTails where
  R0 : ℕ
  M_dir : ℕ
  RB2 : ℕ → ℕ
  C0 : ℝ
  uMax : ℝ
  eta1 : ℝ
  rExt : ∀ n : ℕ, FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ)))
  rGloTrack : ∀ n : ℕ, FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ)))
  rCon : ∀ n : ℕ, FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ)))
  rStk : ∀ n : ℕ, FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ)))
  N_track : ℕ
  hTrackImpliesNoEmpty : ∀ n ≥ N_track, ∀ (hn : 0 < n),
    ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      ¬ rGloTrack n k pref →
        ¬ ruleGloOpenLower (concretePaperSpecFull hn R0 M_dir (RB2 n) C0 uMax eta1)
            concreteEmptyThresh k pref
  hTrackImpliesSlack : ∀ n ≥ N_track, ∀ (hn : 0 < n),
    ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      ¬ rGloTrack n k pref →
        ¬ ruleGloBand1Slack (concretePaperSpecFull hn R0 M_dir (RB2 n) C0 uMax eta1) k pref
  hTrackImpliesTarget : ∀ n ≥ N_track, ∀ (hn : 0 < n),
    ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      ¬ rGloTrack n k pref →
        ¬ ruleGloTargetLeOne (concretePaperSpecFull hn R0 M_dir (RB2 n) C0 uMax eta1) k pref
  p_ext : ℕ → ℝ
  p_glo : ℕ → ℝ
  p_con : ℕ → ℝ
  p_stk : ℕ → ℝ
  hExtBound : ∀ n ≥ N_track, ∀ (hn : 0 < n),
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir (RB2 n) C0 uMax eta1
    let rAll := or4FailureRule (rExt n) (rGloTrack n) (rCon n) (rStk n)
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    μ.probOf (fun ω => prefixStop (rExt n) ω ≤ N ∧ prefixStop (rExt n) ω ≤ prefixStop rAll ω) ≤ p_ext n
  hGloBound : ∀ n ≥ N_track, ∀ (hn : 0 < n),
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir (RB2 n) C0 uMax eta1
    let rAll := or4FailureRule (rExt n) (rGloTrack n) (rCon n) (rStk n)
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    μ.probOf (fun ω => prefixStop (rGloTrack n) ω ≤ N ∧ prefixStop (rGloTrack n) ω ≤ prefixStop rAll ω) ≤ p_glo n
  hConBound : ∀ n ≥ N_track, ∀ (hn : 0 < n),
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir (RB2 n) C0 uMax eta1
    let rAll := or4FailureRule (rExt n) (rGloTrack n) (rCon n) (rStk n)
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    μ.probOf (fun ω => prefixStop (rCon n) ω ≤ N ∧ prefixStop (rCon n) ω ≤ prefixStop rAll ω) ≤ p_con n
  hStkBound : ∀ n ≥ N_track, ∀ (hn : 0 < n),
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir (RB2 n) C0 uMax eta1
    let rAll := or4FailureRule (rExt n) (rGloTrack n) (rCon n) (rStk n)
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    μ.probOf (fun ω => prefixStop (rStk n) ω ≤ N ∧ prefixStop (rStk n) ω ≤ prefixStop rAll ω) ≤ p_stk n
  hSumTendsto : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n ≥ N_ε,
    p_ext n + p_glo n + p_con n + p_stk n < ε

/-- **THEOREM 1.4 (`1 - o(1)` COMPLETION PROBABILITY DIRECTLY ON `concretePaperSpecFull`)**:
    Proves that for every `ε > 0` and all sufficiently large `n`, the concrete Section 4.1–4.3
    three-band lattice process `fullThreeBandKernel (concretePaperSpecFull ...)` completes all
    `⌊certMass * n⌋` steps without aborting with probability `> 1 - ε`! -/
theorem concretePaperSpecFull_thm14_prob_one (W : ConcretePaperFullFourTails) :
    ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n ≥ N_ε, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn W.R0 W.M_dir (W.RB2 n) W.C0 W.uMax W.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n W.R0)) N
      1 - ε < 1 - μ.probOf (fun ω => (ω (Fin.last N)).aborted = true) := by
  intro ε hε
  obtain ⟨N_sum, hN_sum⟩ := W.hSumTendsto ε hε
  refine ⟨max W.N_track N_sum, fun n hn hnPos => ?_⟩
  have hnT : W.N_track ≤ n := le_trans (le_max_left _ _) hn
  have hnS : N_sum ≤ n := le_trans (le_max_right _ _) hn
  have hAb := concretePaperSpecFull_prob_abort_le_four_paper_tails hnPos
    W.R0 W.M_dir (W.RB2 n) W.C0 W.uMax W.eta1
    (W.rExt n) (W.rGloTrack n) (W.rCon n) (W.rStk n)
    (W.hTrackImpliesNoEmpty n hnT hnPos)
    (W.hTrackImpliesSlack n hnT hnPos)
    (W.hTrackImpliesTarget n hnT hnPos)
  have h1 := W.hExtBound n hnT hnPos
  have h2 := W.hGloBound n hnT hnPos
  have h3 := W.hConBound n hnT hnPos
  have h4 := W.hStkBound n hnT hnPos
  have hLt := hN_sum n hnS
  dsimp only at hAb h1 h2 h3 h4 ⊢
  linarith

/-- **VERBATIM `PaperMainTarget` DIRECTLY FROM `ConcretePaperFullFourTails`**:
    Exports `∃ N, ∀ n ≥ N, ∃ S, GeneralPosition S ∧ 150003 * n ≤ 100000 * S.card` directly from
    `concretePaperSpecFull_thm14_prob_one` + `f2_ge_of_fullThreeBandKernel_abort_lt_one` + `certMass_gt_target`! -/
theorem concretePaperSpecFull_paperMainTarget (W : ConcretePaperFullFourTails) :
    PaperMainTarget := by
  obtain ⟨N1, hN1⟩ := concretePaperSpecFull_thm14_prob_one W 1 zero_lt_one
  refine ⟨max N1 6000000, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn6 : 6000000 ≤ n := le_trans (le_max_right _ _) hn
  have hnPos : 0 < n := by omega
  set N := Nat.floor (certMass * (n : ℝ))
  let spec := concretePaperSpecFull hnPos W.R0 W.M_dir (W.RB2 n) W.C0 W.uMax W.eta1
  have hProb := hN1 n hn1 hnPos
  have hAbort : (markovPathSpace (fullThreeBandKernel spec)
      (initFullState n (PaperBand1LineIdx n W.R0)) N).probOf
      (fun ω => (ω (Fin.last N)).aborted = true) < 1 := by
    dsimp only at hProb; linarith
  obtain ⟨S, hGP, hCard⟩ := f2_ge_of_fullThreeBandKernel_abort_lt_one spec hAbort
  refine ⟨S, hGP, ?_⟩
  have hFloorLt : certMass * (n : ℝ) - 1 < (N : ℝ) := Nat.sub_one_lt_floor (certMass * (n : ℝ))
  have hn6R : (6000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
  have hCardEq : (S.card : ℝ) = (N : ℝ) := by exact_mod_cast hCard
  have hReal : (150003 : ℝ) * (n : ℝ) ≤ (100000 : ℝ) * (S.card : ℝ) := by
    rw [hCardEq]
    unfold certMass at hFloorLt
    linarith
  exact_mod_cast hReal

end NoThreeInLine.Closure

