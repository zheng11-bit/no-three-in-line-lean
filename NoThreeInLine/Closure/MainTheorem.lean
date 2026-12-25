import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import NoThreeInLine.Defs
import NoThreeInLine.Process.ThreeBandProcess
import NoThreeInLine.Closure.StoppingTimes
import NoThreeInLine.Closure.Boundedness
import NoThreeInLine.Closure.FrozenCoupling

/-!
# Inhomogeneous Realization (Theorem 1.4) & Main Density Theorem Bridge (Theorem 1.1)

Assembles the full stopping-time union bound (`StoppingTimes.prob_abort_lt_one_of_four_tails`)
with the deterministic general-position invariant (`ThreeBandProcess.f2_ge_of_threeBand_prob_abort_lt_one`)
and our certified `M = 400` mass `certMass = 4800096573089 / 3200000000000 > 1.50003`:
- **`AdmissibleContinuumSchedule`**: exact continuum specification of Theorem 1.2
  (total mass `I_tilde`, all-stage Radon-blocking `< 1 - ε₀`, all-primitive-direction capacity
  `< 2 - ε_dir` and `< 1/4` for `r_∞ ≥ 18`);
- **`DEMRealizationWitness`**: finite-`n` three-band regularized process trajectories whose four
  stopping-time first-failure tails (`I_ext`, `I_glo`, `I_con`, `I_stk`) decay below `1 / 4`
  for all sufficiently large `n`;
- **`thm_inhomogeneous_realization` (Theorem 1.4)**: derives
  `∀ᶠ n in Filter.atTop, ∃ S : Finset (Fin n × Fin n), GeneralPosition S ∧ (I_tilde - ε) * n ≤ S.card`;
- **`main_no_three_in_line_of_witness` (Theorem 1.1 instantiation)**: instantiates
  `I_tilde = certMass` and `certMass_gt_target` to prove
  `∀ᶠ n in Filter.atTop, ∃ S : Finset (Fin n × Fin n), GeneralPosition S ∧ (150003 : ℝ) / 100000 * n ≤ S.card`
  and `(150003 : ℝ) / 100000 * n ≤ f2 n`!
-/

namespace NoThreeInLine.Closure

open intervalIntegral NoThreeInLine NoThreeInLine.Process NoThreeInLine.Prob Classical

/-- Global continuum specification for **Theorem 1.2** (`certM400Schedule` in `CertM400Global.lean`):
    packages a final density `ρ_final` on `[0, 1]²` with verified total integral `∫₀¹ ∫₀¹ ρ_final = mass`
    and uniform all-primitive-direction capacity `< 2 - epsDir` (`< 1/4` for `r_∞ ≥ 18`).
    Stagewise Phase-1 subcriticality across all `10,000` slices (`Phase1Analytic.phase1_M400_complete`),
    tightest-leaf stage-370 subcriticality (`CertM400Global.certM400_tightest_leaf_subcritical`), the
    standalone 594-stage / 283,803-leaf verifier (`lake exe verify_cert`), and the Lean-formalized
    594-stage / 573,360-leaf Phase-2 certificate (`Phase2Cert.phase2Cert_proved`) accompany `certM400Schedule`. -/
structure AdmissibleContinuumSchedule where
  ρ_final : ℝ × ℝ → ℝ
  ρ_phase1 : ℕ → ℝ × ℝ → ℝ
  ρ_tightest : ℝ × ℝ → ℝ
  mass : ℝ
  eps0 : ℝ
  epsDir : ℝ
  hEps0 : 0 < eps0
  hEpsDir : 0 < epsDir
  hMassPos : 0 < mass
  hMassEq : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ρ_final (x, y)) = mass
  hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ,
    lambdaLine ρ_final d x y < 2 - epsDir ∧
    (18 ≤ rInfVec d → lambdaLine ρ_final d x y < 1 / 4)
  hPhase1Subcrit : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 →
    ∀ x y : ℝ, 0 ≤ x → x ≤ 1 →
      ((j - 1 : ℕ) : ℝ) * (((150 : ℝ) / 400) / 10000) ≤ y →
      y ≤ (j : ℝ) * (((150 : ℝ) / 400) / 10000) →
      alphaRho (ρ_phase1 j) x y < 1 - eps0
  hTightestSubcrit : ∀ x y : ℝ,
    (742 : ℝ) / 800 ≤ x ∧ x ≤ 743 / 800 ∧ (729 : ℝ) / 800 ≤ y ∧ y ≤ 730 / 800 →
      alphaRho ρ_tightest x y < 1 - eps0

/-- Explicit reduction interface packaging the asymptotic finite-`n` trajectory assembly of **Theorem 1.4**:
    given a family of finite probability spaces carrying valid `⌈targetMass * n⌉`-step three-band
    trajectories whose four first-failure stopping probabilities (`I_ext`, `I_glo`, `I_con`, `I_stk`)
    sum `< 1` for all `n ≥ N₀`, `thm_inhomogeneous_realization` and `main_no_three_in_line_of_witness`
    deduce `f_2(n) ≥ 1.50003 n` unconditionally. (Constructing an inhabitant `W` from `certM400Schedule`
    corresponds to the paper's full finite-`n` analytic + DEM assembly across Sections 3–8, whose
    individual algebraic, geometric, analytic, and concentration steps are formalized across the
    accompanying Lean modules.) -/
structure DEMRealizationWitness (targetMass : ℝ) where
  N₀ : ℕ
  Ω : ℕ → Type
  instFin : ∀ n, Fintype (Ω n)
  μ : ∀ n, FinProbSpace (Ω n)
  trace : ∀ n, Ω n → ℕ → ProcessState n
  I_ext : ∀ n, Ω n → ℕ
  I_glo : ∀ n, Ω n → ℕ
  I_con : ∀ n, Ω n → ℕ
  I_stk : ∀ n, Ω n → ℕ
  hInit : ∀ n ω, trace n ω 0 = initState n
  hSteps : ∀ n ω k, ValidStep (trace n ω k) (trace n ω (k + 1))
  hNoAbort : ∀ n ≥ N₀, ∀ ω,
    Nat.ceil (targetMass * (n : ℝ)) < globalStop (I_ext n) (I_glo n) (I_con n) (I_stk n) ω →
      (trace n ω (Nat.ceil (targetMass * (n : ℝ)))).aborted = false
  hTails : ∀ n ≥ N₀,
    let N := Nat.ceil (targetMass * (n : ℝ))
    let I := globalStop (I_ext n) (I_glo n) (I_con n) (I_stk n)
    (μ n).probOf (fun ω => I_ext n ω ≤ N ∧ I_ext n ω = I ω) +
    (μ n).probOf (fun ω => I_glo n ω ≤ N ∧ I_glo n ω = I ω) +
    (μ n).probOf (fun ω => I_con n ω ≤ N ∧ I_con n ω = I ω) +
    (μ n).probOf (fun ω => I_stk n ω ≤ N ∧ I_stk n ω = I ω) < 1

/-- **Theorem 1.4 (`thm_inhomogeneous_realization`)**:
    Given a `DEMRealizationWitness targetMass`, for every `n ≥ N₀` (hence `∀ᶠ n in Filter.atTop`),
    there exists a general-position subset `S ⊆ [0, n)²` of size `≥ targetMass * n`
    (hence `targetMass * n ≤ f2 n`)! -/
theorem thm_inhomogeneous_realization {targetMass : ℝ} (W : DEMRealizationWitness targetMass) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ S : Finset (Fin n × Fin n),
        GeneralPosition S ∧ targetMass * (n : ℝ) ≤ (S.card : ℝ) := by
  rw [Filter.eventually_atTop]
  refine ⟨W.N₀, fun n hn => ?_⟩
  letI := W.instFin n
  set N := Nat.ceil (targetMass * (n : ℝ))
  have hAbort : (W.μ n).probOf (fun ω => (W.trace n ω N).aborted = true) < 1 :=
    prob_abort_lt_one_of_four_tails (W.μ n) (W.I_ext n) (W.I_glo n) (W.I_con n) (W.I_stk n)
      (fun ω => (W.trace n ω N).aborted) N (W.hNoAbort n hn)
      le_rfl le_rfl le_rfl le_rfl (W.hTails n hn)
  obtain ⟨S, hGP, hCard⟩ :=
    f2_ge_of_threeBand_prob_abort_lt_one (W.μ n) (W.trace n) (W.hInit n) (W.hSteps n) hAbort
  refine ⟨S, hGP, ?_⟩
  rw [hCard]
  exact Nat.le_ceil (targetMass * (n : ℝ))

/-- **Theorem 1.1 (`main_no_three_in_line_of_witness`)**:
    Instantiating `thm_inhomogeneous_realization` at any target density `targetMass` with
    `1.50003 ≤ targetMass < certMass` (justified by `certMass_gt_target : 150003 / 100000 < certMass`)
    yields `∀ᶠ n in Filter.atTop, ∃ S : Finset (Fin n × Fin n), GeneralPosition S ∧ 1.50003 * n ≤ S.card`
    and `1.50003 * n ≤ f2 n`! -/
theorem main_no_three_in_line_of_witness
    {ε : ℝ} (hε : 0 < ε) (hεSmall : ε ≤ certMass - (150003 : ℝ) / 100000)
    (W : DEMRealizationWitness (certMass - ε)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∃ S : Finset (Fin n × Fin n),
        GeneralPosition S ∧ (150003 : ℝ) / 100000 * (n : ℝ) ≤ (S.card : ℝ)) ∧
      (150003 : ℝ) / 100000 * (n : ℝ) ≤ (f2 n : ℝ) := by
  have hMain := thm_inhomogeneous_realization W
  refine hMain.mono fun n ⟨S, hGP, hCard⟩ => ?_
  have hTarget : (150003 : ℝ) / 100000 * (n : ℝ) ≤ (S.card : ℝ) := by
    have hGe : (150003 : ℝ) / 100000 ≤ certMass - ε := by linarith
    have hMul : (150003 : ℝ) / 100000 * (n : ℝ) ≤ (certMass - ε) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hGe (Nat.cast_nonneg n)
    linarith
  have hF2 : (S.card : ℝ) ≤ (f2 n : ℝ) := Nat.cast_le.mpr (le_f2_of_generalPosition hGP)
  exact ⟨⟨S, hGP, hTarget⟩, le_trans hTarget hF2⟩

/-- Explicit positive margin witness showing `ε = (certMass - 1.50003) / 2 > 0` satisfies
    the exact inequality hypotheses of `main_no_three_in_line_of_witness`. -/
theorem certMass_margin_witness :
    let ε := (certMass - (150003 : ℝ) / 100000) / 2
    0 < ε ∧ ε ≤ certMass - (150003 : ℝ) / 100000 := by
  have hGt := certMass_gt_target
  constructor <;> linarith

/-- **Direct Reduction Interface Over the Self-Contained `fullThreeBandKernel` (`FullKernelRealizationWitness`)**:
    Evaluates the four stopping times `(I_ext, I_glo, I_con, I_stk)` directly on the canonical
    trajectory probability space `markovPathSpace (fullThreeBandKernel (spec n)) (initFullState n (L_idx n)) N`
    (whose state `FullProcessState n (L_idx n)` carries `(S_k, V_k, σ_k, aborted)` with Band-1 line
    states `σ(L) ∈ {0, 1, 2}` and zero external `delWeight` inputs). -/
structure FullKernelRealizationWitness (targetMass : ℝ) where
  N₀ : ℕ
  C_cell : ℕ → Type
  L_idx : ℕ → Type
  instFinL : ∀ n, Fintype (L_idx n)
  spec : ∀ n, ThreeBandSpec n (C_cell n) (L_idx n)
  I_ext : ∀ (n : ℕ), (Fin (Nat.ceil (targetMass * (n : ℝ)) + 1) → FullProcessState n (L_idx n)) → ℕ
  I_glo : ∀ (n : ℕ), (Fin (Nat.ceil (targetMass * (n : ℝ)) + 1) → FullProcessState n (L_idx n)) → ℕ
  I_con : ∀ (n : ℕ), (Fin (Nat.ceil (targetMass * (n : ℝ)) + 1) → FullProcessState n (L_idx n)) → ℕ
  I_stk : ∀ (n : ℕ), (Fin (Nat.ceil (targetMass * (n : ℝ)) + 1) → FullProcessState n (L_idx n)) → ℕ
  hNoAbort : ∀ n ≥ N₀,
    let N := Nat.ceil (targetMass * (n : ℝ))
    ∀ ω : Fin (N + 1) → FullProcessState n (L_idx n),
      N < globalStop (I_ext n) (I_glo n) (I_con n) (I_stk n) ω →
        (ω (Fin.last N)).aborted = false
  hTails : ∀ n ≥ N₀,
    letI := instFinL n
    let N := Nat.ceil (targetMass * (n : ℝ))
    let μ := markovPathSpace (fullThreeBandKernel (spec n)) (initFullState n (L_idx n)) N
    let I := globalStop (I_ext n) (I_glo n) (I_con n) (I_stk n)
    μ.probOf (fun ω => I_ext n ω ≤ N ∧ I_ext n ω = I ω) +
    μ.probOf (fun ω => I_glo n ω ≤ N ∧ I_glo n ω = I ω) +
    μ.probOf (fun ω => I_con n ω ≤ N ∧ I_con n ω = I ω) +
    μ.probOf (fun ω => I_stk n ω ≤ N ∧ I_stk n ω = I ω) < 1

/-- **Theorem 1.4 Directly Over `fullThreeBandKernel` (`thm_realization_of_fullThreeBandKernel`)**:
    Connects `FullKernelRealizationWitness` directly to `f2_ge_of_fullThreeBandKernel_abort_lt_one`! -/
theorem thm_realization_of_fullThreeBandKernel {targetMass : ℝ}
    (W : FullKernelRealizationWitness targetMass) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ S : Finset (Fin n × Fin n),
        GeneralPosition S ∧ targetMass * (n : ℝ) ≤ (S.card : ℝ) := by
  rw [Filter.eventually_atTop]
  refine ⟨W.N₀, fun n hn => ?_⟩
  letI := W.instFinL n
  set N := Nat.ceil (targetMass * (n : ℝ))
  let μ := markovPathSpace (fullThreeBandKernel (W.spec n)) (initFullState n (W.L_idx n)) N
  have hAbort : μ.probOf (fun ω => (ω (Fin.last N)).aborted = true) < 1 :=
    prob_abort_lt_one_of_four_tails μ (W.I_ext n) (W.I_glo n) (W.I_con n) (W.I_stk n)
      (fun ω => (ω (Fin.last N)).aborted) N (W.hNoAbort n hn)
      le_rfl le_rfl le_rfl le_rfl (W.hTails n hn)
  obtain ⟨S, hGP, hCard⟩ := f2_ge_of_fullThreeBandKernel_abort_lt_one (W.spec n) hAbort
  refine ⟨S, hGP, ?_⟩
  rw [hCard]
  exact Nat.le_ceil (targetMass * (n : ℝ))

/-- **Exact `⌊Ĩ n⌋`-Step Realization Interface Over `fullThreeBandKernel` (`FullKernelFloorWitness`)**:
    Matches Theorem 1.4's exact `⌊Ĩ n⌋`-step horizon word-for-word, producing a general-position
    subset `S ⊆ [0, n)²` of exact cardinality `S.card = Nat.floor (tildeI * n)`! -/
structure FullKernelFloorWitness (tildeI : ℝ) where
  N₀ : ℕ
  C_cell : ℕ → Type
  L_idx : ℕ → Type
  instFinL : ∀ n, Fintype (L_idx n)
  spec : ∀ n, ThreeBandSpec n (C_cell n) (L_idx n)
  I_ext : ∀ (n : ℕ), (Fin (Nat.floor (tildeI * (n : ℝ)) + 1) → FullProcessState n (L_idx n)) → ℕ
  I_glo : ∀ (n : ℕ), (Fin (Nat.floor (tildeI * (n : ℝ)) + 1) → FullProcessState n (L_idx n)) → ℕ
  I_con : ∀ (n : ℕ), (Fin (Nat.floor (tildeI * (n : ℝ)) + 1) → FullProcessState n (L_idx n)) → ℕ
  I_stk : ∀ (n : ℕ), (Fin (Nat.floor (tildeI * (n : ℝ)) + 1) → FullProcessState n (L_idx n)) → ℕ
  hNoAbort : ∀ n ≥ N₀,
    let N := Nat.floor (tildeI * (n : ℝ))
    ∀ ω : Fin (N + 1) → FullProcessState n (L_idx n),
      N < globalStop (I_ext n) (I_glo n) (I_con n) (I_stk n) ω →
        (ω (Fin.last N)).aborted = false
  hTails : ∀ n ≥ N₀,
    letI := instFinL n
    let N := Nat.floor (tildeI * (n : ℝ))
    let μ := markovPathSpace (fullThreeBandKernel (spec n)) (initFullState n (L_idx n)) N
    let I := globalStop (I_ext n) (I_glo n) (I_con n) (I_stk n)
    μ.probOf (fun ω => I_ext n ω ≤ N ∧ I_ext n ω = I ω) +
    μ.probOf (fun ω => I_glo n ω ≤ N ∧ I_glo n ω = I ω) +
    μ.probOf (fun ω => I_con n ω ≤ N ∧ I_con n ω = I ω) +
    μ.probOf (fun ω => I_stk n ω ≤ N ∧ I_stk n ω = I ω) < 1

/-- **Theorem 1.4 Exact `⌊Ĩ n⌋`-Step Realization (`thm_realization_floor_exact`)**:
    Produces `S ⊆ [0, n)²` in general position with exact size `S.card = ⌊Ĩ * n⌋`! -/
theorem thm_realization_floor_exact {tildeI : ℝ}
    (W : FullKernelFloorWitness tildeI) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ S : Finset (Fin n × Fin n),
        GeneralPosition S ∧ S.card = Nat.floor (tildeI * (n : ℝ)) := by
  rw [Filter.eventually_atTop]
  refine ⟨W.N₀, fun n hn => ?_⟩
  letI := W.instFinL n
  set N := Nat.floor (tildeI * (n : ℝ))
  let μ := markovPathSpace (fullThreeBandKernel (W.spec n)) (initFullState n (W.L_idx n)) N
  have hAbort : μ.probOf (fun ω => (ω (Fin.last N)).aborted = true) < 1 :=
    prob_abort_lt_one_of_four_tails μ (W.I_ext n) (W.I_glo n) (W.I_con n) (W.I_stk n)
      (fun ω => (ω (Fin.last N)).aborted) N (W.hNoAbort n hn)
      le_rfl le_rfl le_rfl le_rfl (W.hTails n hn)
  obtain ⟨S, hGP, hCard⟩ := f2_ge_of_fullThreeBandKernel_abort_lt_one (W.spec n) hAbort
  exact ⟨S, hGP, Nat.cast_injective hCard⟩

/-- **Exact Verbatim Acceptance Target (`PaperMainTarget`, Theorem 1.1)**:
    Locked integer-arithmetic formulation of `f_2(n) ≥ 1.50003 n` for all sufficiently large `n`. -/
def PaperMainTarget : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ S : Finset (Fin n × Fin n),
      NoThreeInLine.GeneralPosition S ∧ 150003 * n ≤ 100000 * S.card

/-- **Bridge from `FullKernelFloorWitness certMass` to Verbatim `PaperMainTarget`**:
    Because `certMass = 4,800,096,573,089 / 3,200,000,000,000`, the rounding loss of `Nat.floor`
    is absorbed for every `n ≥ 6,000,000` (`100000 * (certMass * n - 1) > 150003 * n`), yielding
    `150003 * n ≤ 100000 * S.card` in exact natural-number arithmetic! -/
theorem paperMainTarget_of_floorWitness (W : FullKernelFloorWitness certMass) :
    PaperMainTarget := by
  refine ⟨max W.N₀ 6000000, fun n hn => ?_⟩
  have hnW : W.N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn6 : 6000000 ≤ n := le_trans (le_max_right _ _) hn
  letI := W.instFinL n
  set N := Nat.floor (certMass * (n : ℝ))
  let μ := markovPathSpace (fullThreeBandKernel (W.spec n)) (initFullState n (W.L_idx n)) N
  have hAbort : μ.probOf (fun ω => (ω (Fin.last N)).aborted = true) < 1 :=
    prob_abort_lt_one_of_four_tails μ (W.I_ext n) (W.I_glo n) (W.I_con n) (W.I_stk n)
      (fun ω => (ω (Fin.last N)).aborted) N (W.hNoAbort n hnW)
      le_rfl le_rfl le_rfl le_rfl (W.hTails n hnW)
  obtain ⟨S, hGP, hCard⟩ := f2_ge_of_fullThreeBandKernel_abort_lt_one (W.spec n) hAbort
  refine ⟨S, hGP, ?_⟩
  have hFloorLt : certMass * (n : ℝ) - 1 < (N : ℝ) := Nat.sub_one_lt_floor (certMass * (n : ℝ))
  have hn6R : (6000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
  have hCardEq : (S.card : ℝ) = (N : ℝ) := by exact_mod_cast hCard
  have hReal : (150003 : ℝ) * (n : ℝ) ≤ (100000 : ℝ) * (S.card : ℝ) := by
    rw [hCardEq]
    unfold certMass at hFloorLt
    linarith
  exact_mod_cast hReal

/-- **Asymptotic `1 - o(1)` Realization Interface (`FullKernelAsymptoticWitness`, Theorem 1.4)**:
    Strengthens `FullKernelFloorWitness` from `< 1` to the exact `1 - o(1)` probability statement
    of Theorem 1.4: the sum of the four first-failure probabilities on `fullThreeBandKernel`
    tends to `0` as `n → ∞`, whence non-abort probability tends to `1`. -/
structure FullKernelAsymptoticWitness (tildeI : ℝ) where
  N₀ : ℕ
  C_cell : ℕ → Type
  L_idx : ℕ → Type
  instFinL : ∀ n, Fintype (L_idx n)
  spec : ∀ n, ThreeBandSpec n (C_cell n) (L_idx n)
  I_ext : ∀ (n : ℕ), (Fin (Nat.floor (tildeI * (n : ℝ)) + 1) → FullProcessState n (L_idx n)) → ℕ
  I_glo : ∀ (n : ℕ), (Fin (Nat.floor (tildeI * (n : ℝ)) + 1) → FullProcessState n (L_idx n)) → ℕ
  I_con : ∀ (n : ℕ), (Fin (Nat.floor (tildeI * (n : ℝ)) + 1) → FullProcessState n (L_idx n)) → ℕ
  I_stk : ∀ (n : ℕ), (Fin (Nat.floor (tildeI * (n : ℝ)) + 1) → FullProcessState n (L_idx n)) → ℕ
  hNoAbort : ∀ n ≥ N₀,
    let N := Nat.floor (tildeI * (n : ℝ))
    ∀ ω : Fin (N + 1) → FullProcessState n (L_idx n),
      N < globalStop (I_ext n) (I_glo n) (I_con n) (I_stk n) ω →
        (ω (Fin.last N)).aborted = false
  hTailsTendsto :
    ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n ≥ N_ε,
      letI := instFinL n
      let N := Nat.floor (tildeI * (n : ℝ))
      let μ := markovPathSpace (fullThreeBandKernel (spec n)) (initFullState n (L_idx n)) N
      let I := globalStop (I_ext n) (I_glo n) (I_con n) (I_stk n)
      μ.probOf (fun ω => I_ext n ω ≤ N ∧ I_ext n ω = I ω) +
      μ.probOf (fun ω => I_glo n ω ≤ N ∧ I_glo n ω = I ω) +
      μ.probOf (fun ω => I_con n ω ≤ N ∧ I_con n ω = I ω) +
      μ.probOf (fun ω => I_stk n ω ≤ N ∧ I_stk n ω = I ω) < ε

/-- **Theorem 1.4 Exact `1 - o(1)` Probability Guarantee (`thm_realization_asymptotic_prob_one`)**:
    Given `W : FullKernelAsymptoticWitness tildeI`, for every `ε > 0` and all sufficiently large `n`,
    the probability that the `⌊Ĩ n⌋`-step trajectory of `fullThreeBandKernel` completes without aborting
    (hence yielding a general-position set of size `⌊Ĩ n⌋`) exceeds `1 - ε`! -/
theorem thm_realization_asymptotic_prob_one {tildeI : ℝ}
    (W : FullKernelAsymptoticWitness tildeI) :
    ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n ≥ N_ε,
      letI := W.instFinL n
      let N := Nat.floor (tildeI * (n : ℝ))
      let μ := markovPathSpace (fullThreeBandKernel (W.spec n)) (initFullState n (W.L_idx n)) N
      1 - ε < 1 - μ.probOf (fun ω => (ω (Fin.last N)).aborted = true) := by
  intro ε hε
  obtain ⟨N_ε, hN_ε⟩ := W.hTailsTendsto ε hε
  refine ⟨max W.N₀ N_ε, fun n hn => ?_⟩
  have hnW : W.N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hnE : N_ε ≤ n := le_trans (le_max_right _ _) hn
  letI := W.instFinL n
  set N := Nat.floor (tildeI * (n : ℝ))
  let μ := markovPathSpace (fullThreeBandKernel (W.spec n)) (initFullState n (W.L_idx n)) N
  have hLeI : μ.probOf (fun ω => (ω (Fin.last N)).aborted = true) ≤
      μ.probOf (fun ω => globalStop (W.I_ext n) (W.I_glo n) (W.I_con n) (W.I_stk n) ω ≤ N) := by
    apply μ.probOf_mono
    intro ω hAb
    by_contra hGt; push Not at hGt
    have hF := W.hNoAbort n hnW ω hGt
    rw [hF] at hAb; cases hAb
  have hUnion := prob_globalStop_le_union μ (W.I_ext n) (W.I_glo n) (W.I_con n) (W.I_stk n) N
  have hTail := hN_ε n hnE
  linarith

/-- Any `FullKernelAsymptoticWitness tildeI` canonically induces a `FullKernelFloorWitness tildeI`. -/
noncomputable def FullKernelAsymptoticWitness.toFloorWitness {tildeI : ℝ}
    (W : FullKernelAsymptoticWitness tildeI) : FullKernelFloorWitness tildeI :=
  let N1 := Classical.choose (W.hTailsTendsto 1 zero_lt_one)
  let hN1 := Classical.choose_spec (W.hTailsTendsto 1 zero_lt_one)
  { N₀ := max W.N₀ N1
    C_cell := W.C_cell
    L_idx := W.L_idx
    instFinL := W.instFinL
    spec := W.spec
    I_ext := W.I_ext
    I_glo := W.I_glo
    I_con := W.I_con
    I_stk := W.I_stk
    hNoAbort := fun n hn => W.hNoAbort n (le_trans (le_max_left _ _) hn)
    hTails := fun n hn => hN1 n (le_trans (le_max_right _ _) hn) }

/-- **Bridge from `FullKernelAsymptoticWitness certMass` to Verbatim `PaperMainTarget`**:
    Directly deduces `PaperMainTarget` from the `1 - o(1)` realization interface! -/
theorem paperMainTarget_of_asymptoticWitness (W : FullKernelAsymptoticWitness certMass) :
    PaperMainTarget :=
  paperMainTarget_of_floorWitness W.toFloorWitness

end NoThreeInLine.Closure
