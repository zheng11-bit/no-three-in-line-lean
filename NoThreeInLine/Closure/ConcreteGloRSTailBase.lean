import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloRSOsc

/-!
# Concrete `I_glo` Sharp-Variance Engines, Live Low-Slope Line Packing & Weighted Oscillation Supermartingale (`ConcreteGloRSTailBase`)

Provides the core probabilistic and deterministic building blocks for `ConcreteGloRSTail` with
**ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Sharp-Variance Truncated Engines**:
   - `concretePaperSpecFull_prodMetzler_truncated_firstFailure_tail_var`: upgrades the quadratic-variation
     cap of `ConcreteGloRSDischarge.concretePaperSpecFull_prodMetzler_truncated_firstFailure_tail`
     from `max 1 N * (2 * B_norm)^2` to `max 1 N * (B_norm * A_step)` via `centeredTruncation_variance_le`
     and `goodPart^2 ≤ B_norm * |normDiff|`;
   - `concretePaperSpecFull_scalarSupermart_truncated_firstFailure_tail_var`: scalar one-sided damped
     supermartingale truncated Freedman engine (`d_k = exp(-k * d_step) ∈ [1/2, 1]`, ZERO `2^D` matrix).
2. **All-Live-Cell Low-Slope Line Open-Count Rules (`ruleExtBand1LiveOpen`, `ruleExtBand2CornerGrazingLive`)**:
   - `band23KillerSet_inter_band1Line_subset`: for ANY Band-1 line `l` (`rInf ≤ R0 ≤ RB2`),
     `band23KillerSet u ∩ band23KillerSet v ⊆ {u, v} ∪ allFourCycleMidpoints R0` (ZERO collinear overlap,
     ZERO `n^{0.00001 ε₀}` Band-2 loss!);
   - `concretePaperSpecFull_band1LiveOpen_firstFailure_tail`: super-polynomial `(1/4)^s` tail via
     `fullThreeBandKernel_allOpen_band23_retained_prob_le`;
   - `concretePaperSpecFull_band2CornerGrazingLive_firstFailure_tail`: all-live-cell upgrade of
     `ruleExtBand2CornerGrazing` via `concretePaperSpecFull_mixed_packing_tail_sharp`.
3. **Deterministic Cell Deletion Bound & Weighted Oscillation Supermartingale (`ruleGloOscWeight`)**:
   - `stepFromCoins_cell_openSet_del_card_le`: exact 6-way decomposition of `|(st.openSet \ st'.openSet) ∩ C|`;
   - `concretePaperSpecFull_weightedOpenSum_oneStep_drift`: exact one-step drift and `L¹`-increment
     bound for any nonnegative weight `W` on `st.openSet ∩ cellPts c`;
   - `EgloOscWtIdx`, `egloOscWeightFn`, `egloOscWeightSum`, `ruleGloOscWeight`, and
     `concretePaperSpecFull_oscWeight_firstFailure_tail`.
4. **Exact Character Trig Shift & `qSl` Inverse-Step Taylor Helpers**:
   - `egloCharWeight_shift_cos_sin`: exact `cos`/`sin` shift decomposition matching `egloT2Hat`/`egloT1Hat`;
   - `concreteQSlHatGen_inv_step_sub_err`, `concreteQSlHatGen_prod2_inv_step_sub_err`,
     `concreteQSlHatGen_prod3_inv_step_sub_err`.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Sharp-Variance Truncated Engines (`Var(G) ≤ B_norm * A_step`) -/

set_option maxHeartbeats 800000 in
/-- **SHARP-VARIANCE UNIFIED POLYMORPHIC TRUNCATED PRODUCT-METZLER–DOOB FIRST-FAILURE TAIL**:
    Upgrades `concretePaperSpecFull_prodMetzler_truncated_firstFailure_tail` by replacing the crude
    variance cap `max 1 N * (2 * B_norm)^2` with the sharp `max 1 N * (B_norm * A_step)` using
    `centeredTruncation_variance_le` and `goodPart^2 ≤ B_norm * |normDiff|`! -/
theorem concretePaperSpecFull_prodMetzler_truncated_firstFailure_tail_var
    (p : ScheduleBase) {n M_dir RB2 : ℕ} (hn3 : 3 ≤ n)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))))
    {ι D : Type*} [Fintype ι] [Fintype D] [DecidableEq D]
    (isLive : ι → Prop)
    (T_exit : ι → ℕ)
    (X : ι → (D → Bool) → (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ)
    (qDen : ι → ℕ → ℝ)
    (rRate : ι → ℕ → D → ℝ)
    {c_bar Scale c_drift R_tot qDen_min B_norm A_step M_abs lam R_F p_bad : ℝ}
    (hcBarPos : 0 < c_bar) (hScalePos : 0 < Scale)
    (hcDrift0 : 0 ≤ c_drift) (hcDrift : c_drift ≤ (6 / 10 : ℝ) * p.c0)
    (hqDenPos : ∀ r k, 0 < qDen r k)
    (hqDenMinPos : 0 < qDen_min) (hBnormPos : 0 < B_norm) (hAstepPos : 0 < A_step)
    (hMabs0 : 0 ≤ M_abs) (hLamPos : 0 < lam) (hpBad0 : 0 ≤ p_bad)
    (hRatio :
      let N := Nat.floor (certMass * (n : ℝ))
      R_F * (2 * (max 1 (N : ℝ) * (B_norm * A_step) + (2 * B_norm) * lam / 3)) ≤ lam ^ 2)
    (hQDenLo : ∀ r, isLive r → ∀ j < Nat.floor (certMass * (n : ℝ)), j + 1 ≤ T_exit r →
      qDen_min ≤ qDen r (j + 1))
    (hRates : ∀ r, isLive r → ∀ j < Nat.floor (certMass * (n : ℝ)),
      (∀ d : D, 0 ≤ rRate r j d) ∧ (∑ d : D, rRate r j d ≤ 1))
    (hRateSum : ∀ r, isLive r →
      (∑ j ∈ Finset.range (Nat.floor (certMass * (n : ℝ))), ∑ d : D, rRate r j d) ≤ R_tot)
    (hInitAndMart :
      let N := Nat.floor (certMass * (n : ℝ))
      let bias : ℝ := (N : ℝ) * (M_abs / qDen_min) * p_bad
      ∀ r, isLive r →
        ∀ ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0),
        0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1))
              (initFullState n (PaperBand1LineIdx n p.R0)) N).prob ω →
        (∑ σ : D → Bool, |X r σ 0 (pathPrefix ω 0) / qDen r 0|) +
        (1 + 2 * R_tot) * ((Fintype.card (D → Bool) : ℝ) * (lam + bias)) ≤
          (1 / 2 : ℝ) * c_bar * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * Scale)
    (hRawAbs : ∀ r, isLive r → ∀ σ : D → Bool, ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      ∀ ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n p.R0),
      |X r σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) -
       X r σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩)| ≤ M_abs)
    (hCondBad : ∀ r, isLive r → ∀ σ : D → Bool, ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      ∀ ω, j < prefixStop (ruleOrCut rStop (T_exit r)) ω →
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
      let rawDiff := fun ω' =>
        X r σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
        X r σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩)
      μ.condExp ℱ j (badIndicator (fun ω' => B_norm < |(1 / qDen r (j + 1)) * rawDiff ω'|)) ω ≤ p_bad)
    (hCondAbs : ∀ r, isLive r → ∀ σ : D → Bool, ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      ∀ ω, j < prefixStop (ruleOrCut rStop (T_exit r)) ω →
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
      let rawDiff := fun ω' =>
        X r σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
        X r σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩)
      μ.condExp ℱ j (fun ω' => |(1 / qDen r (j + 1)) * rawDiff ω'|) ω ≤ A_step)
    (hStepDrift : ∀ r, isLive r → ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      j ≤ T_exit r → ∀ ω, j < prefixStop rStop ω →
      0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1))
            (initFullState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω →
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
      let e : ℕ → (D → Bool) → ℝ := fun t τ =>
        if ht : t ≤ N then X r τ ⟨t, Nat.lt_succ_of_le ht⟩ (pathPrefix ω ⟨t, Nat.lt_succ_of_le ht⟩) / qDen r t else 0
      (∑ σ : D → Bool,
        |((1 / qDen r (j + 1)) *
            μ.condExp ℱ j (fun ω' =>
              X r σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
              X r σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩)) ω +
          (1 / qDen r (j + 1) - 1 / qDen r j) *
            X r σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩)) -
          (metzlerOp (rRate r j) (e j) σ - e j σ)|) ≤
        c_drift * c_bar * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * Scale) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let rFail : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N := fun k pref =>
      ∃ r : ι, isLive r ∧ k.1 ≤ T_exit r ∧
        qDen r k.1 * (c_bar * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * Scale) <
          ∑ σ : D → Bool, |X r σ k pref|
    μ.probOf (fun ω => prefixStop rFail ω ≤ N ∧ prefixStop rFail ω ≤ prefixStop rStop ω) ≤
      2 * (Fintype.card ι : ℝ) * (Fintype.card (D → Bool) : ℝ) * Real.exp (-R_F) +
      (Fintype.card ι : ℝ) * (Fintype.card (D → Bool) : ℝ) * ((N : ℝ) * p_bad) := by
  intro hn N spec μ rFail
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
  let V_max : ℝ := max 1 (N : ℝ) * (B_norm * A_step)
  have hVpos : 0 < V_max := by
    dsimp only [V_max]
    have h1 : (0 : ℝ) < max 1 (N : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  let bias : ℝ := (N : ℝ) * (M_abs / qDen_min) * p_bad
  let EvR : ι → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → Prop := fun r ω =>
    isLive r ∧ ∃ k : ℕ, ∃ hkN : k ≤ N, k ≤ T_exit r ∧ k ≤ prefixStop rStop ω ∧
      qDen r k * (c_bar * (egloEClock p n k) ^ ((6 : ℝ) / 5) * Scale) <
        ∑ σ : D → Bool, |X r σ ⟨k, Nat.lt_succ_of_le hkN⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_le hkN⟩)|
  have hSubUnion : μ.probOf (fun ω => prefixStop rFail ω ≤ N ∧ prefixStop rFail ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => ∃ r : ι, EvR r ω) := by
    refine μ.probOf_mono ?_
    rintro ω ⟨hLeN, hLeStop⟩
    let k0 := prefixStop rFail ω
    have hF : rFail ⟨k0, Nat.lt_succ_of_le hLeN⟩ (pathPrefix ω ⟨k0, Nat.lt_succ_of_le hLeN⟩) :=
      ((firstFailure_eq_iff (fun j => rFail j (pathPrefix ω j)) ⟨k0, Nat.lt_succ_of_le hLeN⟩).mp rfl).1
    rcases hF with ⟨r, hLive, hkEx, hGt⟩
    exact ⟨r, hLive, k0, hLeN, hkEx, hLeStop, hGt⟩
  have hPerR : ∀ r : ι, μ.probOf (EvR r) ≤
      2 * (Fintype.card (D → Bool) : ℝ) * Real.exp (-R_F) +
      (Fintype.card (D → Bool) : ℝ) * ((N : ℝ) * p_bad) := by
    intro r
    by_cases hLive : isLive r
    · let rStopR := ruleOrCut rStop (T_exit r)
      let I_r := prefixStop rStopR
      have hIAdapt : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (j < I_r ω)) :=
        fun j hj => prefixStop_gt_isMeasurable hj.le rStopR
      let rawDiff : (D → Bool) → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ :=
        fun σ j ω =>
          if hj : j < N then
            X r σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            X r σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩)
          else 0
      let normDiff : (D → Bool) → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ :=
        fun σ j ω => (1 / qDen r (j + 1)) * rawDiff σ j ω
      let badR : (D → Bool) → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → Prop :=
        fun σ j ω => B_norm < |normDiff σ j ω|
      let Mt : (D → Bool) → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ :=
        fun σ k ω => ∑ j ∈ Finset.range k, centeredTruncation μ ℱ j (badR σ j) (normDiff σ j) ω
      let MtNeg : (D → Bool) → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ :=
        fun σ k ω => -Mt σ k ω
      have hMtStep : ∀ σ j ω, Mt σ (j + 1) ω - Mt σ j ω =
          centeredTruncation μ ℱ j (badR σ j) (normDiff σ j) ω := fun σ j ω => by
        dsimp only [Mt]; rw [Finset.sum_range_succ]; ring
      have hMtMeas : ∀ σ k, k ≤ N → IsMeasurable ℱ k (Mt σ k) := fun σ k hk ω₁ ω₂ hEq => by
        dsimp only [Mt]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hjN : j < N := lt_of_lt_of_le hjk hk
        have hNormEq : normDiff σ j ω₁ = normDiff σ j ω₂ := by
          dsimp only [normDiff, rawDiff]; rw [dif_pos hjN, dif_pos hjN]
          have hP1 : pathPrefix ω₁ ⟨j + 1, Nat.succ_lt_succ hjN⟩ = pathPrefix ω₂ ⟨j + 1, Nat.succ_lt_succ hjN⟩ :=
            funext fun t => agree_of_pathFiltration_eq hk hEq ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hjN)⟩ (le_trans (Nat.le_of_lt_succ t.2) hjk)
          have hP0 : pathPrefix ω₁ ⟨j, Nat.lt_succ_of_lt hjN⟩ = pathPrefix ω₂ ⟨j, Nat.lt_succ_of_lt hjN⟩ :=
            funext fun t => agree_of_pathFiltration_eq hk hEq ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hjN.le)⟩ (le_trans (Nat.le_of_lt_succ t.2) hjk.le)
          rw [hP1, hP0]
        have hGoodEq : goodPart (badR σ j) (normDiff σ j) ω₁ = goodPart (badR σ j) (normDiff σ j) ω₂ := by
          unfold goodPart; dsimp only [badR]; simp only [hNormEq]
        have hCondEq := isMeasurable_mono hjk.le (μ.condExp_isMeasurable ℱ j (goodPart (badR σ j) (normDiff σ j))) ω₁ ω₂ hEq
        unfold centeredTruncation; rw [hGoodEq, hCondEq]
      have hMtMart : ∀ σ j, j < N → ∀ ω, μ.condExp ℱ j (fun ω' => Mt σ (j + 1) ω' - Mt σ j ω') ω = 0 := fun σ j _ ω => by
        have hFn : (fun ω' => Mt σ (j + 1) ω' - Mt σ j ω') =
            fun ω' => centeredTruncation μ ℱ j (badR σ j) (normDiff σ j) ω' :=
          funext fun ω' => hMtStep σ j ω'
        rw [hFn, centeredTruncation_condExp_zero]
      have hStepCap : ∀ σ j, j < N → ∀ ω, |Mt σ (j + 1) ω - Mt σ j ω| ≤ 2 * B_norm := fun σ j _ ω => by
        rw [hMtStep]
        exact centeredTruncation_cap μ ℱ j (badR σ j) (normDiff σ j) ω hBnormPos.le (fun x hx => not_lt.mp hx)
      have hQuadMt : ∀ σ k, k ≤ N → ∀ ω, k ≤ I_r ω →
          (∑ j ∈ Finset.range k,
            if j < I_r ω then μ.condExp ℱ j (fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2) ω else 0) ≤ V_max := by
        intro σ k hkN ω _
        have hTerm : ∀ j ∈ Finset.range k,
            (if j < I_r ω then μ.condExp ℱ j (fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2) ω else 0) ≤
              B_norm * A_step := fun j hj => by
          have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hkN
          split_ifs with hjI
          · have hGoodSq : ∀ ω', goodPart (badR σ j) (normDiff σ j) ω' ^ 2 ≤ B_norm * |normDiff σ j ω'| := fun ω' => by
              unfold goodPart
              split_ifs with hBad
              · rw [zero_pow (by decide)]; exact mul_nonneg hBnormPos.le (abs_nonneg _)
              · have hLe : |normDiff σ j ω'| ≤ B_norm := not_lt.mp hBad
                rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hLe (abs_nonneg _)
            calc μ.condExp ℱ j (fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2) ω
                = μ.condExp ℱ j (fun ω' => centeredTruncation μ ℱ j (badR σ j) (normDiff σ j) ω' ^ 2) ω := by
                    congr 1; funext ω'; rw [hMtStep]
              _ ≤ μ.condExp ℱ j (fun ω' => goodPart (badR σ j) (normDiff σ j) ω' ^ 2) ω :=
                    centeredTruncation_variance_le μ ℱ j (badR σ j) (normDiff σ j) ω
              _ ≤ μ.condExp ℱ j (fun ω' => B_norm * |normDiff σ j ω'|) ω := μ.condExp_mono ℱ j hGoodSq ω
              _ = B_norm * μ.condExp ℱ j (fun ω' => |normDiff σ j ω'|) ω := μ.condExp_const_mul ℱ j B_norm _ ω
              _ ≤ B_norm * A_step := by
                    refine mul_le_mul_of_nonneg_left ?_ hBnormPos.le
                    have hC := hCondAbs r hLive σ j hjN ω hjI
                    have hEq : (fun ω' => |normDiff σ j ω'|) = fun ω' => |(1 / qDen r (j + 1)) *
                        (X r σ ⟨j + 1, Nat.succ_lt_succ hjN⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩) -
                         X r σ ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hjN⟩))| := by
                      funext ω'; dsimp only [normDiff, rawDiff]; simp only [hjN, ↓reduceDIte]
                    rw [hEq]; exact hC
          · positivity
        calc _ ≤ ∑ _j ∈ Finset.range k, (B_norm * A_step) := Finset.sum_le_sum hTerm
          _ = (k : ℝ) * (B_norm * A_step) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ max 1 (N : ℝ) * (B_norm * A_step) :=
              mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.mpr hkN) (le_max_right _ _)) (by positivity)
      have hPosTail := stopped_freedman_firstFailure_bound μ ℱ N I_r hIAdapt Mt
        (fun σ ω => by dsimp only [Mt]; simp) hMtMeas
        (M_step := 2 * B_norm) (V_max := V_max) (lam := lam) (R_F := R_F)
        (by positivity) hVpos hLamPos hRatio
        (fun σ j hj ω _ => le_of_eq (hMtMart σ j hj ω))
        (fun σ j hj ω _ => le_trans (le_abs_self _) (hStepCap σ j hj ω)) hQuadMt
      have hNegTail := stopped_freedman_firstFailure_bound μ ℱ N I_r hIAdapt MtNeg
        (fun σ ω => by dsimp only [MtNeg, Mt]; simp)
        (fun σ k hk ω₁ ω₂ hEq => by dsimp only [MtNeg]; rw [hMtMeas σ k hk ω₁ ω₂ hEq])
        (M_step := 2 * B_norm) (V_max := V_max) (lam := lam) (R_F := R_F)
        (by positivity) hVpos hLamPos hRatio
        (fun σ j hj ω _ => by
          have hFn : (fun ω' => MtNeg σ (j + 1) ω' - MtNeg σ j ω') = fun ω' => -(1 : ℝ) * (Mt σ (j + 1) ω' - Mt σ j ω') := by
            funext ω'; dsimp only [MtNeg]; ring
          rw [hFn, μ.condExp_const_mul ℱ j, hMtMart σ j hj ω, mul_zero])
        (fun σ j hj ω _ => by
          have hEq : MtNeg σ (j + 1) ω - MtNeg σ j ω = -(Mt σ (j + 1) ω - Mt σ j ω) := by dsimp only [MtNeg]; ring
          rw [hEq]; exact le_trans (neg_le_abs _) (hStepCap σ j hj ω))
        (fun σ k hk ω hkI => by
          have hEq : ∀ j ∈ Finset.range k,
              (if j < I_r ω then μ.condExp ℱ j (fun ω' => (MtNeg σ (j + 1) ω' - MtNeg σ j ω') ^ 2) ω else 0) =
              (if j < I_r ω then μ.condExp ℱ j (fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2) ω else 0) := fun j _ => by
            have hSq : (fun ω' => (MtNeg σ (j + 1) ω' - MtNeg σ j ω') ^ 2) = fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2 := by
              funext ω'; dsimp only [MtNeg]; ring
            rw [hSq]
          rw [Finset.sum_congr rfl hEq]; exact hQuadMt σ k hk ω hkI)
      have hBadTail : μ.probOf (fun ω => ∃ σ : D → Bool, ∃ j < N, j < I_r ω ∧ badR σ j ω) ≤
          (Fintype.card (D → Bool) : ℝ) * ((N : ℝ) * p_bad) := by
        have hEach : ∀ σ : D → Bool,
            μ.probOf (fun ω => ∃ j < N, j < I_r ω ∧ badR σ j ω) ≤ (N : ℝ) * p_bad := fun σ =>
          probOf_exists_stopped_bad_le μ ℱ N I_r hIAdapt (badR σ) hpBad0 fun j hj ω hjI => by
            have hC := hCondBad r hLive σ j hj ω hjI
            have hEq : badR σ j = fun ω' => B_norm < |(1 / qDen r (j + 1)) *
                (X r σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
                 X r σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩))| := by
              funext ω'; dsimp only [badR, normDiff, rawDiff]; simp only [hj, ↓reduceDIte]
            rw [hEq]; exact hC
        calc _ ≤ ∑ σ : D → Bool, μ.probOf (fun ω => ∃ j < N, j < I_r ω ∧ badR σ j ω) :=
              μ.probOf_exists_univ_le _
          _ ≤ ∑ _σ : D → Bool, ((N : ℝ) * p_bad) := Finset.sum_le_sum fun σ _ => hEach σ
          _ = (Fintype.card (D → Bool) : ℝ) * ((N : ℝ) * p_bad) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hCombine : μ.probOf (EvR r) ≤
          μ.probOf (fun ω =>
            (∃ σ : D → Bool, ∃ k ≤ N, k ≤ I_r ω ∧ lam ≤ Mt σ k ω) ∨
            (∃ σ : D → Bool, ∃ k ≤ N, k ≤ I_r ω ∧ lam ≤ MtNeg σ k ω) ∨
            (∃ σ : D → Bool, ∃ j < N, j < I_r ω ∧ badR σ j ω)) := by
        unfold FinProbSpace.probOf
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases hPos : 0 < μ.prob ω
        · split_ifs with hE hG
          · exact le_rfl
          · exfalso; push Not at hG
            rcases hG with ⟨hPosB, hNegB, hNoBad⟩
            rcases hE with ⟨_, k, hkN, hkEx, hkI, hGt⟩
            have hkIr : k ≤ I_r ω := le_prefixStop_ruleOrCut_of_le rStop (T_exit r) ω hkN hkEx hkI
            let e : ℕ → (D → Bool) → ℝ := fun t τ =>
              if ht : t ≤ N then X r τ ⟨t, Nat.lt_succ_of_le ht⟩ (pathPrefix ω ⟨t, Nat.lt_succ_of_le ht⟩) / qDen r t else 0
            let M_m : ℕ → (D → Bool) → ℝ := fun t τ =>
              ∑ i ∈ Finset.range t, (normDiff τ i ω - μ.condExp ℱ i (normDiff τ i) ω)
            have hM_le : ∀ j ≤ k, ∀ σ : D → Bool, |M_m j σ| ≤ lam + bias := by
              intro j hjk σ
              have hMtAbs : |Mt σ j ω| ≤ lam := abs_le.mpr
                ⟨by have := (hNegB σ j (le_trans hjk hkN) (le_trans hjk hkIr)).le; dsimp only [MtNeg] at this; linarith,
                 (hPosB σ j (le_trans hjk hkN) (le_trans hjk hkIr)).le⟩
              have hDiffBias : |M_m j σ - Mt σ j ω| ≤ bias := by
                dsimp only [M_m, Mt]; rw [← Finset.sum_sub_distrib]
                calc |∑ i ∈ Finset.range j, _|
                    ≤ ∑ i ∈ Finset.range j, |(normDiff σ i ω - μ.condExp ℱ i (normDiff σ i) ω) -
                        centeredTruncation μ ℱ i (badR σ i) (normDiff σ i) ω| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _i ∈ Finset.range j, ((M_abs / qDen_min) * p_bad) := by
                      refine Finset.sum_le_sum fun i hi => ?_
                      have hij : i < j := Finset.mem_range.mp hi
                      have hiN : i < N := lt_of_lt_of_le (lt_of_lt_of_le hij hjk) hkN
                      have hiIr : i < I_r ω := lt_of_lt_of_le (lt_of_lt_of_le hij hjk) hkIr
                      have hBoth := (lt_prefixStop_ruleOrCut_iff rStop (T_exit r) ω hiN.le).mp hiIr
                      have hqGe : qDen_min ≤ qDen r (i + 1) := hQDenLo r hLive i hiN (Nat.succ_le_of_lt hBoth.2)
                      have hBias1 := centeredTruncation_raw_bias_le μ ℱ i (badR σ i) (normDiff σ i) ω
                        (hNoBad σ i hiN hiIr) (M := M_abs / qDen_min) (fun x _ => by
                          dsimp only [normDiff, rawDiff]; rw [dif_pos hiN, abs_mul,
                            abs_of_pos (one_div_pos.mpr (hqDenPos r (i + 1)))]
                          calc (1 / qDen r (i + 1)) * _ ≤ (1 / qDen r (i + 1)) * M_abs :=
                                mul_le_mul_of_nonneg_left (hRawAbs r hLive σ i hiN x) (one_div_pos.mpr (hqDenPos r (i + 1))).le
                            _ = M_abs / qDen r (i + 1) := by ring
                            _ ≤ M_abs / qDen_min := div_le_div_of_nonneg_left hMabs0 hqDenMinPos hqGe)
                      rw [abs_sub_comm] at hBias1
                      have hC : μ.condExp ℱ i (badIndicator (badR σ i)) ω ≤ p_bad := by
                        have hRaw0 := hCondBad r hLive σ i hiN ω hiIr
                        have hIndEq : badIndicator (badR σ i) =
                            badIndicator (fun ω' => B_norm < |(1 / qDen r (i + 1)) *
                              (X r σ ⟨i + 1, Nat.succ_lt_succ hiN⟩ (pathPrefix ω' ⟨i + 1, Nat.succ_lt_succ hiN⟩) -
                               X r σ ⟨i, Nat.lt_succ_of_lt hiN⟩ (pathPrefix ω' ⟨i, Nat.lt_succ_of_lt hiN⟩))|) := by
                          funext ω'; unfold badIndicator; dsimp only [badR, normDiff, rawDiff]; simp only [hiN, ↓reduceDIte]
                        rw [hIndEq]; exact hRaw0
                      exact le_trans hBias1 (mul_le_mul_of_nonneg_left hC (div_nonneg hMabs0 hqDenMinPos.le))
                  _ = (j : ℝ) * ((M_abs / qDen_min) * p_bad) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                  _ ≤ (N : ℝ) * ((M_abs / qDen_min) * p_bad) :=
                      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_trans hjk hkN)) (by positivity)
                  _ = bias := by dsimp only [bias]; ring
              have hTri : |M_m j σ| ≤ |Mt σ j ω| + |M_m j σ - Mt σ j ω| := by
                have hEq : M_m j σ = Mt σ j ω + (M_m j σ - Mt σ j ω) := by ring
                conv_lhs => rw [hEq]
                exact abs_add_le _ _
              linarith
            have hStepId : ∀ (j : ℕ) (hjk : j < k), ∀ σ : D → Bool,
                ((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) =
                (1 / qDen r (j + 1)) *
                  μ.condExp ℱ j (fun ω' =>
                    X r σ ⟨j + 1, Nat.succ_lt_succ (lt_of_lt_of_le hjk hkN)⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ (lt_of_lt_of_le hjk hkN)⟩) -
                    X r σ ⟨j, Nat.lt_succ_of_lt (lt_of_lt_of_le hjk hkN)⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt (lt_of_lt_of_le hjk hkN)⟩)) ω +
                (1 / qDen r (j + 1) - 1 / qDen r j) *
                  X r σ ⟨j, Nat.lt_succ_of_lt (lt_of_lt_of_le hjk hkN)⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt (lt_of_lt_of_le hjk hkN)⟩) := by
              intro j hjk σ
              have hjN : j < N := lt_of_lt_of_le hjk hkN
              have hMSub : M_m (j + 1) σ - M_m j σ =
                  (1 / qDen r (j + 1)) * (rawDiff σ j ω - μ.condExp ℱ j (rawDiff σ j) ω) := by
                dsimp only [M_m]; rw [Finset.sum_range_succ]
                have hCE : μ.condExp ℱ j (normDiff σ j) ω = (1 / qDen r (j + 1)) * μ.condExp ℱ j (rawDiff σ j) ω :=
                  μ.condExp_const_mul ℱ j (1 / qDen r (j + 1)) (rawDiff σ j) ω
                dsimp only [normDiff]; rw [hCE]; ring
              have hRawEq : rawDiff σ j = fun ω' =>
                  X r σ ⟨j + 1, Nat.succ_lt_succ hjN⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩) -
                  X r σ ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hjN⟩) := by
                funext ω'; dsimp only [rawDiff]; rw [dif_pos hjN]
              have he1 : e (j + 1) σ = X r σ ⟨j + 1, Nat.succ_lt_succ hjN⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hjN⟩) / qDen r (j + 1) := by
                dsimp only [e]; rw [dif_pos (Nat.succ_le_of_lt hjN)]
              have he0 : e j σ = X r σ ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hjN⟩) / qDen r j := by
                dsimp only [e]; rw [dif_pos hjN.le]
              rw [he1, he0]
              have hSub : (X r σ ⟨j + 1, Nat.succ_lt_succ hjN⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hjN⟩) / qDen r (j + 1) - M_m (j + 1) σ) -
                  (X r σ ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hjN⟩) / qDen r j - M_m j σ) =
                  (X r σ ⟨j + 1, Nat.succ_lt_succ hjN⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hjN⟩) / qDen r (j + 1) -
                   X r σ ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hjN⟩) / qDen r j) - (M_m (j + 1) σ - M_m j σ) := by ring
              rw [hSub, hMSub, hRawEq]; ring
            have hMetz := metzler_2D_doob_l1_bound_init (rRate r) e M_m
              (fun j σ => |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rRate r j) (e j) σ - e j σ)|)
              (M_max := (Fintype.card (D → Bool) : ℝ) * (lam + bias))
              (fun σ => by dsimp only [M_m]; simp) k
              (fun j hj => (hRates r hLive j (lt_of_lt_of_le hj hkN)).1)
              (fun j hj => (hRates r hLive j (lt_of_lt_of_le hj hkN)).2)
              (fun _ _ _ => le_rfl)
              (fun j hj => by
                calc (∑ σ : D → Bool, |M_m j σ|)
                    ≤ ∑ _σ : D → Bool, (lam + bias) := Finset.sum_le_sum fun σ _ => hM_le j hj σ
                  _ = (Fintype.card (D → Bool) : ℝ) * (lam + bias) := by
                      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
            have hRateTot : (∑ j ∈ Finset.range k, ∑ d : D, rRate r j d) ≤ R_tot :=
              le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN)
                fun j hj _ => Finset.sum_nonneg fun d _ => (hRates r hLive j (Finset.mem_range.mp hj)).1 d)
                (hRateSum r hLive)
            have hDriftTot :
                (∑ j ∈ Finset.range k, ∑ σ : D → Bool,
                  |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rRate r j) (e j) σ - e j σ)|) ≤
                (1 / 2 : ℝ) * c_bar * (egloEClock p n k) ^ ((6 : ℝ) / 5) * Scale := by
              have hEach : ∀ j ∈ Finset.range k,
                  (∑ σ : D → Bool,
                    |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rRate r j) (e j) σ - e j σ)|) ≤
                  (c_drift * c_bar * Scale) * ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := by
                intro j hj
                have hjk : j < k := Finset.mem_range.mp hj
                have hjN : j < N := lt_of_lt_of_le hjk hkN
                have hS := hStepDrift r hLive j hjN (le_trans hjk.le hkEx) ω (lt_of_lt_of_le hjk hkI) hPos
                have hCongr : (∑ σ : D → Bool,
                      |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rRate r j) (e j) σ - e j σ)|) =
                    ∑ σ : D → Bool,
                      |((1 / qDen r (j + 1)) *
                          μ.condExp ℱ j (fun ω' =>
                            X r σ ⟨j + 1, Nat.succ_lt_succ hjN⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩) -
                            X r σ ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hjN⟩)) ω +
                        (1 / qDen r (j + 1) - 1 / qDen r j) *
                          X r σ ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hjN⟩)) -
                        (metzlerOp (rRate r j) (e j) σ - e j σ)| :=
                  Finset.sum_congr rfl fun σ _ => by rw [hStepId j hjk σ]
                rw [hCongr]; linarith only [hS]
              have hInt := egloEClock_rpow_sum_le p (by omega : 1 < n) (by norm_num : (0 : ℝ) < (6 : ℝ) / 5) k
              have hCoeff : c_drift / (((6 : ℝ) / 5) * p.c0) ≤ 1 / 2 := by
                rw [div_le_iff₀ (mul_pos (by norm_num) p.c0_pos)]; linarith
              have hEClockNN : 0 ≤ (egloEClock p n k) ^ ((6 : ℝ) / 5) :=
                Real.rpow_nonneg (egloEClock_pos p n k).le _
              calc _ ≤ ∑ j ∈ Finset.range k, (c_drift * c_bar * Scale) *
                      ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := Finset.sum_le_sum hEach
                _ = (c_drift * c_bar * Scale) * ∑ j ∈ Finset.range k, (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
                      (Finset.mul_sum _ _ _).symm
                _ ≤ (c_drift * c_bar * Scale) * ((egloEClock p n k) ^ ((6 : ℝ) / 5) / (((6 : ℝ) / 5) * p.c0)) :=
                      mul_le_mul_of_nonneg_left hInt (by positivity)
                _ = (c_drift / (((6 : ℝ) / 5) * p.c0)) * (c_bar * (egloEClock p n k) ^ ((6 : ℝ) / 5) * Scale) := by ring
                _ ≤ (1 / 2 : ℝ) * (c_bar * (egloEClock p n k) ^ ((6 : ℝ) / 5) * Scale) :=
                      mul_le_mul_of_nonneg_right hCoeff (by positivity)
                _ = (1 / 2 : ℝ) * c_bar * (egloEClock p n k) ^ ((6 : ℝ) / 5) * Scale := by ring
            have hE0LeEk : (egloEClock p n 0) ^ ((6 : ℝ) / 5) ≤ (egloEClock p n k) ^ ((6 : ℝ) / 5) :=
              Real.rpow_le_rpow (egloEClock_pos p n 0).le (egloEClock_mono p (by omega) (Nat.zero_le k)) (by norm_num)
            have hMNN : 0 ≤ (Fintype.card (D → Bool) : ℝ) * (lam + bias) := by dsimp only [bias]; positivity
            have hInitEq : (∑ σ : D → Bool, |e 0 σ|) = ∑ σ : D → Bool, |X r σ 0 (pathPrefix ω 0) / qDen r 0| :=
              Finset.sum_congr rfl fun σ _ => by dsimp only [e]; rw [dif_pos (Nat.zero_le N)]; rfl
            have hInitMart := hInitAndMart r hLive ω hPos
            have hInitPart : (∑ σ : D → Bool, |e 0 σ|) +
                (1 + 2 * ∑ j ∈ Finset.range k, ∑ d : D, rRate r j d) * ((Fintype.card (D → Bool) : ℝ) * (lam + bias)) ≤
                (1 / 2 : ℝ) * c_bar * (egloEClock p n k) ^ ((6 : ℝ) / 5) * Scale := by
              have h1 := mul_le_mul_of_nonneg_right (show 1 + 2 * ∑ j ∈ Finset.range k, ∑ d : D, rRate r j d ≤ 1 + 2 * R_tot by linarith) hMNN
              have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE0LeEk (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * c_bar)) hScalePos.le
              linarith [hInitEq, hInitMart, h1, h2]
            have hNormLe : (∑ σ : D → Bool, |e k σ|) ≤ c_bar * (egloEClock p n k) ^ ((6 : ℝ) / 5) * Scale := by linarith
            have hMulQ : (∑ σ : D → Bool, |X r σ ⟨k, Nat.lt_succ_of_le hkN⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_le hkN⟩)|) =
                qDen r k * ∑ σ : D → Bool, |e k σ| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun σ _ => ?_
              have hEq : X r σ ⟨k, Nat.lt_succ_of_le hkN⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_le hkN⟩) = qDen r k * e k σ := by
                dsimp only [e]; rw [dif_pos hkN]; field_simp [(hqDenPos r k).ne']
              rw [hEq, abs_mul, abs_of_pos (hqDenPos r k)]
            have hCont := mul_le_mul_of_nonneg_left hNormLe (hqDenPos r k).le
            rw [← hMulQ] at hCont
            exact not_lt_of_ge hCont hGt
          · exact μ.prob_nonneg ω
          · exact le_rfl
        · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω); simp [h0]
      have hU1 := μ.probOf_or_le
        (fun ω => ∃ σ : D → Bool, ∃ k ≤ N, k ≤ I_r ω ∧ lam ≤ Mt σ k ω)
        (fun ω => (∃ σ : D → Bool, ∃ k ≤ N, k ≤ I_r ω ∧ lam ≤ MtNeg σ k ω) ∨
          (∃ σ : D → Bool, ∃ j < N, j < I_r ω ∧ badR σ j ω))
      have hU2 := μ.probOf_or_le
        (fun ω => ∃ σ : D → Bool, ∃ k ≤ N, k ≤ I_r ω ∧ lam ≤ MtNeg σ k ω)
        (fun ω => ∃ σ : D → Bool, ∃ j < N, j < I_r ω ∧ badR σ j ω)
      linarith only [hCombine, hU1, hU2, hPosTail, hNegTail, hBadTail]
    · have h0 : μ.probOf (EvR r) = 0 := by
        unfold FinProbSpace.probOf
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h
        · exact absurd h.1 hLive
        · rfl
      rw [h0]; positivity
  calc μ.probOf _
      ≤ μ.probOf (fun ω => ∃ r : ι, EvR r ω) := hSubUnion
    _ ≤ ∑ r : ι, μ.probOf (EvR r) := μ.probOf_exists_univ_le _
    _ ≤ ∑ _r : ι, (2 * (Fintype.card (D → Bool) : ℝ) * Real.exp (-R_F) +
          (Fintype.card (D → Bool) : ℝ) * ((N : ℝ) * p_bad)) := Finset.sum_le_sum fun r _ => hPerR r
    _ = (Fintype.card ι : ℝ) * (2 * (Fintype.card (D → Bool) : ℝ) * Real.exp (-R_F) +
          (Fintype.card (D → Bool) : ℝ) * ((N : ℝ) * p_bad)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 2 * (Fintype.card ι : ℝ) * (Fintype.card (D → Bool) : ℝ) * Real.exp (-R_F) +
        (Fintype.card ι : ℝ) * (Fintype.card (D → Bool) : ℝ) * ((N : ℝ) * p_bad) := by ring

set_option maxHeartbeats 800000 in
/-- **SCALAR ONE-SIDED DAMPED SUPERMARTINGALE TRUNCATED FIRST-FAILURE TAIL**:
    For ANY finite index type `ι`, adapted nonnegative observable `Z r k pref`, deterministic
    positive `qDen r k`, and damping rate `d_step ≥ 0` with `N * d_step ≤ Real.log 2`
    (`exp(-k * d_step) ∈ [1/2, 1]`):
    if `Z r 0 / qDen r 0 ≤ initCap`, one-step normalized drift `≤ d_step * (Z r j / qDen r j)`,
    and `2 * (initCap + lam + bias) ≤ thresh`, then:
    ```
      ℙ(prefixStop rFail ≤ N ∧ prefixStop rFail ≤ prefixStop rStop)
        ≤ |ι| * exp(-R_F) + |ι| * (N * p_bad)!
    ```
    ZERO `2^D` Metzler matrix needed! -/
theorem concretePaperSpecFull_scalarSupermart_truncated_firstFailure_tail_var
    (p : ScheduleBase) {n M_dir RB2 : ℕ} (hn3 : 3 ≤ n)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))))
    {ι : Type*} [Fintype ι]
    (isLive : ι → Prop)
    (T_exit : ι → ℕ)
    (Z : ι → (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ)
    (qDen : ι → ℕ → ℝ)
    {d_step initCap thresh qDen_min B_norm A_step M_abs lam R_F p_bad : ℝ}
    (hd0 : 0 ≤ d_step)
    (hdLog2 : (Nat.floor (certMass * (n : ℝ)) : ℝ) * d_step ≤ Real.log 2)
    (hqDenPos : ∀ r k, 0 < qDen r k)
    (hqDenMinPos : 0 < qDen_min) (hBnormPos : 0 < B_norm) (hAstepPos : 0 < A_step)
    (hMabs0 : 0 ≤ M_abs) (hLamPos : 0 < lam) (hpBad0 : 0 ≤ p_bad)
    (hThresh :
      let N := Nat.floor (certMass * (n : ℝ))
      let bias : ℝ := (N : ℝ) * (M_abs / qDen_min) * p_bad
      2 * (initCap + lam + bias) ≤ thresh)
    (hRatio :
      let N := Nat.floor (certMass * (n : ℝ))
      R_F * (2 * (max 1 (N : ℝ) * (B_norm * A_step) + (2 * B_norm) * lam / 3)) ≤ lam ^ 2)
    (hQDenLo : ∀ r, isLive r → ∀ j < Nat.floor (certMass * (n : ℝ)), j + 1 ≤ T_exit r →
      qDen_min ≤ qDen r (j + 1))
    (hNonneg : ∀ r, isLive r → ∀ k, ∀ ω, 0 ≤ Z r k (pathPrefix ω k))
    (hInit : ∀ r, isLive r →
      ∀ ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n p.R0),
      0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1))
            (initFullState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω →
      Z r 0 (pathPrefix ω 0) / qDen r 0 ≤ initCap)
    (hRawAbs : ∀ r, isLive r → ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      ∀ ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n p.R0),
      |Z r ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) -
       Z r ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩)| ≤ M_abs)
    (hCondBad : ∀ r, isLive r → ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      ∀ ω, j < prefixStop (ruleOrCut rStop (T_exit r)) ω →
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
      let rawDiff := fun ω' =>
        Z r ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
        Z r ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩)
      μ.condExp ℱ j (badIndicator (fun ω' => B_norm < |(1 / qDen r (j + 1)) * rawDiff ω'|)) ω ≤ p_bad)
    (hCondAbs : ∀ r, isLive r → ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      ∀ ω, j < prefixStop (ruleOrCut rStop (T_exit r)) ω →
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
      let rawDiff := fun ω' =>
        Z r ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
        Z r ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩)
      μ.condExp ℱ j (fun ω' => |(1 / qDen r (j + 1)) * rawDiff ω'|) ω ≤ A_step)
    (hDrift : ∀ r, isLive r → ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      j ≤ T_exit r → ∀ ω, j < prefixStop rStop ω →
      0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1))
            (initFullState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω →
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
      (1 / qDen r (j + 1)) *
        μ.condExp ℱ j (fun ω' =>
          Z r ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
          Z r ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩)) ω +
      (1 / qDen r (j + 1) - 1 / qDen r j) *
        Z r ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) ≤
        d_step * (Z r ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) / qDen r j)) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let rFail : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N := fun k pref =>
      ∃ r : ι, isLive r ∧ k.1 ≤ T_exit r ∧ qDen r k.1 * thresh < Z r k pref
    μ.probOf (fun ω => prefixStop rFail ω ≤ N ∧ prefixStop rFail ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι : ℝ) * Real.exp (-R_F) + (Fintype.card ι : ℝ) * ((N : ℝ) * p_bad) := by
  intro hn N spec μ rFail
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
  let V_max : ℝ := max 1 (N : ℝ) * (B_norm * A_step)
  have hVpos : 0 < V_max := by
    dsimp only [V_max]
    have h1 : (0 : ℝ) < max 1 (N : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  let bias : ℝ := (N : ℝ) * (M_abs / qDen_min) * p_bad
  let damp : ℕ → ℝ := fun k => Real.exp (-(k : ℝ) * d_step)
  have hdPos : ∀ k, 0 < damp k := fun k => Real.exp_pos _
  have hdLe1 : ∀ k, damp k ≤ 1 := fun k => Real.exp_le_one_iff.mpr (by
    have : 0 ≤ (k : ℝ) * d_step := mul_nonneg (Nat.cast_nonneg k) hd0; linarith)
  have hdGeHalf : ∀ k ≤ N, (1 / 2 : ℝ) ≤ damp k := fun k hkN => by
    dsimp only [damp]
    have hLe : (k : ℝ) * d_step ≤ Real.log 2 :=
      le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) hd0) hdLog2
    calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
      _ ≤ Real.exp (-(k : ℝ) * d_step) := Real.exp_le_exp.mpr (by linarith)
  let EvR : ι → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → Prop := fun r ω =>
    isLive r ∧ ∃ k : ℕ, ∃ hkN : k ≤ N, k ≤ T_exit r ∧ k ≤ prefixStop rStop ω ∧
      qDen r k * thresh < Z r ⟨k, Nat.lt_succ_of_le hkN⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_le hkN⟩)
  have hSubUnion : μ.probOf (fun ω => prefixStop rFail ω ≤ N ∧ prefixStop rFail ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => ∃ r : ι, EvR r ω) := by
    refine μ.probOf_mono ?_
    rintro ω ⟨hLeN, hLeStop⟩
    let k0 := prefixStop rFail ω
    have hF : rFail ⟨k0, Nat.lt_succ_of_le hLeN⟩ (pathPrefix ω ⟨k0, Nat.lt_succ_of_le hLeN⟩) :=
      ((firstFailure_eq_iff (fun j => rFail j (pathPrefix ω j)) ⟨k0, Nat.lt_succ_of_le hLeN⟩).mp rfl).1
    rcases hF with ⟨r, hLive, hkEx, hGt⟩
    exact ⟨r, hLive, k0, hLeN, hkEx, hLeStop, hGt⟩
  have hPerR : ∀ r : ι, μ.probOf (EvR r) ≤ Real.exp (-R_F) + (N : ℝ) * p_bad := by
    intro r
    by_cases hLive : isLive r
    · let rStopR := ruleOrCut rStop (T_exit r)
      let I_r := prefixStop rStopR
      have hIAdapt : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (j < I_r ω)) :=
        fun j hj => prefixStop_gt_isMeasurable hj.le rStopR
      let rawDiff : ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ := fun j ω =>
        if hj : j < N then
          Z r ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) -
          Z r ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩)
        else 0
      let normDiff : ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ := fun j ω =>
        (1 / qDen r (j + 1)) * rawDiff j ω
      let scDiff : ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ := fun j ω =>
        damp (j + 1) * normDiff j ω
      let badS : ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → Prop := fun j ω =>
        B_norm < |scDiff j ω|
      let Mt : Unit → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ := fun _ k ω =>
        ∑ j ∈ Finset.range k, centeredTruncation μ ℱ j (badS j) (scDiff j) ω
      have hScAbsLe : ∀ j ω', |scDiff j ω'| ≤ |normDiff j ω'| := fun j ω' => by
        dsimp only [scDiff]; rw [abs_mul, abs_of_pos (hdPos (j + 1))]
        exact mul_le_of_le_one_left (abs_nonneg _) (hdLe1 (j + 1))
      have hMtStep : ∀ j ω, Mt () (j + 1) ω - Mt () j ω =
          centeredTruncation μ ℱ j (badS j) (scDiff j) ω := fun j ω => by
        dsimp only [Mt]; rw [Finset.sum_range_succ]; ring
      have hMtMeas : ∀ (_ : Unit) k, k ≤ N → IsMeasurable ℱ k (Mt () k) := fun _ k hk ω₁ ω₂ hEq => by
        dsimp only [Mt]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hjN : j < N := lt_of_lt_of_le hjk hk
        have hScEq : scDiff j ω₁ = scDiff j ω₂ := by
          dsimp only [scDiff, normDiff, rawDiff]; rw [dif_pos hjN, dif_pos hjN]
          have hP1 : pathPrefix ω₁ ⟨j + 1, Nat.succ_lt_succ hjN⟩ = pathPrefix ω₂ ⟨j + 1, Nat.succ_lt_succ hjN⟩ :=
            funext fun t => agree_of_pathFiltration_eq hk hEq ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hjN)⟩ (le_trans (Nat.le_of_lt_succ t.2) hjk)
          have hP0 : pathPrefix ω₁ ⟨j, Nat.lt_succ_of_lt hjN⟩ = pathPrefix ω₂ ⟨j, Nat.lt_succ_of_lt hjN⟩ :=
            funext fun t => agree_of_pathFiltration_eq hk hEq ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hjN.le)⟩ (le_trans (Nat.le_of_lt_succ t.2) hjk.le)
          rw [hP1, hP0]
        have hGoodEq : goodPart (badS j) (scDiff j) ω₁ = goodPart (badS j) (scDiff j) ω₂ := by
          unfold goodPart; dsimp only [badS]; simp only [hScEq]
        have hCondEq := isMeasurable_mono hjk.le (μ.condExp_isMeasurable ℱ j (goodPart (badS j) (scDiff j))) ω₁ ω₂ hEq
        unfold centeredTruncation; rw [hGoodEq, hCondEq]
      have hMtMart : ∀ j, j < N → ∀ ω, μ.condExp ℱ j (fun ω' => Mt () (j + 1) ω' - Mt () j ω') ω = 0 := fun j _ ω => by
        have hFn : (fun ω' => Mt () (j + 1) ω' - Mt () j ω') =
            fun ω' => centeredTruncation μ ℱ j (badS j) (scDiff j) ω' :=
          funext fun ω' => hMtStep j ω'
        rw [hFn, centeredTruncation_condExp_zero]
      have hStepCap : ∀ j, j < N → ∀ ω, |Mt () (j + 1) ω - Mt () j ω| ≤ 2 * B_norm := fun j _ ω => by
        rw [hMtStep]
        exact centeredTruncation_cap μ ℱ j (badS j) (scDiff j) ω hBnormPos.le (fun x hx => not_lt.mp hx)
      have hQuadMt : ∀ (_ : Unit) k, k ≤ N → ∀ ω, k ≤ I_r ω →
          (∑ j ∈ Finset.range k,
            if j < I_r ω then μ.condExp ℱ j (fun ω' => (Mt () (j + 1) ω' - Mt () j ω') ^ 2) ω else 0) ≤ V_max := by
        intro _ k hkN ω _
        have hTerm : ∀ j ∈ Finset.range k,
            (if j < I_r ω then μ.condExp ℱ j (fun ω' => (Mt () (j + 1) ω' - Mt () j ω') ^ 2) ω else 0) ≤
              B_norm * A_step := fun j hj => by
          have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hkN
          split_ifs with hjI
          · have hGoodSq : ∀ ω', goodPart (badS j) (scDiff j) ω' ^ 2 ≤ B_norm * |normDiff j ω'| := fun ω' => by
              unfold goodPart
              split_ifs with hBad
              · rw [zero_pow (by decide)]; exact mul_nonneg hBnormPos.le (abs_nonneg _)
              · have hLe : |scDiff j ω'| ≤ B_norm := not_lt.mp hBad
                rw [← sq_abs, sq]
                exact le_trans (mul_le_mul_of_nonneg_right hLe (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left (hScAbsLe j ω') hBnormPos.le)
            calc μ.condExp ℱ j (fun ω' => (Mt () (j + 1) ω' - Mt () j ω') ^ 2) ω
                = μ.condExp ℱ j (fun ω' => centeredTruncation μ ℱ j (badS j) (scDiff j) ω' ^ 2) ω := by
                    congr 1; funext ω'; rw [hMtStep]
              _ ≤ μ.condExp ℱ j (fun ω' => goodPart (badS j) (scDiff j) ω' ^ 2) ω :=
                    centeredTruncation_variance_le μ ℱ j (badS j) (scDiff j) ω
              _ ≤ μ.condExp ℱ j (fun ω' => B_norm * |normDiff j ω'|) ω := μ.condExp_mono ℱ j hGoodSq ω
              _ = B_norm * μ.condExp ℱ j (fun ω' => |normDiff j ω'|) ω := μ.condExp_const_mul ℱ j B_norm _ ω
              _ ≤ B_norm * A_step := by
                    refine mul_le_mul_of_nonneg_left ?_ hBnormPos.le
                    have hC := hCondAbs r hLive j hjN ω hjI
                    have hEq : (fun ω' => |normDiff j ω'|) = fun ω' => |(1 / qDen r (j + 1)) *
                        (Z r ⟨j + 1, Nat.succ_lt_succ hjN⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩) -
                         Z r ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hjN⟩))| := by
                      funext ω'; dsimp only [normDiff, rawDiff]; simp only [hjN, ↓reduceDIte]
                    rw [hEq]; exact hC
          · positivity
        calc _ ≤ ∑ _j ∈ Finset.range k, (B_norm * A_step) := Finset.sum_le_sum hTerm
          _ = (k : ℝ) * (B_norm * A_step) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ max 1 (N : ℝ) * (B_norm * A_step) :=
              mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.mpr hkN) (le_max_right _ _)) (by positivity)
      have hPosTail0 := stopped_freedman_firstFailure_bound μ ℱ N I_r hIAdapt Mt
        (fun _ ω => by dsimp only [Mt]; simp) hMtMeas
        (M_step := 2 * B_norm) (V_max := V_max) (lam := lam) (R_F := R_F)
        (by positivity) hVpos hLamPos hRatio
        (fun _ j hj ω _ => le_of_eq (hMtMart j hj ω))
        (fun _ j hj ω _ => le_trans (le_abs_self _) (hStepCap j hj ω)) hQuadMt
      simp only [Fintype.card_unit, Nat.cast_one, one_mul] at hPosTail0
      have hBadMono : ∀ j (hj : j < N) ω, j < I_r ω → μ.condExp ℱ j (badIndicator (badS j)) ω ≤ p_bad := by
        intro j hj ω hjI
        have hPt : ∀ ω', badIndicator (badS j) ω' ≤ badIndicator (fun ω' => B_norm < |normDiff j ω'|) ω' := fun ω' => by
          unfold badIndicator; dsimp only [badS]
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (lt_of_lt_of_le h1 (hScAbsLe j ω')) h2
          · norm_num
          · exact le_rfl
        have hM := μ.condExp_mono ℱ j hPt ω
        have hC := hCondBad r hLive j hj ω hjI
        have hEq : badIndicator (fun ω' => B_norm < |normDiff j ω'|) =
            badIndicator (fun ω' => B_norm < |(1 / qDen r (j + 1)) *
              (Z r ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
               Z r ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩))|) := by
          funext ω'; unfold badIndicator; dsimp only [normDiff, rawDiff]; simp only [hj, ↓reduceDIte]
        rw [hEq] at hM; exact le_trans hM hC
      have hBadTail : μ.probOf (fun ω => ∃ j < N, j < I_r ω ∧ badS j ω) ≤ (N : ℝ) * p_bad :=
        probOf_exists_stopped_bad_le μ ℱ N I_r hIAdapt badS hpBad0 hBadMono
      have hCombine : μ.probOf (EvR r) ≤
          μ.probOf (fun ω =>
            (∃ _u : Unit, ∃ k ≤ N, k ≤ I_r ω ∧ lam ≤ Mt () k ω) ∨
            (∃ j < N, j < I_r ω ∧ badS j ω)) := by
        unfold FinProbSpace.probOf
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases hPos : 0 < μ.prob ω
        · split_ifs with hE hG
          · exact le_rfl
          · exfalso; push Not at hG
            rcases hG with ⟨hPosB, hNoBad⟩
            rcases hE with ⟨_, k, hkN, hkEx, hkI, hGt⟩
            have hkIr : k ≤ I_r ω := le_prefixStop_ruleOrCut_of_le rStop (T_exit r) ω hkN hkEx hkI
            let W : ℕ → ℝ := fun t =>
              if ht : t ≤ N then damp t * (Z r ⟨t, Nat.lt_succ_of_le ht⟩ (pathPrefix ω ⟨t, Nat.lt_succ_of_le ht⟩) / qDen r t) else 0
            -- Step-by-step telescope `W k - W 0 = ∑_{j < k} (W (j+1) - W j)`!
            have hTele : W k - W 0 = ∑ j ∈ Finset.range k, (W (j + 1) - W j) := by
              clear hkN hkEx hkI hkIr hGt hPosB hNoBad
              induction k with
              | zero => simp
              | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
            have hStepLe : ∀ j ∈ Finset.range k,
                W (j + 1) - W j ≤ scDiff j ω - μ.condExp ℱ j (scDiff j) ω := by
              intro j hj
              have hjk : j < k := Finset.mem_range.mp hj
              have hjN : j < N := lt_of_lt_of_le hjk hkN
              have hDr := hDrift r hLive j hjN (le_trans hjk.le hkEx) ω (lt_of_lt_of_le hjk hkI) hPos
              have hZNN : 0 ≤ Z r ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hjN⟩) :=
                hNonneg r hLive ⟨j, Nat.lt_succ_of_lt hjN⟩ ω
              have hWk1 : W (j + 1) = damp (j + 1) * (Z r ⟨j + 1, Nat.succ_lt_succ hjN⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hjN⟩) / qDen r (j + 1)) := by
                dsimp only [W]; rw [dif_pos (Nat.succ_le_of_lt hjN)]
              have hWk0 : W j = damp j * (Z r ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hjN⟩) / qDen r j) := by
                dsimp only [W]; rw [dif_pos hjN.le]
              have hCE : μ.condExp ℱ j (scDiff j) ω =
                  damp (j + 1) * ((1 / qDen r (j + 1)) *
                    μ.condExp ℱ j (fun ω' =>
                      Z r ⟨j + 1, Nat.succ_lt_succ hjN⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩) -
                      Z r ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hjN⟩)) ω) := by
                have hEq : scDiff j = fun ω' => damp (j + 1) * ((1 / qDen r (j + 1)) *
                    (Z r ⟨j + 1, Nat.succ_lt_succ hjN⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩) -
                     Z r ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hjN⟩))) := by
                  funext ω'; dsimp only [scDiff, normDiff, rawDiff]; rw [dif_pos hjN]
                rw [hEq, μ.condExp_const_mul ℱ j, μ.condExp_const_mul ℱ j]
              have hDampStep : damp (j + 1) * (1 + d_step) ≤ damp j := by
                dsimp only [damp]
                have hExpEq : Real.exp (-(((j + 1 : ℕ) : ℝ)) * d_step) * Real.exp d_step =
                    Real.exp (-(j : ℝ) * d_step) := by
                  rw [← Real.exp_add]; congr 1; push_cast; ring
                calc Real.exp (-(((j + 1 : ℕ) : ℝ)) * d_step) * (1 + d_step)
                    ≤ Real.exp (-(((j + 1 : ℕ) : ℝ)) * d_step) * Real.exp d_step :=
                      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp d_step]) (Real.exp_pos _).le
                  _ = Real.exp (-(j : ℝ) * d_step) := hExpEq
              have hScVal : scDiff j ω = damp (j + 1) * ((1 / qDen r (j + 1)) *
                  (Z r ⟨j + 1, Nat.succ_lt_succ hjN⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hjN⟩) -
                   Z r ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hjN⟩))) := by
                dsimp only [scDiff, normDiff, rawDiff]; rw [dif_pos hjN]
              have hAlg : (W (j + 1) - W j) - (scDiff j ω - μ.condExp ℱ j (scDiff j) ω) =
                  damp (j + 1) * ((1 / qDen r (j + 1)) *
                    μ.condExp ℱ j (fun ω' =>
                      Z r ⟨j + 1, Nat.succ_lt_succ hjN⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩) -
                      Z r ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hjN⟩)) ω +
                    (1 / qDen r (j + 1) - 1 / qDen r j) *
                      Z r ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hjN⟩)) +
                  (damp (j + 1) - damp j) * (Z r ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hjN⟩) / qDen r j) := by
                rw [hWk1, hWk0, hScVal, hCE]; ring
              have hMainLe : damp (j + 1) * ((1 / qDen r (j + 1)) *
                    μ.condExp ℱ j (fun ω' =>
                      Z r ⟨j + 1, Nat.succ_lt_succ hjN⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩) -
                      Z r ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hjN⟩)) ω +
                    (1 / qDen r (j + 1) - 1 / qDen r j) *
                      Z r ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hjN⟩)) +
                  (damp (j + 1) - damp j) * (Z r ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hjN⟩) / qDen r j) ≤ 0 := by
                have h1 := mul_le_mul_of_nonneg_left hDr (hdPos (j + 1)).le
                have h2 := mul_le_mul_of_nonneg_right hDampStep (div_nonneg hZNN (hqDenPos r j).le)
                linarith
              linarith
            have hDiffBias : (∑ j ∈ Finset.range k, (scDiff j ω - μ.condExp ℱ j (scDiff j) ω)) - Mt () k ω ≤ bias := by
              dsimp only [Mt]; rw [← Finset.sum_sub_distrib]
              calc ∑ j ∈ Finset.range k, ((scDiff j ω - μ.condExp ℱ j (scDiff j) ω) -
                      centeredTruncation μ ℱ j (badS j) (scDiff j) ω)
                  ≤ ∑ j ∈ Finset.range k, |(scDiff j ω - μ.condExp ℱ j (scDiff j) ω) -
                      centeredTruncation μ ℱ j (badS j) (scDiff j) ω| :=
                    Finset.sum_le_sum fun _ _ => le_abs_self _
                _ ≤ ∑ _j ∈ Finset.range k, ((M_abs / qDen_min) * p_bad) := by
                    refine Finset.sum_le_sum fun j hj => ?_
                    have hjk : j < k := Finset.mem_range.mp hj
                    have hjN : j < N := lt_of_lt_of_le hjk hkN
                    have hjIr : j < I_r ω := lt_of_lt_of_le hjk hkIr
                    have hBoth := (lt_prefixStop_ruleOrCut_iff rStop (T_exit r) ω hjN.le).mp hjIr
                    have hqGe : qDen_min ≤ qDen r (j + 1) := hQDenLo r hLive j hjN (Nat.succ_le_of_lt hBoth.2)
                    have hBias1 := centeredTruncation_raw_bias_le μ ℱ j (badS j) (scDiff j) ω
                      (hNoBad j hjN hjIr) (M := M_abs / qDen_min) (fun x _ => by
                        refine le_trans (hScAbsLe j x) ?_
                        dsimp only [normDiff, rawDiff]; rw [dif_pos hjN, abs_mul,
                          abs_of_pos (one_div_pos.mpr (hqDenPos r (j + 1)))]
                        calc (1 / qDen r (j + 1)) * _ ≤ (1 / qDen r (j + 1)) * M_abs :=
                              mul_le_mul_of_nonneg_left (hRawAbs r hLive j hjN x) (one_div_pos.mpr (hqDenPos r (j + 1))).le
                          _ = M_abs / qDen r (j + 1) := by ring
                          _ ≤ M_abs / qDen_min := div_le_div_of_nonneg_left hMabs0 hqDenMinPos hqGe)
                    rw [abs_sub_comm] at hBias1
                    exact le_trans hBias1 (mul_le_mul_of_nonneg_left (hBadMono j hjN ω hjIr) (div_nonneg hMabs0 hqDenMinPos.le))
                _ = (k : ℝ) * ((M_abs / qDen_min) * p_bad) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                _ ≤ (N : ℝ) * ((M_abs / qDen_min) * p_bad) :=
                    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) (by positivity)
                _ = bias := by dsimp only [bias]; ring
            have hW0Le : W 0 ≤ initCap := by
              dsimp only [W, damp]; rw [dif_pos (Nat.zero_le N)]
              simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, one_mul]
              exact hInit r hLive ω hPos
            have hMtLt : Mt () k ω < lam := hPosB () k hkN hkIr
            have hWkLt : W k < initCap + lam + bias := by
              have hSumLe := Finset.sum_le_sum hStepLe
              linarith
            have hWkEq : W k = damp k * (Z r ⟨k, Nat.lt_succ_of_le hkN⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_le hkN⟩) / qDen r k) := by
              dsimp only [W]; rw [dif_pos hkN]
            have hZDivLe : Z r ⟨k, Nat.lt_succ_of_le hkN⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_le hkN⟩) / qDen r k ≤ 2 * W k := by
              rw [hWkEq]
              have h1 := mul_le_mul_of_nonneg_right (hdGeHalf k hkN)
                (div_nonneg (hNonneg r hLive ⟨k, Nat.lt_succ_of_le hkN⟩ ω) (hqDenPos r k).le)
              linarith
            have hCont : Z r ⟨k, Nat.lt_succ_of_le hkN⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_le hkN⟩) / qDen r k < thresh := by
              linarith [hThresh]
            have hGtDiv : thresh < Z r ⟨k, Nat.lt_succ_of_le hkN⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_le hkN⟩) / qDen r k :=
              (lt_div_iff₀ (hqDenPos r k)).mpr (by linarith)
            linarith
          · exact μ.prob_nonneg ω
          · exact le_rfl
        · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω); simp [h0]
      have hU := μ.probOf_or_le
        (fun ω => ∃ _u : Unit, ∃ k ≤ N, k ≤ I_r ω ∧ lam ≤ Mt () k ω)
        (fun ω => ∃ j < N, j < I_r ω ∧ badS j ω)
      linarith only [hCombine, hU, hPosTail0, hBadTail]
    · have h0 : μ.probOf (EvR r) = 0 := by
        unfold FinProbSpace.probOf
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h
        · exact absurd h.1 hLive
        · rfl
      rw [h0]; positivity
  calc μ.probOf _
      ≤ μ.probOf (fun ω => ∃ r : ι, EvR r ω) := hSubUnion
    _ ≤ ∑ r : ι, μ.probOf (EvR r) := μ.probOf_exists_univ_le _
    _ ≤ ∑ _r : ι, (Real.exp (-R_F) + (N : ℝ) * p_bad) := Finset.sum_le_sum fun r _ => hPerR r
    _ = (Fintype.card ι : ℝ) * (Real.exp (-R_F) + (N : ℝ) * p_bad) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card ι : ℝ) * Real.exp (-R_F) + (Fintype.card ι : ℝ) * ((N : ℝ) * p_bad) := by ring

/-! ### 2. All-Live-Cell Low-Slope Line Open-Count Rules (`ruleExtBand1LiveOpen`, `ruleExtBand2CornerGrazingLive`) -/

private lemma sub_toZ_ne_zero_rs {n : ℕ} {a b : Fin n × Fin n} (hab : a ≠ b) :
    ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ)) ≠ (0, 0) := by
  intro h0; apply hab
  have h1 : (b.1 : ℤ) = (a.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
  have h2 : (b.2 : ℤ) = (a.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
  exact (Prod.ext (Fin.ext (Int.ofNat.inj h1)) (Fin.ext (Int.ofNat.inj h2))).symm

private lemma primVec_ne_zero_rs {u : ℤ × ℤ} (hu : u ≠ (0, 0)) : primVec u ≠ (0, 0) := by
  intro h0; apply hu
  have hm := mul_primVec_eq u
  rw [h0] at hm; simp only [mul_zero] at hm; exact hm.symm

private def paperBand1CanonDir (u : ℤ × ℤ) : ℤ × ℤ :=
  if u.2 = 0 then (1, 0)
  else if u.1 = 0 then (0, 1)
  else if 0 < u.2 then u
  else (-u.1, -u.2)

private lemma paperBand1CanonDir_mem {R0 : ℕ} {u : ℤ × ℤ}
    (hPrim : IsPrimitiveVec u) (hLo : 1 ≤ rInfVec u) (hHi : rInfVec u ≤ R0) :
    paperBand1CanonDir u ∈ paperBand1DirFinset R0 := by
  have hR0 : 1 ≤ R0 := le_trans hLo hHi
  unfold paperBand1DirFinset paperBand1CanonDir
  split_ifs with hy hx hpos
  · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Or.inl ⟨hR0, Or.inl rfl⟩⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Or.inl ⟨hR0, Or.inr rfl⟩⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, Or.inr ⟨hPrim, hLo, hHi, hpos, hx⟩⟩
    all_goals (unfold rInfVec at hHi; omega)
  · have hPrimNeg : IsPrimitiveVec (-u.1, -u.2) := by
      unfold IsPrimitiveVec at hPrim ⊢; simpa [Int.natAbs_neg] using hPrim
    have hRinfNeg : rInfVec (-u.1, -u.2) = rInfVec u := by
      unfold rInfVec; simp [Int.natAbs_neg]
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, Or.inr ⟨hPrimNeg, hRinfNeg ▸ hLo, hRinfNeg ▸ hHi, by omega, by omega⟩⟩
    all_goals (unfold rInfVec at hHi; omega)

private lemma paperBand1CanonDir_det2_zero {u w : ℤ × ℤ} (hu : u ≠ (0, 0)) (hDet : det2 u w = 0) :
    det2 (paperBand1CanonDir u) w = 0 := by
  unfold det2 at hDet
  unfold paperBand1CanonDir det2
  split_ifs with hy hx hpos
  · have hux : u.1 ≠ 0 := fun h => hu (Prod.ext h hy)
    rw [hy, zero_mul, sub_zero] at hDet
    have hw2 : w.2 = 0 := (mul_eq_zero.mp hDet).resolve_left hux
    simp [hw2]
  · rw [hx, zero_mul, zero_sub, neg_eq_zero] at hDet
    have hw1 : w.1 = 0 := (mul_eq_zero.mp hDet).resolve_left hy
    simp [hw1]
  · exact hDet
  · dsimp only; linarith

private lemma step_openSet_subset_of_fiber_pos_rs {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N)
    (ω ω' : Fin (N + 1) → FullProcessState n L_idx)
    (hH : (pathFiltration (FullProcessState n L_idx) N).hist k ω' =
          (pathFiltration (FullProcessState n L_idx) N).hist k ω)
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω') :
    (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ⊆ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet := by
  have hAtK : ω' ⟨k, Nat.lt_succ_of_le hk.le⟩ = ω ⟨k, Nat.lt_succ_of_le hk.le⟩ :=
    agree_of_pathFiltration_eq hk.le hH ⟨k, Nat.lt_succ_of_le hk.le⟩ le_rfl
  have hStepPos : 0 < fullThreeBandTrans spec k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩)
      (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) := by
    by_contra hLe
    have h0 : fullThreeBandTrans spec k (ω' ⟨k, Nat.lt_succ_of_le hk.le⟩)
        (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) = 0 :=
      le_antisymm (not_lt.mp hLe) ((fullThreeBandKernel spec).nonneg k _ _)
    have hProd0 : (∏ i : Fin N, fullThreeBandTrans spec i.1 (ω' i.castSucc) (ω' i.succ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨k, hk⟩ : Fin N)) h0
    have hProbPos : 0 < (if ω' 0 = initFullState n L_idx then (1 : ℝ) else 0) *
        ∏ i : Fin N, fullThreeBandTrans spec i.1 (ω' i.castSucc) (ω' i.succ) := hPos
    rw [hProd0, mul_zero] at hProbPos; exact lt_irrefl 0 hProbPos
  rw [← hAtK]
  exact fullThreeBandTrans_openSet_subset spec k _ _ hStepPos

private lemma mem_band2KillerSet_spec {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx) {v w : Fin n × Fin n}
    (h : w ∈ band2KillerSet spec st v) :
    w ∈ st.openSet ∧ ∃ p ∈ st.placed, spec.isBand2Triple p w v :=
  Finset.mem_filter.mp h

private lemma mem_band3KillerSet_spec {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx) {v w : Fin n × Fin n}
    (h : w ∈ band3KillerSet spec st v) :
    w ∈ st.openSet ∧ v ∈ geometricBlocked st.placed w ∧
    w ∉ band2KillerSet spec st v ∧ ∀ l ∈ band1CloseSet spec st v, w ∉ spec.linePts l :=
  ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1,
   (Finset.mem_filter.mp h).2.2.1, (Finset.mem_filter.mp h).2.2.2⟩

/-- On any Band-1 line `l : PaperBand1LineIdx n R0` (`rInf ≤ R0 ≤ RB2`), `band23KillerSet u ∩ band23KillerSet v`
    for distinct `u ≠ v ∈ spec.linePts l` has **ZERO collinear overlap** (`⊆ {u, v} ∪ allFourCycleMidpoints`)! -/
lemma band23KillerSet_inter_band1Line_pair_subset
    {n k R0 M_dir RB2 : ℕ} (hn : 0 < n) (hR0RB2 : R0 ≤ RB2) (C0 uMax eta1 : ℝ)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st)
    (hInvSt : StateInvariant k st.toProcessState)
    (l : PaperBand1LineIdx n R0) {u v : Fin n × Fin n}
    (huL : u ∈ latticeLinePts l.dir l.toLatticeIntercept)
    (hvL : v ∈ latticeLinePts l.dir l.toLatticeIntercept)
    (huv : u ≠ v) (huO : u ∈ st.openSet) (hvO : v ∈ st.openSet) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    band23KillerSet spec st u ∩ band23KillerSet spec st v ⊆
      ({u, v} : Finset (Fin n × Fin n)) ∪ allFourCycleMidpoints R0 st.placed st.openSet u v := by
  intro spec x hx
  rcases Finset.mem_inter.mp hx with ⟨hxu, hxv⟩
  by_cases hxuv : x = u ∨ x = v
  · exact Finset.mem_union_left _ (by rcases hxuv with rfl | rfl <;> simp)
  push Not at hxuv
  have hColNot : ¬ Collinear (Process.toZ u) (Process.toZ v) (Process.toZ x) := by
    intro hCol
    -- Since `u, v ∈ latticeLinePts l.dir l.toLatticeIntercept` and `u ≠ v`, `x` ALSO lies on `l`!
    have hxL : x ∈ latticeLinePts l.dir l.toLatticeIntercept := by
      have hDetU := (Finset.mem_filter.mp huL).2
      have hDetV := (Finset.mem_filter.mp hvL).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      -- `l.dir` is primitive and orthogonal to `(v - u)` (since both have intercept `l.toLatticeIntercept`):
      have hOrth : det2 l.dir ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)) = 0 := by
        unfold det2; dsimp only at hDetU hDetV ⊢; linarith
      have hColZ : ((v.1 : ℤ) - (u.1 : ℤ)) * ((x.2 : ℤ) - (u.2 : ℤ)) -
          ((v.2 : ℤ) - (u.2 : ℤ)) * ((x.1 : ℤ) - (u.1 : ℤ)) = 0 := by
        unfold Collinear Process.toZ at hCol; linarith
      have hNe : (v.1 : ℤ) - (u.1 : ℤ) ≠ 0 ∨ (v.2 : ℤ) - (u.2 : ℤ) ≠ 0 := by
        by_contra h0; push Not at h0; apply huv
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      unfold det2 at hOrth
      have id1 : ((v.1 : ℤ) - (u.1 : ℤ)) * (l.dir.1 * (x.2 : ℤ) - l.dir.2 * (x.1 : ℤ) - l.toLatticeIntercept) =
          l.dir.1 * (((v.1 : ℤ) - (u.1 : ℤ)) * ((x.2 : ℤ) - (u.2 : ℤ)) -
            ((v.2 : ℤ) - (u.2 : ℤ)) * ((x.1 : ℤ) - (u.1 : ℤ))) +
          ((x.1 : ℤ) - (u.1 : ℤ)) * (l.dir.1 * ((v.2 : ℤ) - (u.2 : ℤ)) - l.dir.2 * ((v.1 : ℤ) - (u.1 : ℤ))) +
          ((v.1 : ℤ) - (u.1 : ℤ)) * (l.dir.1 * (u.2 : ℤ) - l.dir.2 * (u.1 : ℤ) - l.toLatticeIntercept) := by ring
      have id2 : ((v.2 : ℤ) - (u.2 : ℤ)) * (l.dir.1 * (x.2 : ℤ) - l.dir.2 * (x.1 : ℤ) - l.toLatticeIntercept) =
          l.dir.2 * (((v.1 : ℤ) - (u.1 : ℤ)) * ((x.2 : ℤ) - (u.2 : ℤ)) -
            ((v.2 : ℤ) - (u.2 : ℤ)) * ((x.1 : ℤ) - (u.1 : ℤ))) +
          ((x.2 : ℤ) - (u.2 : ℤ)) * (l.dir.1 * ((v.2 : ℤ) - (u.2 : ℤ)) - l.dir.2 * ((v.1 : ℤ) - (u.1 : ℤ))) +
          ((v.2 : ℤ) - (u.2 : ℤ)) * (l.dir.1 * (u.2 : ℤ) - l.dir.2 * (u.1 : ℤ) - l.toLatticeIntercept) := by ring
      have hU0 : l.dir.1 * (u.2 : ℤ) - l.dir.2 * (u.1 : ℤ) - l.toLatticeIntercept = 0 := by linarith
      rw [hColZ, hOrth, hU0] at id1 id2
      rcases hNe with h1 | h2
      · have hM : ((v.1 : ℤ) - (u.1 : ℤ)) * (l.dir.1 * (x.2 : ℤ) - l.dir.2 * (x.1 : ℤ) - l.toLatticeIntercept) = 0 := by linarith
        linarith [(mul_eq_zero.mp hM).resolve_left h1]
      · have hM : ((v.2 : ℤ) - (u.2 : ℤ)) * (l.dir.1 * (x.2 : ℤ) - l.dir.2 * (x.1 : ℤ) - l.toLatticeIntercept) = 0 := by linarith
        linarith [(mul_eq_zero.mp hM).resolve_left h2]
    have hSub1 := band23KillerSet_inter_band1Line_subset_singleton hn R0 M_dir RB2 hR0RB2 C0 uMax eta1 st
      hInv1 hInvSt l huO huL
    have hxSing := hSub1 (Finset.mem_inter.mpr ⟨hxu, hxL⟩)
    exact hxuv.1 (Finset.mem_singleton.mp hxSing)
  -- Non-collinear `x ∈ band23KillerSet u ∩ band23KillerSet v` lies in `allFourCycleMidpoints R0`!
  refine Finset.mem_union_right _ ?_
  have hxO : x ∈ st.openSet := by
    unfold band23KillerSet at hxu
    rcases Finset.mem_union.mp hxu with h2 | h3
    · exact (mem_band2KillerSet_spec spec st h2).1
    · exact (mem_band3KillerSet_spec spec st h3).1
  have hExP : ∀ z ∈ ({u, v} : Finset (Fin n × Fin n)), x ∈ band23KillerSet spec st z →
      ∃ p ∈ st.placed, p ≠ x ∧ p ≠ z ∧ Collinear (Process.toZ p) (Process.toZ x) (Process.toZ z) ∧
        R0 < rInfVec (primVec ((x.1 : ℤ) - (z.1 : ℤ), (x.2 : ℤ) - (z.2 : ℤ))) := by
    intro z hz hxz
    have hxzNe : x ≠ z := by rcases Finset.mem_insert.mp hz with rfl | hz' <;> [exact hxuv.1; exact Finset.mem_singleton.mp hz' ▸ hxuv.2]
    have hzO : z ∈ st.openSet := by rcases Finset.mem_insert.mp hz with rfl | hz' <;> [exact huO; exact Finset.mem_singleton.mp hz' ▸ hvO]
    unfold band23KillerSet at hxz
    rcases Finset.mem_union.mp hxz with h2 | h3
    · rcases (mem_band2KillerSet_spec spec st h2).2 with ⟨p, hpPl, hTri⟩
      have hpx : p ≠ x := fun h => Finset.disjoint_left.mp hInvSt.2.1 hxO (h ▸ hpPl)
      have hpz : p ≠ z := fun h => Finset.disjoint_left.mp hInvSt.2.1 hzO (h ▸ hpPl)
      have hColP : Collinear (Process.toZ p) (Process.toZ x) (Process.toZ z) := hTri.2.2.2.1
      have hR0Lt : R0 < rInfVec (primVec ((x.1 : ℤ) - (z.1 : ℤ), (x.2 : ℤ) - (z.2 : ℤ))) := by
        have hEq := rInfVec_primVec_eq_of_collinear hpx.symm hxzNe (by unfold Collinear at hColP ⊢; linarith)
        have hEq2 : rInfVec (primVec ((p.1 : ℤ) - (x.1 : ℤ), (p.2 : ℤ) - (x.2 : ℤ))) =
            rInfVec (primVec ((x.1 : ℤ) - (p.1 : ℤ), (x.2 : ℤ) - (p.2 : ℤ))) :=
          primVec_rInf_eq_of_det2_zero (sub_toZ_ne_zero_rs hpx.symm) (sub_toZ_ne_zero_rs hpx) (by unfold det2; ring)
        have hEq3 : rInfVec (primVec ((x.1 : ℤ) - (z.1 : ℤ), (x.2 : ℤ) - (z.2 : ℤ))) =
            rInfVec (primVec ((z.1 : ℤ) - (x.1 : ℤ), (z.2 : ℤ) - (x.2 : ℤ))) :=
          primVec_rInf_eq_of_det2_zero (sub_toZ_ne_zero_rs hxzNe.symm) (sub_toZ_ne_zero_rs hxzNe) (by unfold det2; ring)
        rw [hEq3, ← hEq, hEq2]; exact hTri.2.2.2.2.1
      exact ⟨p, hpPl, hpx, hpz, hColP, hR0Lt⟩
    · rcases mem_band3KillerSet_spec spec st h3 with ⟨_, hGeom, _, hNotB1⟩
      rcases (Finset.mem_filter.mp hGeom).2 with hEq | ⟨p, hpPl, hColP⟩
      · exact absurd hEq.symm hxzNe
      · have hpx : p ≠ x := fun h => Finset.disjoint_left.mp hInvSt.2.1 hxO (h ▸ hpPl)
        have hpz : p ≠ z := fun h => Finset.disjoint_left.mp hInvSt.2.1 hzO (h ▸ hpPl)
        have hR0Lt : R0 < rInfVec (primVec ((x.1 : ℤ) - (z.1 : ℤ), (x.2 : ℤ) - (z.2 : ℤ))) := by
          by_contra hLe; push Not at hLe
          set Δxz : ℤ × ℤ := ((x.1 : ℤ) - (z.1 : ℤ), (x.2 : ℤ) - (z.2 : ℤ))
          have hΔNe : Δxz ≠ (0, 0) := sub_toZ_ne_zero_rs hxzNe.symm
          have hPrim : IsPrimitiveVec (primVec Δxz) := isPrimitiveVec_primVec hΔNe
          have hRinfPos : 1 ≤ rInfVec (primVec Δxz) := by
            have hpNe := primVec_ne_zero_rs hΔNe
            unfold rInfVec; by_contra h0
            exact hpNe (Prod.ext (Int.natAbs_eq_zero.mp (by omega)) (Int.natAbs_eq_zero.mp (by omega)))
          let dIdx : PaperBand1DirIdx R0 := ⟨paperBand1CanonDir (primVec Δxz), paperBand1CanonDir_mem hPrim hRinfPos hLe⟩
          let lB1 := band1LineOfPtDir dIdx z
          have hzB1 : z ∈ spec.linePts lB1 := mem_latticeLinePts_band1LineOfPtDir dIdx z
          have hxB1 : x ∈ spec.linePts lB1 := by
            change x ∈ latticeLinePts lB1.dir lB1.toLatticeIntercept
            rw [paperBand1Line_mem_iff]
            have hDetP : det2 (primVec Δxz) Δxz = 0 := by
              have hMul := mul_primVec_eq Δxz
              have h1 := congrArg Prod.fst hMul; have h2 := congrArg Prod.snd hMul
              unfold det2; dsimp only at h1 h2; rw [← h1, ← h2]; ring
            have hDetE : det2 dIdx.1 Δxz = 0 :=
              paperBand1CanonDir_det2_zero (primVec_ne_zero_rs hΔNe) hDetP
            unfold det2 at hDetE; dsimp only [Δxz] at hDetE
            change paperBand1InterceptInt dIdx.1 (x.1.1 : ℤ) (x.2.1 : ℤ) =
              paperBand1InterceptInt dIdx.1 (z.1.1 : ℤ) (z.2.1 : ℤ)
            unfold paperBand1InterceptInt
            split_ifs with h10 h01
            · rw [h10] at hDetE; dsimp only at hDetE; linarith
            · rw [h01] at hDetE; dsimp only at hDetE; linarith
            · linarith
          have hpB1 : p ∈ spec.linePts lB1 := by
            have hDetU := (Finset.mem_filter.mp hzB1).2
            have hDetX := (Finset.mem_filter.mp hxB1).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
            have hOrth : lB1.dir.1 * ((x.2 : ℤ) - (z.2 : ℤ)) - lB1.dir.2 * ((x.1 : ℤ) - (z.1 : ℤ)) = 0 := by linarith
            have hColZ : ((x.1 : ℤ) - (z.1 : ℤ)) * ((p.2 : ℤ) - (z.2 : ℤ)) -
                ((x.2 : ℤ) - (z.2 : ℤ)) * ((p.1 : ℤ) - (z.1 : ℤ)) = 0 := by
              unfold Collinear Process.toZ at hColP; linarith
            have hNe : (x.1 : ℤ) - (z.1 : ℤ) ≠ 0 ∨ (x.2 : ℤ) - (z.2 : ℤ) ≠ 0 := by
              by_contra h0; push Not at h0; apply hxzNe; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
            have id1 : ((x.1 : ℤ) - (z.1 : ℤ)) * (lB1.dir.1 * (p.2 : ℤ) - lB1.dir.2 * (p.1 : ℤ) - lB1.toLatticeIntercept) =
                lB1.dir.1 * (((x.1 : ℤ) - (z.1 : ℤ)) * ((p.2 : ℤ) - (z.2 : ℤ)) - ((x.2 : ℤ) - (z.2 : ℤ)) * ((p.1 : ℤ) - (z.1 : ℤ))) +
                ((p.1 : ℤ) - (z.1 : ℤ)) * (lB1.dir.1 * ((x.2 : ℤ) - (z.2 : ℤ)) - lB1.dir.2 * ((x.1 : ℤ) - (z.1 : ℤ))) +
                ((x.1 : ℤ) - (z.1 : ℤ)) * (lB1.dir.1 * (z.2 : ℤ) - lB1.dir.2 * (z.1 : ℤ) - lB1.toLatticeIntercept) := by ring
            have id2 : ((x.2 : ℤ) - (z.2 : ℤ)) * (lB1.dir.1 * (p.2 : ℤ) - lB1.dir.2 * (p.1 : ℤ) - lB1.toLatticeIntercept) =
                lB1.dir.2 * (((x.1 : ℤ) - (z.1 : ℤ)) * ((p.2 : ℤ) - (z.2 : ℤ)) - ((x.2 : ℤ) - (z.2 : ℤ)) * ((p.1 : ℤ) - (z.1 : ℤ))) +
                ((p.2 : ℤ) - (z.2 : ℤ)) * (lB1.dir.1 * ((x.2 : ℤ) - (z.2 : ℤ)) - lB1.dir.2 * ((x.1 : ℤ) - (z.1 : ℤ))) +
                ((x.2 : ℤ) - (z.2 : ℤ)) * (lB1.dir.1 * (z.2 : ℤ) - lB1.dir.2 * (z.1 : ℤ) - lB1.toLatticeIntercept) := by ring
            have hZ0 : lB1.dir.1 * (z.2 : ℤ) - lB1.dir.2 * (z.1 : ℤ) - lB1.toLatticeIntercept = 0 := by linarith
            rw [hColZ, hOrth, hZ0] at id1 id2
            rcases hNe with h1 | h2
            · have hM : ((x.1 : ℤ) - (z.1 : ℤ)) * (lB1.dir.1 * (p.2 : ℤ) - lB1.dir.2 * (p.1 : ℤ) - lB1.toLatticeIntercept) = 0 := by linarith
              linarith [(mul_eq_zero.mp hM).resolve_left h1]
            · have hM : ((x.2 : ℤ) - (z.2 : ℤ)) * (lB1.dir.1 * (p.2 : ℤ) - lB1.dir.2 * (p.1 : ℤ) - lB1.toLatticeIntercept) = 0 := by linarith
              linarith [(mul_eq_zero.mp hM).resolve_left h2]
          have hSt1 : st.lineState lB1 = 1 := by
            have hGe1 : 1 ≤ (st.lineState lB1).1 := hInv1.2 lB1 p hpPl hpB1
            have hNe2 : st.lineState lB1 ≠ 2 := fun h2 => Finset.disjoint_left.mp (hInv1.1 lB1 h2) hzO hzB1
            apply Fin.ext
            have hLt3 : (st.lineState lB1).1 < 3 := (st.lineState lB1).2
            have hNe2Val : (st.lineState lB1).1 ≠ 2 := fun h => hNe2 (Fin.ext h)
            omega
          have hInClose : lB1 ∈ band1CloseSet spec st z :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ lB1, hSt1, hzB1⟩
          exact hNotB1 lB1 hInClose hxB1
        exact ⟨p, hpPl, hpx, hpz, by unfold Collinear Process.toZ at hColP ⊢; linear_combination hColP, hR0Lt⟩
  rcases hExP u (by simp) hxu with ⟨p₁, hp₁, hp₁x, hp₁u, hCol₁, hR₁⟩
  rcases hExP v (by simp) hxv with ⟨p₂, hp₂, hp₂x, hp₂v, hCol₂, hR₂⟩
  unfold allFourCycleMidpoints
  exact Finset.mem_filter.mpr ⟨hxO, hColNot, ⟨p₁, hp₁, hp₁u, hCol₁⟩, ⟨p₂, hp₂, hp₂v, hCol₂⟩, hR₁, hR₂⟩

/-- **All-Live-Cell Band-1 Line Open-Count Rule (`ruleExtBand1LiveOpen`)**:
    Covers EVERY Band-1 line `l : PaperBand1LineIdx n R0` and EVERY live cell `c` (`k ≤ exitTick c`)
    with ZERO Band-2 `\hat q_{Band2}^{-1}` loss! -/
noncomputable def ruleExtBand1LiveOpen {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))) :=
  fun k pref =>
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := pref (Fin.last k.1)
    k.1 < Nat.floor (certMass * (n : ℝ)) ∧
    ∃ l : PaperBand1LineIdx n R0, ∃ c ∈ paperRefinedCellFinset R0 M_dir,
      paperRefinedCellIsLive R0 c ∧ k.1 ≤ paperRefinedCellExitTick n R0 c ∧
      16 * (3 * (((spec.linePts l ∩ spec.cellPts c).card : ℝ) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c) +
        (extMomentOrder n : ℝ)) <
      ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ)

set_option maxHeartbeats 800000 in
/-- **SUPER-POLYNOMIAL `(1/4)^s` FIRST-FAILURE TAIL FOR `ruleExtBand1LiveOpen`**:
    Uses `fullThreeBandKernel_allOpen_band23_retained_prob_le` + `band23KillerSet_inter_band1Line_pair_subset`
    (ZERO collinear overlap `p_col_max = 0`, ZERO Band-2 loss!). -/
theorem concretePaperSpecFull_band1LiveOpen_firstFailure_tail
    {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) (hR0RB2 : R0 ≤ RB2)
    (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {Q_min M_4cyc E_b3 : ℝ}
    (hQPos : 0 < Q_min) (hM40 : 0 ≤ M_4cyc) (hExpEB3 : Real.exp E_b3 ≤ 3)
    (hPairCap :
      let s := extMomentOrder n
      ((Nat.floor (certMass * (n : ℝ)) : ℝ) * (((s : ℝ) ^ 2) * ((2 + M_4cyc) / Q_min))) ≤ 1)
    (hGoodAll : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      ∀ ω, j < prefixStop rStop ω →
        let hn : 0 < n := by omega
        let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
        let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
        st.aborted = false ∧
        (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
        0 ≤ spec.hLowMax j ∧
        (∀ u, 0 ≤ spec.pSub j u ∧ spec.hLowMax j + spec.pSub j u ≤ 1) ∧
        (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
          ((allFourCycleMidpoints R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc))
    (hHazTrack : ∀ (k : ℕ) (hk : k < Nat.floor (certMass * (n : ℝ)))
        (c : PaperRefinedCell R0), c ∈ paperRefinedCellFinset R0 M_dir →
      paperRefinedCellIsLive R0 c → k ≤ paperRefinedCellExitTick n R0 c →
      ∃ h_lo : ℕ → (Fin n × Fin n) → ℝ,
        (∀ (j : ℕ) (hj : j < k) (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
          j < prefixStop rStop ω →
          let hn : 0 < n := by omega
          let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
          let st := ω ⟨j, Nat.lt_succ_of_le (lt_trans hj hk).le⟩
          ∀ v ∈ paperRefinedCellPts hn R0 M_dir c, v ∈ st.openSet →
            h_lo j v ≤ hLowLive spec j v + band3DelProb spec j st v + pSubLive spec j v) ∧
        (∀ v ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c,
          Real.exp (-(∑ j ∈ Finset.range k, h_lo j v)) ≤
            Real.exp E_b3 *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c)) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let s := extMomentOrder n
    let rB1 := ruleExtBand1LiveOpen hn R0 M_dir RB2 C0 uMax eta1
    μ.probOf (fun ω => prefixStop rB1 ω ≤ N ∧ prefixStop rB1 ω ≤ prefixStop rStop ω) ≤
      ((N : ℝ) * (Fintype.card (PaperBand1LineIdx n R0) : ℝ) *
        ((paperRefinedCellFinset R0 M_dir).card : ℝ) * Real.exp 1) * ((1 / 4 : ℝ) ^ s) := by
  intro hn N spec μ s rB1
  let Idx := Fin N × PaperBand1LineIdx n R0 × {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir}
  have hCover : μ.probOf (fun ω => prefixStop rB1 ω ≤ N ∧ prefixStop rB1 ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => ∃ idx : Idx,
        let k := idx.1.1
        let l := idx.2.1
        let c := idx.2.2.1
        paperRefinedCellIsLive R0 c ∧ k ≤ paperRefinedCellExitTick n R0 c ∧
        k ≤ prefixStop rStop ω ∧
        16 * (3 * (((spec.linePts l ∩ spec.cellPts c).card : ℝ) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) + (s : ℝ)) ≤
          ((spec.linePts l ∩ ((ω idx.1.castSucc).openSet ∩ spec.cellPts c)).card : ℝ)) := by
    refine μ.probOf_mono ?_
    rintro ω ⟨hLN, hLLe⟩
    have hEx := (firstFailure_le_iff (fun j => rB1 j (pathPrefix ω j))
      ⟨prefixStop rB1 ω, Nat.lt_succ_of_le hLN⟩).mp le_rfl
    rcases hEx with ⟨j, hjLeFin, hjN, l, c, hcFin, hcLive, hjEx, hGt⟩
    have hPt : pathPrefix ω j (Fin.last j.1) = ω j := by unfold pathPrefix; congr 1
    rw [hPt] at hGt
    have hFinEq : (⟨j.1, hjN⟩ : Fin N).castSucc = j := Fin.ext rfl
    have hjLeVal : j.1 ≤ prefixStop rB1 ω := hjLeFin
    refine ⟨(⟨j.1, hjN⟩, l, ⟨c, hcFin⟩), hcLive, hjEx, le_trans hjLeVal hLLe, ?_⟩
    rw [hFinEq]; exact hGt.le
  have hEach : ∀ idx : Idx,
      μ.probOf (fun ω =>
        let k := idx.1.1
        let l := idx.2.1
        let c := idx.2.2.1
        paperRefinedCellIsLive R0 c ∧ k ≤ paperRefinedCellExitTick n R0 c ∧
        k ≤ prefixStop rStop ω ∧
        16 * (3 * (((spec.linePts l ∩ spec.cellPts c).card : ℝ) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) + (s : ℝ)) ≤
          ((spec.linePts l ∩ ((ω idx.1.castSucc).openSet ∩ spec.cellPts c)).card : ℝ)) ≤
      Real.exp 1 * ((1 / 4 : ℝ) ^ s) := by
    intro ⟨⟨k, hkN⟩, l, ⟨c, hcFin⟩⟩
    by_cases hCond : paperRefinedCellIsLive R0 c ∧ k ≤ paperRefinedCellExitTick n R0 c
    · rcases hCond with ⟨hcLive, hkEx⟩
      obtain ⟨h_lo, hLoGood, hLoExp⟩ := hHazTrack k hkN c hcFin hcLive hkEx
      set W : Finset (Fin n × Fin n) := spec.linePts l ∩ spec.cellPts c
      let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
      set W_tot : ℝ := 3 * ((W.card : ℝ) * qSl)
      set M : ℝ := 16 * (W_tot + (s : ℝ))
      have hsPos : (0 : ℝ) < (s : ℝ) := by dsimp only [s, extMomentOrder]; positivity
      have hWtotNN : 0 ≤ W_tot := mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      have hMgt : (s : ℝ) < M := by dsimp only [M]; linarith
      let F := {v : Fin n × Fin n // v ∈ W}
      let R : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Finset F := fun ω =>
        Finset.univ.filter fun x => x.1 ∈ (ω ⟨k, Nat.lt_succ_of_le hkN.le⟩).openSet
      have hCardEq : ∀ ω, (R ω).card = (spec.linePts l ∩ ((ω ⟨k, Nat.lt_succ_of_le hkN.le⟩).openSet ∩ spec.cellPts c)).card := fun ω => by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_inter.mp x.2 with ⟨hxL, hxC⟩
          exact Finset.mem_inter.mpr ⟨hxL, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, hxC⟩⟩
        · intro x₁ _ x₂ _ hEq; exact Subtype.ext hEq
        · intro v hv
          rcases Finset.mem_inter.mp hv with ⟨hvL, hvOC⟩
          rcases Finset.mem_inter.mp hvOC with ⟨hvO, hvC⟩
          exact ⟨⟨v, Finset.mem_inter.mpr ⟨hvL, hvC⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvO⟩, rfl⟩
      let Good : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop := fun ω => k ≤ prefixStop rStop ω
      have hMom := realized_packing_moment_le_sum_tuple_prob μ Good R R (fun x => ({x.1} : Finset _)) s
        (fun _ => Finset.Subset.refl _) (fun _ x _ y _ hxy => Finset.disjoint_singleton.mpr (fun h => hxy (Subtype.ext h)))
      have hMsPos : 0 < M - (s : ℝ) := sub_pos.mpr hMgt
      have hMarkov : (M - (s : ℝ)) ^ s * μ.probOf (fun ω => Good ω ∧ M ≤ ((R ω).card : ℝ)) ≤
          μ.expect (fun ω => if Good ω ∧ (s : ℝ) ≤ ((R ω).card : ℝ) then (((R ω).card : ℝ) - (s : ℝ)) ^ s else 0) := by
        rw [probOf_eq_expect_evInd]
        have hMulE : (M - (s : ℝ)) ^ s * μ.expect (evInd (fun ω => Good ω ∧ M ≤ ((R ω).card : ℝ))) =
            μ.expect (fun ω => (M - (s : ℝ)) ^ s * evInd (fun ω' => Good ω' ∧ M ≤ ((R ω').card : ℝ)) ω) := by
          unfold FinProbSpace.expect; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hMulE]
        refine μ.expect_mono fun ω => ?_
        unfold evInd; dsimp only
        split_ifs with h1 h2 h2
        · rw [mul_one]; exact pow_le_pow_left₀ hMsPos.le (by linarith [h1.2]) s
        · exact (h2 ⟨h1.1, le_trans hMgt.le h1.2⟩).elim
        · rw [mul_zero]; exact pow_nonneg (sub_nonneg.mpr h2.2) s
        · rw [mul_zero]
      let w : F → ℝ := fun x => Real.exp (-(∑ j ∈ Finset.range k, h_lo j x.1))
      have hTupleBound : ∀ f : Fin s ↪ F,
          μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
            Pairwise (fun i j => Disjoint ({(f i).1} : Finset (Fin n × Fin n)) {(f j).1})) ≤
          Real.exp 1 * ∏ i : Fin s, w (f i) := by
        intro f
        let A : Finset (Fin n × Fin n) := Finset.univ.image fun i : Fin s => (f i).1
        have hAInj : Function.Injective (fun i : Fin s => (f i).1) := fun i j h => f.injective (Subtype.ext h)
        have hACard : A.card = s := by rw [Finset.card_image_of_injective _ hAInj, Finset.card_univ, Fintype.card_fin]
        have hSubRet : μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
              Pairwise (fun i j => Disjoint ({(f i).1} : Finset (Fin n × Fin n)) {(f j).1})) ≤
            μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧ A ⊆ (ω ⟨k, Nat.lt_succ_of_le hkN.le⟩).openSet) := by
          refine μ.probOf_mono ?_
          rintro ω ⟨hG, hAll, _⟩
          refine ⟨hG, fun x hx => ?_⟩
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact (Finset.mem_filter.mp (hAll i)).2
        have hRet := fullThreeBandKernel_allOpen_band23_retained_prob_le spec (fun _ _ _ h => h.2.2.2.1)
          rStop A hkN.le h_lo (fun _ => ((s : ℝ) ^ 2) * ((2 + M_4cyc) / Q_min))
          (fun j hj ω hjI => by
            rcases hGoodAll j (lt_trans hj hkN) ω hjI with ⟨hNA, hQGe, hLow0, hSubAll, _⟩
            exact ⟨hNA, fun c' hc' => Nat.cast_ne_zero.mp (ne_of_gt (lt_of_lt_of_le hQPos (hQGe c' hc'))),
              hLow0, fun v _ => hSubAll v⟩)
          (fun j hj ω hjI _ v hv hvO => by
            rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
            exact hLoGood j hj ω hjI (f i).1 (Finset.mem_inter.mp (f i).2).2 hvO)
          (fun j hj ω hjI hProb hASub => by
            have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb j (lt_trans hj hkN).le
            have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j (lt_trans hj hkN).le
            rcases hGoodAll j (lt_trans hj hkN) ω hjI with ⟨_, hQGe, _, _, hM4All⟩
            set st := ω ⟨j, Nat.lt_succ_of_le (lt_trans hj hkN).le⟩
            have hPerPair : ∀ u ∈ A, ∀ v ∈ A.erase u,
                realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c')
                  (band23KillerSet spec st u ∩ band23KillerSet spec st v) ≤ (2 + M_4cyc) / Q_min := by
              intro u hu v hv
              have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
              have hvA : v ∈ A := (Finset.mem_erase.mp hv).2
              rcases Finset.mem_image.mp hu with ⟨iu, _, rfl⟩
              rcases Finset.mem_image.mp hvA with ⟨iv, _, rfl⟩
              have huL : (f iu).1 ∈ latticeLinePts l.dir l.toLatticeIntercept := (Finset.mem_inter.mp (f iu).2).1
              have hvL : (f iv).1 ∈ latticeLinePts l.dir l.toLatticeIntercept := (Finset.mem_inter.mp (f iv).2).1
              have hSub := band23KillerSet_inter_band1Line_pair_subset hn hR0RB2 C0 uMax eta1 st hInv1 hInvSt l
                huL hvL huv (hASub hu) (hASub hvA)
              have hCardLe : ((band23KillerSet spec st (f iu).1 ∩ band23KillerSet spec st (f iv).1).card : ℝ) ≤ 2 + M_4cyc := by
                have h1 : (band23KillerSet spec st (f iu).1 ∩ band23KillerSet spec st (f iv).1).card ≤
                    (({(f iu).1, (f iv).1} : Finset (Fin n × Fin n)) ∪
                      allFourCycleMidpoints R0 st.placed st.openSet (f iu).1 (f iv).1).card :=
                  Finset.card_le_card hSub
                have h2 := Finset.card_union_le ({(f iu).1, (f iv).1} : Finset (Fin n × Fin n))
                  (allFourCycleMidpoints R0 st.placed st.openSet (f iu).1 (f iv).1)
                have h3 : ({(f iu).1, (f iv).1} : Finset (Fin n × Fin n)).card ≤ 2 := Finset.card_le_two
                have h4 : ((band23KillerSet spec st (f iu).1 ∩ band23KillerSet spec st (f iv).1).card : ℝ) ≤
                    2 + ((allFourCycleMidpoints R0 st.placed st.openSet (f iu).1 (f iv).1).card : ℝ) := by
                  have hNat : (band23KillerSet spec st (f iu).1 ∩ band23KillerSet spec st (f iv).1).card ≤
                      2 + (allFourCycleMidpoints R0 st.placed st.openSet (f iu).1 (f iv).1).card := by omega
                  exact_mod_cast hNat
                linarith [hM4All (f iu).1 (hASub hu) (f iv).1 (hASub hvA) huv]
              unfold realHitProb
              calc ∑ c' ∈ spec.A_cur j, _
                  ≤ ∑ c' ∈ spec.A_cur j, spec.pCell j c' * ((2 + M_4cyc) / Q_min) := by
                    refine Finset.sum_le_sum fun c' hc' => ?_
                    have hQc : Q_min ≤ ((st.openSet ∩ spec.cellPts c').card : ℝ) := hQGe c' hc'
                    have hQcPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c').card : ℝ) := lt_of_lt_of_le hQPos hQc
                    rw [if_neg (Nat.cast_ne_zero.mp hQcPos.ne')]
                    refine mul_le_mul_of_nonneg_left ?_ (spec.hp0 j c' hc')
                    have hInter : (((band23KillerSet spec st (f iu).1 ∩ band23KillerSet spec st (f iv).1) ∩
                        (st.openSet ∩ spec.cellPts c')).card : ℝ) ≤ 2 + M_4cyc :=
                      le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hCardLe
                    exact div_le_div₀ (by positivity) hInter hQPos hQc
                _ = (2 + M_4cyc) / Q_min := by rw [← Finset.sum_mul, spec.hpSum j, one_mul]
            calc ∑ u ∈ A, ∑ v ∈ A.erase u, _
                ≤ ∑ _u ∈ A, ∑ _v ∈ A.erase _u, ((2 + M_4cyc) / Q_min) :=
                  Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hPerPair u hu v hv
              _ ≤ ∑ _u ∈ A, ((s : ℝ) * ((2 + M_4cyc) / Q_min)) := by
                  refine Finset.sum_le_sum fun u _ => ?_
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (Finset.card_erase_le) hACard.le) (by positivity)
              _ = ((s : ℝ) ^ 2) * ((2 + M_4cyc) / Q_min) := by
                  rw [Finset.sum_const, hACard, nsmul_eq_mul]; ring)
        have hProdEq : (∏ v ∈ A, Real.exp (-(∑ j ∈ Finset.range k, h_lo j v))) = ∏ i : Fin s, w (f i) :=
          Finset.prod_image fun i _ j _ h => hAInj h
        have hExpLe : Real.exp (∑ _j ∈ Finset.range k, ((s : ℝ) ^ 2) * ((2 + M_4cyc) / Q_min)) ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN.le) (by positivity)) hPairCap
        rw [hProdEq] at hRet
        exact le_trans (le_trans hSubRet hRet)
          (mul_le_mul_of_nonneg_right hExpLe (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
      have hSumW : (∑ x : F, w x) ≤ W_tot := by
        calc ∑ x : F, w x
            ≤ ∑ _x : F, (Real.exp E_b3 * qSl) := Finset.sum_le_sum fun x _ => hLoExp x.1 (Finset.mem_inter.mp x.2).2
          _ = (W.card : ℝ) * (Real.exp E_b3 * qSl) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          _ ≤ (W.card : ℝ) * (3 * qSl) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hExpEB3 (Real.exp_pos _).le) (Nat.cast_nonneg _)
          _ = W_tot := by dsimp only [W_tot]; ring
      have hTupleSum : (∑ f : Fin s ↪ F, Real.exp 1 * ∏ i : Fin s, w (f i)) ≤ Real.exp 1 * W_tot ^ s := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        calc ∑ f : Fin s ↪ F, ∏ i : Fin s, w (f i)
            ≤ ∑ f : Fin s → F, ∏ i : Fin s, w (f i) := by
              have hInj : Function.Injective (fun f : Fin s ↪ F => (f : Fin s → F)) := fun _ _ h => DFunLike.coe_injective h
              rw [← Finset.sum_image (f := fun g : Fin s → F => ∏ i : Fin s, w (g i)) (fun a _ b _ h => hInj h)]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
          _ = (∑ x : F, w x) ^ s := by
              rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ W_tot ^ s := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hSumW s
      have hStep1 : (M - (s : ℝ)) ^ s * μ.probOf (fun ω => Good ω ∧ M ≤ ((R ω).card : ℝ)) ≤
          ∑ f : Fin s ↪ F, μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
            Pairwise (fun i j => Disjoint ({(f i).1} : Finset (Fin n × Fin n)) {(f j).1})) := by
        refine le_trans hMarkov (le_trans (le_of_eq ?_) (le_trans hMom (le_of_eq ?_)))
        · unfold FinProbSpace.expect
          refine Finset.sum_congr rfl fun ω _ => congrArg (μ.prob ω * ·) ?_
          dsimp only
          by_cases h : Good ω ∧ (s : ℝ) ≤ ((R ω).card : ℝ)
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h]
        · refine Finset.sum_congr (by ext f; simp) fun _ _ => rfl
      have hProbLe : μ.probOf (fun ω => Good ω ∧ M ≤ ((R ω).card : ℝ)) ≤ Real.exp 1 * (W_tot / (M - (s : ℝ))) ^ s := by
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hMsPos s)]
        rw [mul_comm (μ.probOf _)]
        calc (M - (s : ℝ)) ^ s * μ.probOf (fun ω => Good ω ∧ M ≤ ((R ω).card : ℝ))
            ≤ ∑ f : Fin s ↪ F, μ.probOf (fun ω => Good ω ∧ (∀ i, f i ∈ R ω) ∧
                Pairwise (fun i j => Disjoint ({(f i).1} : Finset (Fin n × Fin n)) {(f j).1})) := hStep1
          _ ≤ ∑ f : Fin s ↪ F, Real.exp 1 * ∏ i : Fin s, w (f i) := Finset.sum_le_sum fun f _ => hTupleBound f
          _ ≤ Real.exp 1 * W_tot ^ s := hTupleSum
      have hRat : W_tot / (M - (s : ℝ)) ≤ 1 / 4 := by
        rw [div_le_iff₀ hMsPos]; dsimp only [M]; linarith
      have hPow : (W_tot / (M - (s : ℝ))) ^ s ≤ (1 / 4 : ℝ) ^ s :=
        pow_le_pow_left₀ (div_nonneg hWtotNN hMsPos.le) hRat s
      have hDrop : μ.probOf (fun ω => paperRefinedCellIsLive R0 c ∧ k ≤ paperRefinedCellExitTick n R0 c ∧
            k ≤ prefixStop rStop ω ∧ M ≤ ((spec.linePts l ∩ ((ω ⟨k, Nat.lt_succ_of_le hkN.le⟩).openSet ∩ spec.cellPts c)).card : ℝ)) ≤
          μ.probOf (fun ω => Good ω ∧ M ≤ ((R ω).card : ℝ)) :=
        μ.probOf_mono fun ω h => ⟨h.2.2.1, by rw [hCardEq ω]; exact h.2.2.2⟩
      exact le_trans (le_trans hDrop hProbLe) (mul_le_mul_of_nonneg_left hPow (Real.exp_pos _).le)
    · have h0 : μ.probOf (fun ω => paperRefinedCellIsLive R0 c ∧ k ≤ paperRefinedCellExitTick n R0 c ∧
            k ≤ prefixStop rStop ω ∧
            16 * (3 * (((spec.linePts l ∩ spec.cellPts c).card : ℝ) *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) + (s : ℝ)) ≤
              ((spec.linePts l ∩ ((ω (⟨k, hkN⟩ : Fin N).castSucc).openSet ∩ spec.cellPts c)).card : ℝ)) = 0 := by
        unfold FinProbSpace.probOf
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h
        · exact absurd ⟨h.1, h.2.1⟩ hCond
        · rfl
      rw [h0]; positivity
  have hCardIdx : (Fintype.card Idx : ℝ) =
      (N : ℝ) * (Fintype.card (PaperBand1LineIdx n R0) : ℝ) * ((paperRefinedCellFinset R0 M_dir).card : ℝ) := by
    dsimp only [Idx]; simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]; ring
  calc _ ≤ ∑ idx : Idx, μ.probOf _ := le_trans hCover (μ.probOf_exists_univ_le _)
    _ ≤ ∑ _idx : Idx, (Real.exp 1 * ((1 / 4 : ℝ) ^ s)) := Finset.sum_le_sum fun idx _ => hEach idx
    _ = (Fintype.card Idx : ℝ) * (Real.exp 1 * ((1 / 4 : ℝ) ^ s)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by rw [hCardIdx]; ring

/-- **All-Live-Cell Band-2 Corner-Grazing Rule (`ruleExtBand2CornerGrazingLive`)**:
    Extends `ruleExtBand2CornerGrazing` from `c ∈ spec.A_cur k` to ALL live cells `k ≤ exitTick c`! -/
noncomputable def ruleExtBand2CornerGrazingLive {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))) :=
  fun k pref =>
    let st := pref (Fin.last k.1)
    k.1 < Nat.floor (certMass * (n : ℝ)) ∧
    ∃ v : Fin n × Fin n, ∃ r ∈ Finset.Ioc R0 RB2, ∃ d ∈ canonPrimDirsOfHeight r,
      ∃ c ∈ paperRefinedCellFinset R0 M_dir,
        paperRefinedCellIsLive R0 c ∧ k.1 ≤ paperRefinedCellExitTick n R0 c ∧
        ¬ isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c ∧
        16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c +
          (extMomentOrder n : ℝ)) <
        ((lineThroughPt d v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ)

set_option maxHeartbeats 800000 in
/-- **SUPER-POLYNOMIAL `(1/4)^s` FIRST-FAILURE TAIL FOR `ruleExtBand2CornerGrazingLive`**:
    Identical `concretePaperSpecFull_mixed_packing_tail_sharp` (`T_pl = ∅`) proof as
    `concretePaperSpecFull_band2CornerGrazing_firstFailure_tail`, upgraded to all live cells! -/
theorem concretePaperSpecFull_band2CornerGrazingLive_firstFailure_tail
    {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) (hR0 : 0 < R0) (hR0RB2 : R0 ≤ RB2)
    (C0 uMax eta1 : ℝ)
    (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (hEta : 0 ≤ eta1)
    (hBand2Sharp : 20 * C0 * uMax * eta1 * certMass ≤ (1 / 100000 : ℝ) * certEps0)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {Q_min p_col_max M_4cyc E_b3 : ℝ}
    (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max) (hM40 : 0 ≤ M_4cyc) (hExpEB3 : Real.exp E_b3 ≤ 3)
    (hPairCap :
      let s := extMomentOrder n
      ((Nat.floor (certMass * (n : ℝ)) : ℝ) *
        (((s : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ 1)
    (hGoodAll : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      ∀ ω, j < prefixStop rStop ω →
        let hn : 0 < n := by omega
        let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
        let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
        st.aborted = false ∧
        (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
        (∀ u, spec.pSub j u ≤ 1) ∧
        (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
          RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
            (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
        (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
          ((allFourCycleMidpoints R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc))
    (h_lo : ℕ → (Fin n × Fin n) → ℝ)
    (hh0 : ∀ j < Nat.floor (certMass * (n : ℝ)), ∀ u, 0 ≤ h_lo j u)
    (hhMax : ∀ j < Nat.floor (certMass * (n : ℝ)), ∀ u,
      h_lo j u ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))
    (hHazB3 : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
      (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      j < prefixStop rStop ω →
      let hn : 0 < n := by omega
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      ∀ u ∈ st.openSet, h_lo j u ≤ band3DelProb spec j st u + pSubLive spec j u)
    (hCancel : ∀ (j : ℕ) (_hj : j < Nat.floor (certMass * (n : ℝ)))
      (c : PaperRefinedCell R0), c ∈ paperRefinedCellFinset R0 M_dir →
      paperRefinedCellIsLive R0 c → j ≤ paperRefinedCellExitTick n R0 c →
      ∀ z ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c,
        Real.exp (-(∑ i ∈ Finset.range j, h_lo i z)) ≤
          Real.exp E_b3 *
            Real.exp (20 * C0 * uMax * eta1 * ((j : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 j c) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let s := extMomentOrder n
    let rGrz := ruleExtBand2CornerGrazingLive hn R0 M_dir RB2 C0 uMax eta1
    μ.probOf (fun ω => prefixStop rGrz ω ≤ N ∧ prefixStop rGrz ω ≤ prefixStop rStop ω) ≤
      ((N : ℝ) * ((n : ℝ) ^ 2) * (4 * ((RB2 : ℝ) ^ 2)) *
        ((paperRefinedCellFinset R0 M_dir).card : ℝ) * Real.exp 1) * ((1 / 4 : ℝ) ^ s) := by
  intro hn N spec μ s rGrz
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  let rDisj : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
    fun k pref => ¬ Disjoint (pref (Fin.last k.1)).placed (pref (Fin.last k.1)).openSet
  let rStop' : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N := orFailureRule rStop rDisj
  have hStopEqPos : ∀ ω, 0 < μ.prob ω → prefixStop rStop' ω = prefixStop rStop ω := by
    intro ω hPos
    dsimp only [rStop']; rw [prefixStop_orFailureRule]
    have hInf : prefixStop rDisj ω = N + 1 := by
      have hLe : prefixStop rDisj ω ≤ N + 1 := by
        unfold prefixStop firstFailure; dsimp only
        split_ifs with h
        · exact le_of_lt (Finset.min' _ h).2
        · exact le_rfl
      by_contra hNe
      have hLeN : prefixStop rDisj ω ≤ N := by omega
      rcases (firstFailure_le_iff (fun m => rDisj m (pathPrefix ω m))
        ⟨prefixStop rDisj ω, Nat.lt_succ_of_le hLeN⟩).mp le_rfl with ⟨j, _, hFail⟩
      have hPt : pathPrefix ω j (Fin.last j.1) = ω j := by unfold pathPrefix; congr 1
      have hInv := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hPos).2.2 j.1 (Nat.le_of_lt_succ j.2)
      have hFin : (⟨j.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ j.2)⟩ : Fin (N + 1)) = j := Fin.ext rfl
      exact hFail (by rw [hPt]; exact (hFin ▸ hInv.2.1).symm)
    rw [hInf]
    have hLe : prefixStop rStop ω ≤ N + 1 := by
      unfold prefixStop firstFailure; dsimp only
      split_ifs with h
      · exact le_of_lt (Finset.min' _ h).2
      · exact le_rfl
    exact min_eq_left hLe
  let B2Dirs : Finset (ℤ × ℤ) := (Finset.Ioc R0 RB2).biUnion canonPrimDirsOfHeight
  have hB2DirsCard : (B2Dirs.card : ℝ) ≤ 4 * ((RB2 : ℝ) ^ 2) := by
    have h1 : B2Dirs.card ≤ ∑ r ∈ Finset.Ioc R0 RB2, (canonPrimDirsOfHeight r).card := Finset.card_biUnion_le
    have h2 : (∑ r ∈ Finset.Ioc R0 RB2, (canonPrimDirsOfHeight r).card) ≤ ∑ _r ∈ Finset.Ioc R0 RB2, (4 * RB2) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hrLe : r ≤ RB2 := (Finset.mem_Ioc.mp hr).2
      have hC := card_canonPrimDirsOfHeight_le (r := r) (by have := (Finset.mem_Ioc.mp hr).1; omega)
      omega
    have h3 : (∑ _r ∈ Finset.Ioc R0 RB2, (4 * RB2)) ≤ RB2 * (4 * RB2) := by
      rw [Finset.sum_const, smul_eq_mul, Nat.card_Ioc]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hNat : B2Dirs.card ≤ 4 * RB2 ^ 2 := by
      have h4 : RB2 * (4 * RB2) = 4 * RB2 ^ 2 := by ring
      omega
    exact_mod_cast hNat
  let Idx := Fin N × (Fin n × Fin n) × {d : ℤ × ℤ // d ∈ B2Dirs} ×
    {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir}
  have hCover : μ.probOf (fun ω => prefixStop rGrz ω ≤ N ∧ prefixStop rGrz ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => ∃ idx : Idx,
        let k := idx.1.1
        let v := idx.2.1
        let d := idx.2.2.1.1
        let c := idx.2.2.2.1
        paperRefinedCellIsLive R0 c ∧ k ≤ paperRefinedCellExitTick n R0 c ∧
        ¬ isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c ∧
        k ≤ prefixStop rStop' ω ∧
        16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c + (s : ℝ)) ≤
          ((lineThroughPt d v ∩ ((ω idx.1.castSucc).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ)) := by
    unfold FinProbSpace.probOf
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hPos : 0 < μ.prob ω
    · split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        rcases h1 with ⟨hLN, hLLe⟩
        have hEx := (firstFailure_le_iff (fun j => rGrz j (pathPrefix ω j))
          ⟨prefixStop rGrz ω, Nat.lt_succ_of_le hLN⟩).mp le_rfl
        rcases hEx with ⟨j, hjLeFin, hjN, v, r, hr, d, hd, c, hcFin, hcLive, hjEx, hGraz, hGt⟩
        have hPt : pathPrefix ω j (Fin.last j.1) = ω j := by unfold pathPrefix; congr 1
        rw [hPt] at hGt
        have hFinEq : (⟨j.1, hjN⟩ : Fin N).castSucc = j := Fin.ext rfl
        have hdB2 : d ∈ B2Dirs := Finset.mem_biUnion.mpr ⟨r, hr, hd⟩
        refine ⟨(⟨j.1, hjN⟩, v, ⟨d, hdB2⟩, ⟨c, hcFin⟩), hcLive, hjEx, hGraz, ?_, ?_⟩
        · rw [hStopEqPos ω hPos]
          have hjLeVal : j.1 ≤ prefixStop rGrz ω := hjLeFin
          exact le_trans hjLeVal hLLe
        · rw [hFinEq]; exact hGt.le
      · exact μ.prob_nonneg ω
      · exact le_rfl
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω); simp [h0]
  have hEach : ∀ idx : Idx,
      μ.probOf (fun ω =>
        let k := idx.1.1
        let v := idx.2.1
        let d := idx.2.2.1.1
        let c := idx.2.2.2.1
        paperRefinedCellIsLive R0 c ∧ k ≤ paperRefinedCellExitTick n R0 c ∧
        ¬ isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c ∧
        k ≤ prefixStop rStop' ω ∧
        16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c + (s : ℝ)) ≤
          ((lineThroughPt d v ∩ ((ω idx.1.castSucc).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ)) ≤
      Real.exp 1 * ((1 / 4 : ℝ) ^ s) := by
    intro ⟨k, v, ⟨d, _⟩, ⟨c, hcFin⟩⟩
    by_cases hCond : paperRefinedCellIsLive R0 c ∧ k.1 ≤ paperRefinedCellExitTick n R0 c ∧
        ¬ isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c
    · rcases hCond with ⟨hcLive, hkEx, hGraz⟩
      set A : Finset (Fin n × Fin n) := lineThroughPt d v ∩ paperRefinedCellPts hn R0 M_dir c
      let F := {x // x ∈ A}
      let plOf : F → Finset (Fin n × Fin n) := fun _ => ∅
      let opOf : F → Finset (Fin n × Fin n) := fun x => {x.1}
      let K_of (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : Finset F :=
        Finset.univ.filter fun x : F => x.1 ∈ (ω k.castSucc).openSet
      have hKCard : ∀ ω, (K_of ω).card =
          (lineThroughPt d v ∩ ((ω k.castSucc).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card := by
        intro ω
        rw [← Finset.card_image_of_injective (K_of ω) Subtype.val_injective]
        congr 1; ext u
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, K_of, F, A,
          Finset.mem_inter, Subtype.exists]
        constructor
        · rintro ⟨w, ⟨hwL, hwC⟩, hwO, rfl⟩; exact ⟨hwL, hwO, hwC⟩
        · rintro ⟨huL, huO, huC⟩; exact ⟨u, ⟨huL, huC⟩, huO, rfl⟩
      have hACardLt : (A.card : ℝ) < (n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0) := by
        unfold isBand2SubstCell at hGraz; push Not at hGraz; exact hGraz
      have hkLeN : (k.1 : ℝ) ≤ certMass * (n : ℝ) :=
        le_trans (Nat.cast_le.mpr k.2.le) (Nat.floor_le (by unfold certMass; positivity))
      have hB2Exp : Real.exp (20 * C0 * uMax * eta1 * ((k.1 : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) ≤
          (n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0) := by
        rw [Real.rpow_def_of_pos hnPos]
        apply Real.exp_le_exp.mpr
        have hKdiv : (k.1 : ℝ) / (n : ℝ) ≤ certMass := (div_le_iff₀ hnPos).mpr hkLeN
        have hProd : 20 * C0 * uMax * eta1 * ((k.1 : ℝ) / (n : ℝ)) ≤ (1 / 100000 : ℝ) * certEps0 :=
          le_trans (mul_le_mul_of_nonneg_left hKdiv (by positivity)) hBand2Sharp
        calc 20 * C0 * uMax * eta1 * ((k.1 : ℝ) / (n : ℝ)) * Real.log (n : ℝ)
            ≤ ((1 / 100000 : ℝ) * certEps0) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hProd hLogNN
          _ = Real.log (n : ℝ) * ((1 / 100000 : ℝ) * certEps0) := mul_comm _ _
      let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c
      set W_tot : ℝ := 3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl
      set M_thr : ℝ := 16 * (W_tot + (s : ℝ))
      have hQSlNN : 0 ≤ qSl := (Real.exp_pos _).le
      have hWNN : 0 ≤ W_tot := mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hnPos.le _)) hQSlNN
      have hsPos : (0 : ℝ) < (s : ℝ) := by dsimp only [s, extMomentOrder]; exact_mod_cast Nat.succ_pos _
      have hSltM : (s : ℝ) < M_thr := by dsimp only [M_thr]; linarith
      have hWeight : (∑ f : F,
            (∏ x ∈ opOf f, Real.exp (-(∑ j ∈ Finset.range k.1, h_lo j x))) *
            (∏ y ∈ plOf f, ∑ j ∈ Finset.range k.1,
              (1 : ℝ) * Real.exp (-(∑ i ∈ Finset.range j, h_lo i y)))) ≤ W_tot := by
        have hEachF : ∀ f : F,
            (∏ x ∈ opOf f, Real.exp (-(∑ j ∈ Finset.range k.1, h_lo j x))) *
            (∏ y ∈ plOf f, ∑ j ∈ Finset.range k.1, (1 : ℝ) * Real.exp (-(∑ i ∈ Finset.range j, h_lo i y))) ≤
            3 * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) * qSl := fun f => by
          dsimp only [opOf, plOf]; rw [Finset.prod_singleton, Finset.prod_empty, mul_one]
          have hCanc := hCancel k.1 k.2 c hcFin hcLive hkEx f.1 (Finset.mem_inter.mp f.2).2
          have hMul := mul_le_mul hExpEB3 hB2Exp (Real.exp_pos _).le (by norm_num)
          exact le_trans hCanc (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hMul hQSlNN)
        have hPowMul : ((n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0)) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) =
            ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) := by rw [← Real.rpow_add hnPos]; congr 1; ring
        calc _ ≤ ∑ _f : F, (3 * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) * qSl) := Finset.sum_le_sum fun f _ => hEachF f
          _ = (A.card : ℝ) * (3 * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) * qSl) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          _ ≤ ((n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0)) * (3 * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) * qSl) :=
                mul_le_mul_of_nonneg_right hACardLt.le (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hnPos.le _)) hQSlNN)
          _ = W_tot := by dsimp only [W_tot]; rw [← hPowMul]; ring
      have hPack := concretePaperSpecFull_mixed_packing_tail_sharp hn R0 M_dir RB2 C0 uMax eta1 rStop'
        plOf opOf (fun _ => Finset.disjoint_empty_left _) 0 1
        (fun _ => by simp [plOf]) (fun _ => by simp [plOf, opOf]) K_of k.2.le
        (fun ω f hf => by
          have hFin : (⟨k.1, Nat.lt_succ_of_le k.2.le⟩ : Fin (N + 1)) = k.castSucc := Fin.ext rfl
          rw [hFin]; exact ⟨Finset.empty_subset _, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hf).2⟩)
        (fun _ x _ y _ hxy => by
          dsimp only [plOf, opOf]
          simp only [Finset.empty_union]
          exact Finset.disjoint_singleton.mpr (fun h => hxy (Subtype.ext h)))
        (s := s) (fun _ _ => (1 : ℝ)) h_lo
        (h_site_max := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))
        (Q_min := Q_min) (p_col_max := p_col_max) (M_4cyc := M_4cyc) (W_tot := W_tot) (M := M_thr)
        hSltM hQPos hColNN hM40 (by unfold certAlphaDiscDerivMax; positivity)
        (fun _ _ _ => zero_le_one) (fun j hj u => hh0 j (lt_trans hj k.2) u)
        (fun j hj u => hhMax j (lt_trans hj k.2) u)
        (fun j hj ω hjI' => by
          have hjN : j < N := lt_trans hj k.2
          have hjI : j < prefixStop rStop ω := by
            dsimp only [rStop'] at hjI'; rw [prefixStop_orFailureRule] at hjI'
            exact lt_of_lt_of_le hjI' (min_le_left _ _)
          have hjDisj : Disjoint (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).placed
              (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet := by
            by_contra hND
            have hLe : prefixStop rStop' ω ≤ j := by
              dsimp only [rStop']; rw [prefixStop_orFailureRule]
              refine le_trans (min_le_right _ _) ?_
              have hF : rDisj ⟨j, Nat.lt_succ_of_le hjN.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) := by
                dsimp only [rDisj]
                have hPt : pathPrefix ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ (Fin.last j) = ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ := by
                  unfold pathPrefix; congr 1
                rwa [hPt]
              exact (firstFailure_le_iff (fun m => rDisj m (pathPrefix ω m)) ⟨j, Nat.lt_succ_of_le hjN.le⟩).mpr
                ⟨⟨j, Nat.lt_succ_of_le hjN.le⟩, le_rfl, hF⟩
            omega
          rcases hGoodAll j hjN ω hjI with ⟨hNA, hQGe, hSub1, hColAll, hM4All⟩
          refine ⟨hNA, hQGe, hSub1, fun z => ?_, hHazB3 j hjN ω hjI, hColAll, fun u hu v' hv' huv =>
            le_trans (Nat.cast_le.mpr (Finset.card_le_card
              (fourCycleMidpoints_subset_all hR0RB2 hjDisj hu hv'))) (hM4All u hu v' hv' huv)⟩
          calc (∑ c' ∈ spec.A_cur j,
                  if z ∈ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ spec.cellPts c' then
                    spec.pCell j c' / (((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ spec.cellPts c').card : ℝ)
                  else 0)
              ≤ ∑ c' ∈ spec.A_cur j, spec.pCell j c' := Finset.sum_le_sum fun c' hc' => by
                split_ifs with hz
                · exact div_le_self (spec.hp0 j c' hc') (by exact_mod_cast Finset.card_pos.mpr ⟨z, hz⟩)
                · exact spec.hp0 j c' hc'
            _ = 1 := spec.hpSum j)
        hWeight
      have hExpLe : Real.exp (((s * 0 : ℕ) : ℝ) * (((s * 1 : ℕ) : ℝ) *
            (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))) +
          (k.1 : ℝ) * ((((s * 1 : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        simp only [mul_zero, Nat.cast_zero, zero_mul, zero_add, mul_one]
        exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.2.le) (by positivity)) hPairCap
      have hRat : W_tot / (M_thr - (s : ℝ)) ≤ 1 / 4 := by rw [div_le_iff₀ (sub_pos.mpr hSltM)]; dsimp only [M_thr]; linarith
      have hPow : (W_tot / (M_thr - (s : ℝ))) ^ s ≤ (1 / 4 : ℝ) ^ s :=
        pow_le_pow_left₀ (div_nonneg hWNN (sub_pos.mpr hSltM).le) hRat s
      have hDrop : μ.probOf (fun ω => paperRefinedCellIsLive R0 c ∧ k.1 ≤ paperRefinedCellExitTick n R0 c ∧
            ¬ isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c ∧ k.1 ≤ prefixStop rStop' ω ∧
            M_thr ≤ ((lineThroughPt d v ∩ ((ω k.castSucc).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ)) ≤
          μ.probOf (fun ω => k.1 ≤ prefixStop rStop' ω ∧ M_thr ≤ ((K_of ω).card : ℝ)) :=
        μ.probOf_mono fun ω h => ⟨h.2.2.2.1, by rw [hKCard ω]; exact h.2.2.2.2⟩
      exact le_trans (le_trans hDrop hPack)
        (mul_le_mul hExpLe hPow (pow_nonneg (div_nonneg hWNN (sub_pos.mpr hSltM).le) s) (Real.exp_pos _).le)
    · have h0 : μ.probOf (fun ω => paperRefinedCellIsLive R0 c ∧ k.1 ≤ paperRefinedCellExitTick n R0 c ∧
            ¬ isBand2SubstCell hn R0 M_dir (lineThroughPt d v) c ∧ k.1 ≤ prefixStop rStop' ω ∧
            16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c + (s : ℝ)) ≤
              ((lineThroughPt d v ∩ ((ω k.castSucc).openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ)) = 0 := by
        unfold FinProbSpace.probOf
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h
        · exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hCond
        · rfl
      rw [h0]; positivity
  have hCardIdx : (Fintype.card Idx : ℝ) ≤
      (N : ℝ) * ((n : ℝ) ^ 2) * (4 * ((RB2 : ℝ) ^ 2)) * ((paperRefinedCellFinset R0 M_dir).card : ℝ) := by
    have hEq : (Fintype.card Idx : ℝ) = (N : ℝ) * ((n : ℝ) ^ 2) * (B2Dirs.card : ℝ) * ((paperRefinedCellFinset R0 M_dir).card : ℝ) := by
      dsimp only [Idx]; simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]; ring
    rw [hEq]
    have h1 := mul_le_mul_of_nonneg_left hB2DirsCard (by positivity : (0 : ℝ) ≤ (N : ℝ) * ((n : ℝ) ^ 2))
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  calc _ ≤ ∑ idx : Idx, μ.probOf _ := le_trans hCover (μ.probOf_exists_univ_le _)
    _ ≤ ∑ _idx : Idx, (Real.exp 1 * ((1 / 4 : ℝ) ^ s)) := Finset.sum_le_sum fun idx _ => hEach idx
    _ = (Fintype.card Idx : ℝ) * (Real.exp 1 * ((1 / 4 : ℝ) ^ s)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((N : ℝ) * ((n : ℝ) ^ 2) * (4 * ((RB2 : ℝ) ^ 2)) * ((paperRefinedCellFinset R0 M_dir).card : ℝ)) *
          (Real.exp 1 * ((1 / 4 : ℝ) ^ s)) := mul_le_mul_of_nonneg_right hCardIdx (by positivity)
    _ = _ := by ring

/-! ### 3. Cell Deletion Cap, Weighted Open-Sum Drift & `ruleGloOscWeight` Supermartingale -/

/-- Exact 6-way deterministic bound on `|((st.openSet \ st'.openSet) ∩ C)|` in one step `stepFromCoins`! -/
lemma stepFromCoins_cell_openSet_del_card_le
    {n R0 M_dir RB2 : ℕ} (hn : 0 < n) (hR0RB2 : R0 ≤ RB2) (C0 uMax eta1 : ℝ)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (hDisj : Disjoint st.openSet st.placed)
    (c : PaperRefinedCell R0)
    (w_pick : Fin n × Fin n) (hwOpen : w_pick ∈ st.openSet)
    (v : PaperBand1LineIdx n R0 → Bool) (t : (Fin n × Fin n) → Bool)
    {B1_cap B2_cap : ℝ}
    (hB1Cap : ∀ l : PaperBand1LineIdx n R0,
      ((latticeLinePts l.dir l.toLatticeIntercept ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) ≤ B1_cap)
    (hB2Cap : (((band2KillerSet (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st w_pick) ∩
      paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤ B2_cap) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let C := paperRefinedCellPts hn R0 M_dir c
    let st' := stepFromCoins spec.linePts st w_pick v t
    (((st.openSet \ st'.openSet) ∩ C).card : ℝ) ≤
      1 + (Fintype.card (PaperBand1DirIdx R0) : ℝ) * B1_cap + B2_cap +
      (band3CollinearPairs RB2 w_pick st.placed (st.openSet ∩ C) : ℝ) +
      B1_cap * bernHitCount (band1LinesMeeting (R0 := R0) C) v +
      bernHitCount (st.openSet ∩ C) t := by
  intro spec C st'
  set S_b1real : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (PaperBand1DirIdx R0)).biUnion fun d =>
      latticeLinePts (band1LineOfPtDir d w_pick).dir (band1LineOfPtDir d w_pick).toLatticeIntercept ∩ (st.openSet ∩ C)
  set S_b2 : Finset (Fin n × Fin n) := band2KillerSet spec st w_pick ∩ C
  set S_b3 : Finset (Fin n × Fin n) := (st.openSet ∩ C).filter fun u =>
    ∃ p ∈ st.placed, u ≠ p ∧ u ≠ w_pick ∧ p ≠ w_pick ∧
      Collinear (Process.toZ u) (Process.toZ p) (Process.toZ w_pick) ∧
      RB2 < rInfVec (primVec ((p.1 : ℤ) - (w_pick.1 : ℤ), (p.2 : ℤ) - (w_pick.2 : ℤ)))
  set S_b1virt : Finset (Fin n × Fin n) :=
    ((band1LinesMeeting (R0 := R0) C).filter fun l => v l = true).biUnion fun l =>
      latticeLinePts l.dir l.toLatticeIntercept ∩ (st.openSet ∩ C)
  set S_thin : Finset (Fin n × Fin n) := (st.openSet ∩ C).filter fun u => t u = true
  have hSub : (st.openSet \ st'.openSet) ∩ C ⊆
      (({w_pick} ∪ S_b1real) ∪ (S_b2 ∪ S_b3)) ∪ (S_b1virt ∪ S_thin) := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huDiff, huC⟩
    rcases Finset.mem_sdiff.mp huDiff with ⟨huO, huNotO'⟩
    have huOC : u ∈ st.openSet ∩ C := Finset.mem_inter.mpr ⟨huO, huC⟩
    have hNotSurv : u ∈ geometricBlocked st.placed w_pick ∨
        (∃ l : PaperBand1LineIdx n R0, w_pick ∈ spec.linePts l ∧ st.lineState l = 1 ∧ u ∈ spec.linePts l) ∨
        (∃ l : PaperBand1LineIdx n R0, v l = true ∧ u ∈ spec.linePts l) ∨
        t u = true := by
      by_contra hNo; push Not at hNo
      rcases hNo with ⟨hNoG, hNoR, hNoV, hNoT⟩
      apply huNotO'
      unfold st' stepFromCoins
      dsimp only
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huO, ?_⟩, ?_⟩
      · simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or, not_exists]
        refine ⟨⟨hNoG, fun l hl => ?_⟩, fun l hl => ?_⟩
        · split_ifs at hl with hC
          · exact hNoR l hC.1 hC.2 hl
          · exact Finset.notMem_empty u hl
        · by_cases hVF : (st.lineState l).1 < 2 ∧ w_pick ∉ spec.linePts l ∧ v l = true
          · by_cases hN2 : (if (st.lineState l).1 < 2 ∧ w_pick ∉ spec.linePts l ∧ v l = true then
                bumpLineState (if w_pick ∈ spec.linePts l then bumpLineState (st.lineState l) else st.lineState l)
              else if w_pick ∈ spec.linePts l then bumpLineState (st.lineState l) else st.lineState l) = 2
            · rw [if_pos ⟨hVF, hN2⟩] at hl; exact hNoV l hVF.2.2 hl
            · rw [if_neg (fun h => hN2 h.2)] at hl; exact Finset.notMem_empty u hl
          · rw [if_neg (fun h => hVF h.1)] at hl; exact Finset.notMem_empty u hl
      · cases htu : t u
        · rfl
        · exact absurd htu hNoT
    rcases hNotSurv with hGeom | ⟨l, hwL, _, huL⟩ | ⟨l, hvl, huL⟩ | hThin
    · rcases (Finset.mem_filter.mp hGeom).2 with rfl | ⟨p, hpPl, hCol0⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
      · have hCol : Collinear (Process.toZ u) (Process.toZ p) (Process.toZ w_pick) := by
          unfold Collinear at hCol0 ⊢; linarith
        by_cases huw : u = w_pick
        · subst huw; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
        have hup : u ≠ p := fun h => Finset.disjoint_left.mp hDisj huO (h ▸ hpPl)
        have hpw : p ≠ w_pick := fun h => Finset.disjoint_left.mp hDisj hwOpen (h ▸ hpPl)
        set Δ : ℤ × ℤ := ((p.1 : ℤ) - (w_pick.1 : ℤ), (p.2 : ℤ) - (w_pick.2 : ℤ))
        have hΔNe : Δ ≠ (0, 0) := sub_toZ_ne_zero_rs hpw.symm
        set r : ℕ := rInfVec (primVec Δ)
        have hrPos : 0 < r := by
          have hpNe : primVec Δ ≠ (0, 0) := primVec_ne_zero_rs hΔNe
          unfold r rInfVec; by_contra h0
          exact hpNe (Prod.ext (Int.natAbs_eq_zero.mp (by omega)) (Int.natAbs_eq_zero.mp (by omega)))
        by_cases hr1 : r ≤ R0
        · -- Subcase 1a: `1 ≤ r ≤ R0`, so `u` lies on the Band-1 line through `w_pick` in direction `paperBand1CanonDir (primVec Δ)`.
          let dIdx : PaperBand1DirIdx R0 :=
            ⟨paperBand1CanonDir (primVec Δ), paperBand1CanonDir_mem (isPrimitiveVec_primVec hΔNe) hrPos hr1⟩
          have huLine : u ∈ latticeLinePts (band1LineOfPtDir dIdx w_pick).dir
              (band1LineOfPtDir dIdx w_pick).toLatticeIntercept := by
            rw [paperBand1Line_mem_iff]
            have hDetΔ : det2 Δ ((u.1 : ℤ) - (w_pick.1 : ℤ), (u.2 : ℤ) - (w_pick.2 : ℤ)) = 0 := by
              have hc := (collinear_iff_det2_eq_zero _ _ _).mp hCol
              dsimp only [Process.toZ, det2, Δ] at hc ⊢; linarith
            rw [← mul_primVec_eq Δ, det2_smul_left] at hDetΔ
            have hg : ((gcdVec Δ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (gcdVec_pos_of_ne_zero hΔNe).ne'
            have hDetP : det2 (primVec Δ) ((u.1 : ℤ) - (w_pick.1 : ℤ), (u.2 : ℤ) - (w_pick.2 : ℤ)) = 0 :=
              (mul_eq_zero.mp hDetΔ).resolve_left hg
            have hDetE : det2 dIdx.1 ((u.1 : ℤ) - (w_pick.1 : ℤ), (u.2 : ℤ) - (w_pick.2 : ℤ)) = 0 :=
              paperBand1CanonDir_det2_zero (primVec_ne_zero_rs hΔNe) hDetP
            unfold det2 at hDetE; dsimp only at hDetE
            change paperBand1InterceptInt dIdx.1 (u.1.1 : ℤ) (u.2.1 : ℤ) =
              paperBand1InterceptInt dIdx.1 (w_pick.1.1 : ℤ) (w_pick.2.1 : ℤ)
            unfold paperBand1InterceptInt
            split_ifs with h10 h01
            · rw [h10] at hDetE; dsimp only at hDetE; linarith
            · rw [h01] at hDetE; dsimp only at hDetE; linarith
            · linarith
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨dIdx, Finset.mem_univ dIdx, Finset.mem_inter.mpr ⟨huLine, huOC⟩⟩)))
        · by_cases hr2 : r ≤ RB2
          · -- Subcase 1b: `R0 < r ≤ RB2`, so `u ∈ band2KillerSet spec st w_pick ∩ C = S_b2`!
            have huB2 : u ∈ S_b2 := by
              refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨huO, p, hpPl, ?_⟩, huC⟩
              change isLatticeBand2Triple R0 RB2 p u w_pick
              have hCol' : Collinear (Process.toZ p) (Process.toZ u) (Process.toZ w_pick) := by
                have hc := (collinear_iff_det2_eq_zero _ _ _).mp hCol
                rw [collinear_iff_det2_eq_zero]; dsimp only [Process.toZ, det2] at hc ⊢; linarith
              have hu1 : ((u.1 : ℤ) - (p.1 : ℤ), (u.2 : ℤ) - (p.2 : ℤ)) ≠ (0, 0) := sub_toZ_ne_zero_rs hup.symm
              have hDet12 : det2 ((u.1 : ℤ) - (p.1 : ℤ), (u.2 : ℤ) - (p.2 : ℤ)) Δ = 0 := by
                have hc := (collinear_iff_det2_eq_zero _ _ _).mp hCol
                dsimp only [Process.toZ, det2, Δ] at hc ⊢; linarith
              have hEqR := primVec_rInf_eq_of_det2_zero hu1 hΔNe hDet12
              exact ⟨hup.symm, huw, hpw, hCol', by omega, by omega⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ huB2))
          · -- Subcase 1c: `RB2 < r`, so `u ∈ S_b3`!
            have hrGt : RB2 < rInfVec (primVec ((p.1 : ℤ) - (w_pick.1 : ℤ), (p.2 : ℤ) - (w_pick.2 : ℤ))) := by
              change RB2 < r; omega
            have huB3 : u ∈ S_b3 :=
              Finset.mem_filter.mpr ⟨huOC, p, hpPl, hup, huw, hpw, hCol, hrGt⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ huB3))
    · -- Case 2: real Band-1 line closure through `w_pick`!
      have hlEq : l = band1LineOfPtDir l.dirIdx w_pick :=
        (mem_latticeLinePts_iff_eq_band1LineOfPtDir l w_pick).mp hwL
      have huLine : u ∈ latticeLinePts (band1LineOfPtDir l.dirIdx w_pick).dir
          (band1LineOfPtDir l.dirIdx w_pick).toLatticeIntercept := hlEq ▸ huL
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨l.dirIdx, Finset.mem_univ _, Finset.mem_inter.mpr ⟨huLine, huOC⟩⟩)))
    · -- Case 3: virtual Band-1 line closure meeting `C`!
      have hlMeet : l ∈ band1LinesMeeting (R0 := R0) C :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨u, Finset.mem_inter.mpr ⟨huL, huC⟩⟩⟩
      exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨hlMeet, hvl⟩, Finset.mem_inter.mpr ⟨huL, huOC⟩⟩))
    · -- Case 4: thinning coin `t u = true`!
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huOC, hThin⟩))
  -- Bound each of the 6 pieces cleanly:
  have hCard1 : (({w_pick} : Finset (Fin n × Fin n)).card : ℝ) = 1 := by simp
  have hCardB1real : (S_b1real.card : ℝ) ≤ (Fintype.card (PaperBand1DirIdx R0) : ℝ) * B1_cap := by
    have hNat : S_b1real.card ≤ ∑ d : PaperBand1DirIdx R0,
        (latticeLinePts (band1LineOfPtDir d w_pick).dir (band1LineOfPtDir d w_pick).toLatticeIntercept ∩ (st.openSet ∩ C)).card :=
      Finset.card_biUnion_le
    calc (S_b1real.card : ℝ)
        ≤ ∑ d : PaperBand1DirIdx R0,
            ((latticeLinePts (band1LineOfPtDir d w_pick).dir (band1LineOfPtDir d w_pick).toLatticeIntercept ∩ (st.openSet ∩ C)).card : ℝ) := by
          exact_mod_cast hNat
      _ ≤ ∑ _d : PaperBand1DirIdx R0, B1_cap := Finset.sum_le_sum fun d _ => hB1Cap (band1LineOfPtDir d w_pick)
      _ = (Fintype.card (PaperBand1DirIdx R0) : ℝ) * B1_cap := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCardB2 : (S_b2.card : ℝ) ≤ B2_cap := hB2Cap
  have hCardB3 : (S_b3.card : ℝ) ≤ (band3CollinearPairs RB2 w_pick st.placed (st.openSet ∩ C) : ℝ) := by
    have hNat : S_b3.card ≤ band3CollinearPairs RB2 w_pick st.placed (st.openSet ∩ C) := by
      unfold band3CollinearPairs
      have hEx : ∀ u ∈ S_b3, ∃ p ∈ st.placed, u ≠ p ∧ u ≠ w_pick ∧ p ≠ w_pick ∧
          Collinear (Process.toZ u) (Process.toZ p) (Process.toZ w_pick) ∧
          RB2 < rInfVec (primVec ((p.1 : ℤ) - (w_pick.1 : ℤ), (p.2 : ℤ) - (w_pick.2 : ℤ))) :=
        fun u hu => (Finset.mem_filter.mp hu).2
      let f : (Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n) := fun u =>
        if h : u ∈ S_b3 then (Classical.choose (hEx u h), u) else (u, u)
      refine Finset.card_le_card_of_injOn f (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ hEq => ?_)
      · have huF : u ∈ S_b3 := hu
        dsimp only [f]; rw [dif_pos huF]
        rcases Classical.choose_spec (hEx u huF) with ⟨hpPl, hup, huw, hpw, hCol, hB3⟩
        have hCol' : Collinear (Process.toZ w_pick) (Process.toZ (Classical.choose (hEx u huF))) (Process.toZ u) := by
          unfold Collinear Process.toZ at hCol ⊢; dsimp only at hCol ⊢; linear_combination -hCol
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpPl, (Finset.mem_filter.mp huF).1⟩,
          hpw.symm, huw.symm, hup.symm, hCol', hB3⟩
      · have hu₁F : u₁ ∈ S_b3 := hu₁; have hu₂F : u₂ ∈ S_b3 := hu₂
        dsimp only [f] at hEq; rw [dif_pos hu₁F, dif_pos hu₂F] at hEq
        exact congrArg Prod.snd hEq
    exact_mod_cast hNat
  have hCardB1virt : (S_b1virt.card : ℝ) ≤ B1_cap * bernHitCount (band1LinesMeeting (R0 := R0) C) v := by
    have hNat : S_b1virt.card ≤ ∑ l ∈ (band1LinesMeeting (R0 := R0) C).filter (fun l => v l = true),
        (latticeLinePts l.dir l.toLatticeIntercept ∩ (st.openSet ∩ C)).card := Finset.card_biUnion_le
    calc (S_b1virt.card : ℝ)
        ≤ ∑ l ∈ (band1LinesMeeting (R0 := R0) C).filter (fun l => v l = true),
            ((latticeLinePts l.dir l.toLatticeIntercept ∩ (st.openSet ∩ C)).card : ℝ) := by exact_mod_cast hNat
      _ ≤ ∑ _l ∈ (band1LinesMeeting (R0 := R0) C).filter (fun l => v l = true), B1_cap :=
            Finset.sum_le_sum fun l _ => hB1Cap l
      _ = (((band1LinesMeeting (R0 := R0) C).filter (fun l => v l = true)).card : ℝ) * B1_cap := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = B1_cap * bernHitCount (band1LinesMeeting (R0 := R0) C) v := by
            rw [bernHitCount_eq_card_filter]; ring
  have hCardThin : (S_thin.card : ℝ) = bernHitCount (st.openSet ∩ C) t :=
    (bernHitCount_eq_card_filter (st.openSet ∩ C) t).symm
  have hUnionNat : ((st.openSet \ st'.openSet) ∩ C).card ≤
      ({w_pick} : Finset _).card + S_b1real.card + S_b2.card + S_b3.card + S_b1virt.card + S_thin.card := by
    have h0 := Finset.card_le_card hSub
    have h1 := Finset.card_union_le (({w_pick} ∪ S_b1real) ∪ (S_b2 ∪ S_b3)) (S_b1virt ∪ S_thin)
    have h2 := Finset.card_union_le ({w_pick} ∪ S_b1real) (S_b2 ∪ S_b3)
    have h3 := Finset.card_union_le ({w_pick} : Finset _) S_b1real
    have h4 := Finset.card_union_le S_b2 S_b3
    have h5 := Finset.card_union_le S_b1virt S_thin
    omega
  have hUnionR : (((st.openSet \ st'.openSet) ∩ C).card : ℝ) ≤
      (({w_pick} : Finset _).card : ℝ) + (S_b1real.card : ℝ) + (S_b2.card : ℝ) +
      (S_b3.card : ℝ) + (S_b1virt.card : ℝ) + (S_thin.card : ℝ) := by exact_mod_cast hUnionNat
  linarith

/-- Elementary lattice-line cardinality bound: every primitive line of height `r = rInfVec d > 0`
    contains at most `n / r + 1` points in `[0, n)²`. -/
lemma card_lineThroughPt_le_div_rInf_add_one {n : ℕ}
    {d : ℤ × ℤ} (hdPrim : IsPrimitiveVec d) (hdNe : d ≠ (0, 0)) (v : Fin n × Fin n) :
    ((lineThroughPt d v).card : ℝ) ≤ (n : ℝ) / (rInfVec d : ℝ) + 1 := by
  set S := lineThroughPt d v
  have hrPosNat : 0 < rInfVec d := by
    unfold rInfVec; by_contra h0
    exact hdNe (Prod.ext (Int.natAbs_eq_zero.mp (by omega)) (Int.natAbs_eq_zero.mp (by omega)))
  have hrPos : (0 : ℝ) < (rInfVec d : ℝ) := Nat.cast_pos.mpr hrPosNat
  by_cases hNE : S.Nonempty
  · rcases hNE with ⟨p₀, hp₀⟩
    have hParam : ∀ q ∈ S, ∃ t : ℤ,
        (q.1.1 : ℤ) - (p₀.1.1 : ℤ) = t * d.1 ∧ (q.2.1 : ℤ) - (p₀.2.1 : ℤ) = t * d.2 := by
      intro q hq
      have hqL : d.1 * (q.2.1 : ℤ) - d.2 * (q.1.1 : ℤ) = d.1 * (v.2.1 : ℤ) - d.2 * (v.1.1 : ℤ) :=
        (Finset.mem_filter.mp hq).2
      have hpL : d.1 * (p₀.2.1 : ℤ) - d.2 * (p₀.1.1 : ℤ) = d.1 * (v.2.1 : ℤ) - d.2 * (v.1.1 : ℤ) :=
        (Finset.mem_filter.mp hp₀).2
      have hDet : det2 d ((q.1.1 : ℤ) - (p₀.1.1 : ℤ), (q.2.1 : ℤ) - (p₀.2.1 : ℤ)) = 0 := by
        unfold det2; dsimp only; linarith
      have hEq := primitive_det_zero_int_line_param hdPrim hDet
      exact ⟨_, (congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
    let tOf : Fin n × Fin n → ℤ := fun q => if h : q ∈ S then Classical.choose (hParam q h) else 0
    have htSpec : ∀ q (hq : q ∈ S),
        (q.1.1 : ℤ) - (p₀.1.1 : ℤ) = tOf q * d.1 ∧ (q.2.1 : ℤ) - (p₀.2.1 : ℤ) = tOf q * d.2 := fun q hq => by
      dsimp only [tOf]; rw [dif_pos hq]; exact Classical.choose_spec (hParam q hq)
    have htInj : Set.InjOn tOf (S : Set (Fin n × Fin n)) := by
      intro q₁ hq₁ q₂ hq₂ hEq
      have h1 := htSpec q₁ hq₁; have h2 := htSpec q₂ hq₂; rw [hEq] at h1
      have hx : (q₁.1.1 : ℤ) = (q₂.1.1 : ℤ) := by linarith [h1.1, h2.1]
      have hy : (q₁.2.1 : ℤ) = (q₂.2.1 : ℤ) := by linarith [h1.2, h2.2]
      exact Prod.ext (Fin.ext (Int.ofNat.inj hx)) (Fin.ext (Int.ofNat.inj hy))
    set T : Finset ℤ := S.image tOf
    have hTCard : T.card = S.card := Finset.card_image_of_injOn htInj
    have hTNE : T.Nonempty := ⟨tOf p₀, Finset.mem_image_of_mem tOf hp₀⟩
    set tMin := T.min' hTNE
    set tMax := T.max' hTNE
    have hMinLeMax : tMin ≤ tMax := Finset.min'_le T tMax (Finset.max'_mem T hTNE)
    have hCardLeSpan : (S.card : ℝ) ≤ ((tMax - tMin : ℤ) : ℝ) + 1 := by
      have hSubIcc : T ⊆ Finset.Icc tMin tMax := fun t ht =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le T t ht, Finset.le_max' T t ht⟩
      have hNat : S.card ≤ (tMax - tMin).toNat + 1 := by
        rw [← hTCard]
        have h1 := Finset.card_le_card hSubIcc
        rw [Int.card_Icc] at h1; omega
      have hCast : (S.card : ℝ) ≤ (((tMax - tMin).toNat : ℕ) : ℝ) + 1 := by exact_mod_cast hNat
      have hToNat : (((tMax - tMin).toNat : ℕ) : ℝ) = ((tMax - tMin : ℤ) : ℝ) := by
        have hEqZ : ((tMax - tMin).toNat : ℤ) = tMax - tMin := Int.toNat_of_nonneg (by omega)
        exact_mod_cast hEqZ
      linarith
    rcases Finset.mem_image.mp (Finset.min'_mem T hTNE) with ⟨qMin, hqMinS, hqMinT⟩
    rcases Finset.mem_image.mp (Finset.max'_mem T hTNE) with ⟨qMax, hqMaxS, hqMaxT⟩
    have h1 := htSpec qMin hqMinS; rw [hqMinT] at h1
    have h2 := htSpec qMax hqMaxS; rw [hqMaxT] at h2
    have hdx : (tMax - tMin) * d.1 = (qMax.1.1 : ℤ) - (qMin.1.1 : ℤ) := by linarith [h1.1, h2.1]
    have hdy : (tMax - tMin) * d.2 = (qMax.2.1 : ℤ) - (qMin.2.1 : ℤ) := by linarith [h1.2, h2.2]
    have hSpanNN : (0 : ℤ) ≤ tMax - tMin := by omega
    have hAbsX : (tMax - tMin) * (d.1.natAbs : ℤ) ≤ (n : ℤ) := by
      have hA : |((tMax - tMin) * d.1)| = (tMax - tMin) * (d.1.natAbs : ℤ) := by
        rw [abs_mul, abs_of_nonneg hSpanNN, Int.abs_eq_natAbs]
      rw [← hA, hdx, abs_le]; constructor <;> omega
    have hAbsY : (tMax - tMin) * (d.2.natAbs : ℤ) ≤ (n : ℤ) := by
      have hA : |((tMax - tMin) * d.2)| = (tMax - tMin) * (d.2.natAbs : ℤ) := by
        rw [abs_mul, abs_of_nonneg hSpanNN, Int.abs_eq_natAbs]
      rw [← hA, hdy, abs_le]; constructor <;> omega
    have hProdZ : (tMax - tMin) * (rInfVec d : ℤ) ≤ (n : ℤ) := by
      unfold rInfVec
      rcases le_total d.1.natAbs d.2.natAbs with h | h
      · rw [max_eq_right h]; exact hAbsY
      · rw [max_eq_left h]; exact hAbsX
    have hProdR : ((tMax - tMin : ℤ) : ℝ) * (rInfVec d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hProdZ
    have hSpanDiv : ((tMax - tMin : ℤ) : ℝ) ≤ (n : ℝ) / (rInfVec d : ℝ) :=
      (le_div_iff₀ hrPos).mpr hProdR
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hNE, Finset.card_empty, Nat.cast_zero]
    positivity

/-- **DETERMINISTIC BAND-2 KILLER INTERSECTION CAP ON ANY LIVE CELL (`band2KillerSet_inter_cell_card_le_of_not_band2Rules`)**:
    Combines `¬ ruleExtBand2Hazard`, `¬ ruleExtBand2SubstOpen`, and `¬ ruleExtBand2CornerGrazingLive`
    on ANY live cell `c` (`k ≤ exitTick c`)! -/
lemma band2KillerSet_inter_cell_card_le_of_not_band2Rules
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (hR0 : 0 < R0) (hRB2LeN : RB2 ≤ n)
    {C0 uMax eta1 : ℝ}
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (hkN : k.1 < Nat.floor (certMass * (n : ℝ)))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hNotHaz : ¬ ruleExtBand2Hazard R0 RB2 C0 eta1 k pref)
    (hNotSubst : ¬ ruleExtBand2SubstOpen hn R0 M_dir RB2 C0 uMax eta1 k pref)
    (hNotGraz : ¬ ruleExtBand2CornerGrazingLive hn R0 M_dir RB2 C0 uMax eta1 k pref)
    (c : PaperRefinedCell R0) (hcFin : c ∈ paperRefinedCellFinset R0 M_dir)
    (hcLive : paperRefinedCellIsLive R0 c) (hkEx : k.1 ≤ paperRefinedCellExitTick n R0 c)
    (w_pick : Fin n × Fin n) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := pref (Fin.last k.1)
    let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c
    (((band2KillerSet spec st w_pick) ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤
      (9 * C0 * eta1 * Real.log (n : ℝ)) *
        ((102 / 100 : ℝ) * band2Riccati 0 * (2 * (n : ℝ)) * qSl +
          (RB2 : ℝ) * (16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl +
            (extMomentOrder n : ℝ)))) := by
  intro spec st qSl
  set C := paperRefinedCellPts hn R0 M_dir c
  have hHazLe : (∑ p ∈ st.placed, band2SiteWeight R0 RB2 w_pick p) ≤ 9 * C0 * eta1 * Real.log (n : ℝ) := by
    by_contra hGt; push Not at hGt; exact hNotHaz ⟨w_pick, hGt.le⟩
  let L_of (p : Fin n × Fin n) : Finset (Fin n × Fin n) :=
    let Δ : ℤ × ℤ := ((p.1 : ℤ) - (w_pick.1 : ℤ), (p.2 : ℤ) - (w_pick.2 : ℤ))
    let r := rInfVec (primVec Δ)
    if R0 < r ∧ r ≤ RB2 then lineThroughPt (canonDir (primVec Δ)) w_pick ∩ (st.openSet ∩ C) else ∅
  have hCover : band2KillerSet spec st w_pick ∩ C ⊆ st.placed.biUnion L_of := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huB2, huC⟩
    rcases Finset.mem_filter.mp huB2 with ⟨huO, p, hpPl, hTrip⟩
    change isLatticeBand2Triple R0 RB2 p u w_pick at hTrip
    rcases hTrip with ⟨hpu, huw, hpw, hCol, hGtR0, hLeRB2⟩
    have hu1 : ((u.1 : ℤ) - (p.1 : ℤ), (u.2 : ℤ) - (p.2 : ℤ)) ≠ (0, 0) := sub_toZ_ne_zero_rs hpu
    have hu2 : ((p.1 : ℤ) - (w_pick.1 : ℤ), (p.2 : ℤ) - (w_pick.2 : ℤ)) ≠ (0, 0) := sub_toZ_ne_zero_rs hpw.symm
    have hDet12 : det2 ((u.1 : ℤ) - (p.1 : ℤ), (u.2 : ℤ) - (p.2 : ℤ))
        ((p.1 : ℤ) - (w_pick.1 : ℤ), (p.2 : ℤ) - (w_pick.2 : ℤ)) = 0 := by
      have hc := (collinear_iff_det2_eq_zero _ _ _).mp hCol
      dsimp only [Process.toZ, det2] at hc ⊢; linarith
    have hEqR := primVec_rInf_eq_of_det2_zero hu1 hu2 hDet12
    have hInBand : R0 < rInfVec (primVec ((p.1 : ℤ) - (w_pick.1 : ℤ), (p.2 : ℤ) - (w_pick.2 : ℤ))) ∧
        rInfVec (primVec ((p.1 : ℤ) - (w_pick.1 : ℤ), (p.2 : ℤ) - (w_pick.2 : ℤ))) ≤ RB2 :=
      ⟨hEqR ▸ hGtR0, hEqR ▸ hLeRB2⟩
    refine Finset.mem_biUnion.mpr ⟨p, hpPl, ?_⟩
    dsimp only [L_of]; rw [if_pos hInBand]
    refine Finset.mem_inter.mpr ⟨?_, Finset.mem_inter.mpr ⟨huO, huC⟩⟩
    unfold lineThroughPt latticeLinePts
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
    set Δ : ℤ × ℤ := ((p.1 : ℤ) - (w_pick.1 : ℤ), (p.2 : ℤ) - (w_pick.2 : ℤ))
    have hDetΔU : det2 Δ ((u.1 : ℤ) - (w_pick.1 : ℤ), (u.2 : ℤ) - (w_pick.2 : ℤ)) = 0 := by
      have hc := (collinear_iff_det2_eq_zero _ _ _).mp hCol
      dsimp only [Process.toZ, det2, Δ] at hc ⊢; linarith
    rw [← mul_primVec_eq Δ, det2_smul_left] at hDetΔU
    have hg : ((gcdVec Δ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (gcdVec_pos_of_ne_zero hu2).ne'
    have hDetU : det2 (primVec Δ) ((u.1 : ℤ) - (w_pick.1 : ℤ), (u.2 : ℤ) - (w_pick.2 : ℤ)) = 0 :=
      (mul_eq_zero.mp hDetΔU).resolve_left hg
    unfold det2 at hDetU; dsimp only at hDetU
    unfold canonDir; split_ifs <;> linarith
  set B_fac : ℝ := (102 / 100 : ℝ) * band2Riccati 0 * (2 * (n : ℝ)) * qSl +
    (RB2 : ℝ) * (16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl + (extMomentOrder n : ℝ)))
  have hQSlNN : 0 ≤ qSl := (Real.exp_pos _).le
  have hRicNN : 0 ≤ band2Riccati 0 := by unfold band2Riccati; norm_num
  have hBfacNN : 0 ≤ B_fac := by
    dsimp only [B_fac]
    have hPowNN : 0 ≤ (n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0) :=
      Real.rpow_nonneg (Nat.cast_nonneg n) _
    positivity
  have hPerP : ∀ p ∈ st.placed, ((L_of p).card : ℝ) ≤ band2SiteWeight R0 RB2 w_pick p * B_fac := by
    intro p _
    set Δ : ℤ × ℤ := ((p.1 : ℤ) - (w_pick.1 : ℤ), (p.2 : ℤ) - (w_pick.2 : ℤ))
    set r : ℕ := rInfVec (primVec Δ)
    by_cases hInBand : R0 < r ∧ r ≤ RB2
    · dsimp only [L_of]; rw [if_pos hInBand]
      have hΔNe : Δ ≠ (0, 0) := by
        intro h0; have : r = 0 := by simp [r, h0, primVec, rInfVec]
        omega
      have hrPos : 0 < r := lt_trans hR0 hInBand.1
      have hrPosR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrPos
      set d : ℤ × ℤ := canonDir (primVec Δ)
      have hdRinf : rInfVec d = r := rInfVec_canonDir (primVec Δ)
      have hdPrim : IsPrimitiveVec d := isPrimitiveVec_canonDir (isPrimitiveVec_primVec hΔNe)
      have hdNe : d ≠ (0, 0) := by
        intro h0; have : r = 0 := by rw [h0] at hdRinf; simp [rInfVec] at hdRinf; exact hdRinf.symm
        omega
      have hdMem : d ∈ canonPrimDirsOfHeight r :=
        canonDir_mem_canonPrimDirsOfHeight (primVec_ne_zero_rs hΔNe) (isPrimitiveVec_primVec hΔNe)
      have hWtEq : band2SiteWeight R0 RB2 w_pick p = 1 / (r : ℝ) := by
        unfold band2SiteWeight; dsimp only; exact if_pos hInBand
      have hrMemIoc : r ∈ Finset.Ioc R0 RB2 := Finset.mem_Ioc.mpr hInBand
      rw [hWtEq]
      by_cases hSubst : isBand2SubstCell hn R0 M_dir (lineThroughPt d w_pick) c
      · have hLeS : ((lineThroughPt d w_pick ∩ (st.openSet ∩ C)).card : ℝ) ≤
            (102 / 100 : ℝ) * band2Riccati 0 * subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c (lineThroughPt d w_pick ∩ C) := by
          by_contra hGt; push Not at hGt
          exact hNotSubst ⟨w_pick, r, hrMemIoc, d, hdMem, c, hcFin, hcLive, hkEx, hSubst, hGt⟩
        have hCardL : ((lineThroughPt d w_pick ∩ C).card : ℝ) ≤ 2 * (n : ℝ) / (r : ℝ) := by
          have h1 : ((lineThroughPt d w_pick ∩ C).card : ℝ) ≤ ((lineThroughPt d w_pick).card : ℝ) := by
            exact_mod_cast Finset.card_le_card Finset.inter_subset_left
          have h2 := card_lineThroughPt_le_div_rInf_add_one hdPrim hdNe w_pick
          rw [hdRinf] at h2
          have h1Le : (1 : ℝ) ≤ (n : ℝ) / (r : ℝ) :=
            (le_div_iff₀ hrPosR).mpr (by rw [one_mul]; exact_mod_cast le_trans hInBand.2 hRB2LeN)
          have hTwo : 2 * (n : ℝ) / (r : ℝ) = (n : ℝ) / (r : ℝ) + (n : ℝ) / (r : ℝ) := by ring
          linarith
        have hBetaBds : ∀ d' : PaperBand1DirIdx R0,
            0 ≤ band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k.1 d'.1 (c.band1Band d') ∧
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k.1 d'.1 (c.band1Band d') ≤ 1 := fun d' => by
          unfold band1BetaTotStepGen
          exact ⟨by unfold betaTotOf; have := band1ParamOfLoad_nonneg (band1CumLoadStepGen (gridTreeGet certStageGrid)
            (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k.1 d'.1 (c.band1Band d')); positivity,
            betaTotOf_band1ParamOfLoad_le_one _⟩
        have hQHatLeQSl : concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c ≤ qSl := by
          unfold concreteQHatGen
          have hProdLe1 : (∏ d' : PaperBand1DirIdx R0,
              band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                (certStageOfStep n) M_dir n k.1 d'.1 (c.band1Band d')) ≤ 1 := by
            calc _ ≤ ∏ _d' : PaperBand1DirIdx R0, (1 : ℝ) :=
                  Finset.prod_le_prod₀ (fun d' _ => (hBetaBds d').1) (fun d' _ => (hBetaBds d').2)
              _ = 1 := by simp
          calc _ ≤ 1 * qSl := mul_le_mul_of_nonneg_right hProdLe1 hQSlNN
            _ = qSl := one_mul _
        have hSubQ : subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c (lineThroughPt d w_pick ∩ C) ≤
            (2 * (n : ℝ) / (r : ℝ)) * qSl := by
          unfold subsetQRef
          have hQHatNN : 0 ≤ concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c := by
            unfold concreteQHatGen
            exact mul_nonneg (Finset.prod_nonneg fun d' _ => (hBetaBds d').1) hQSlNN
          exact mul_le_mul hCardL hQHatLeQSl hQHatNN (by positivity)
        have hFirst : ((lineThroughPt d w_pick ∩ (st.openSet ∩ C)).card : ℝ) ≤
            (1 / (r : ℝ)) * ((102 / 100 : ℝ) * band2Riccati 0 * (2 * (n : ℝ)) * qSl) := by
          calc _ ≤ (102 / 100 : ℝ) * band2Riccati 0 * ((2 * (n : ℝ) / (r : ℝ)) * qSl) :=
                le_trans hLeS (mul_le_mul_of_nonneg_left hSubQ (by positivity))
            _ = (1 / (r : ℝ)) * ((102 / 100 : ℝ) * band2Riccati 0 * (2 * (n : ℝ)) * qSl) := by ring
        have hSecondNN : 0 ≤ (1 / (r : ℝ)) * ((RB2 : ℝ) *
            (16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl + (extMomentOrder n : ℝ)))) := by
          have hPowNN : 0 ≤ (n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0) :=
            Real.rpow_nonneg (Nat.cast_nonneg n) _
          positivity
        dsimp only [B_fac]; linarith
      · have hLeG : ((lineThroughPt d w_pick ∩ (st.openSet ∩ C)).card : ℝ) ≤
            16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl + (extMomentOrder n : ℝ)) := by
          by_contra hGt; push Not at hGt
          exact hNotGraz ⟨hkN, w_pick, r, hrMemIoc, d, hdMem, c, hcFin, hcLive, hkEx, hSubst, hGt⟩
        have hRB2Div : (1 : ℝ) ≤ (1 / (r : ℝ)) * (RB2 : ℝ) := by
          rw [one_div_mul_eq_div, le_div_iff₀ hrPosR, one_mul]; exact_mod_cast hInBand.2
        have hGNN : 0 ≤ 16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl + (extMomentOrder n : ℝ)) := by
          have hPowNN : 0 ≤ (n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0) :=
            Real.rpow_nonneg (Nat.cast_nonneg n) _
          positivity
        have hFirstNN : 0 ≤ (1 / (r : ℝ)) * ((102 / 100 : ℝ) * band2Riccati 0 * (2 * (n : ℝ)) * qSl) := by positivity
        have hSecond := mul_le_mul_of_nonneg_right hRB2Div hGNN
        dsimp only [B_fac]; linarith
    · dsimp only [L_of]; rw [if_neg hInBand, Finset.card_empty, Nat.cast_zero]
      have hWtNN : 0 ≤ band2SiteWeight R0 RB2 w_pick p := (band2SiteWeight_bounds hR0 w_pick p).1
      exact mul_nonneg hWtNN hBfacNN
  have hNat : (band2KillerSet spec st w_pick ∩ C).card ≤ ∑ p ∈ st.placed, (L_of p).card :=
    le_trans (Finset.card_le_card hCover) Finset.card_biUnion_le
  calc (((band2KillerSet spec st w_pick) ∩ C).card : ℝ)
      ≤ ∑ p ∈ st.placed, ((L_of p).card : ℝ) := by exact_mod_cast hNat
    _ ≤ ∑ p ∈ st.placed, band2SiteWeight R0 RB2 w_pick p * B_fac := Finset.sum_le_sum hPerP
    _ = (∑ p ∈ st.placed, band2SiteWeight R0 RB2 w_pick p) * B_fac := (Finset.sum_mul _ _ _).symm
    _ ≤ (9 * C0 * eta1 * Real.log (n : ℝ)) * B_fac := mul_le_mul_of_nonneg_right hHazLe hBfacNN

private lemma condExp_finset_sum_rs {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (k : ℕ)
    (s : Finset ι) (f : ι → Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ k (fun ω' => ∑ i ∈ s, f i ω') ω = ∑ i ∈ s, μ.condExp ℱ k (f i) ω := by
  induction s using Finset.induction_on with
  | empty => unfold FinProbSpace.condExp; simp
  | @insert a t ha ih =>
      have hFun : (fun ω' => ∑ i ∈ insert a t, f i ω') = fun ω' => f a ω' + ∑ i ∈ t, f i ω' :=
        funext fun ω' => Finset.sum_insert ha
      rw [hFun, μ.condExp_add ℱ k, ih, Finset.sum_insert ha]

private lemma band2_add_band3_le_step3DelProb_spec {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (v : Fin n × Fin n) (hvO : v ∈ st.openSet)
    (hNonempty : ∀ c' ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c').card ≠ 0)
    (hB2Col : ∀ p w v', spec.isBand2Triple p w v' → Collinear (Process.toZ p) (Process.toZ w) (Process.toZ v')) :
    band2DelProb spec k st v + band3DelProb spec k st v ≤ step3DelProb spec k st v := by
  have hPt : ∀ w ∈ st.openSet, ∀ virt : L_idx → Bool,
      (if w ∈ band2KillerSet spec st v then (1 : ℝ) else 0) +
      (if w ∈ band3KillerSet spec st v then (1 : ℝ) else 0) ≤
      if ¬ survAfterStep3 spec.linePts st w virt v then (1 : ℝ) else 0 := by
    intro w hw virt
    by_cases h2 : w ∈ band2KillerSet spec st v
    · have hNot3 : w ∉ band3KillerSet spec st v := fun h3 => (mem_band3KillerSet_spec spec st h3).2.2.1 h2
      have hDel : ¬ survAfterStep3 spec.linePts st w virt v :=
        (not_survAfterStep3_iff spec st hB2Col hvO hw virt).mpr (Or.inl h2)
      rw [if_pos h2, if_neg hNot3, if_pos hDel, add_zero]
    · by_cases h3 : w ∈ band3KillerSet spec st v
      · have hDel : ¬ survAfterStep3 spec.linePts st w virt v :=
          (not_survAfterStep3_iff spec st hB2Col hvO hw virt).mpr (Or.inr (Or.inl h3))
        rw [if_neg h2, if_pos h3, if_pos hDel, zero_add]
      · rw [if_neg h2, if_neg h3, add_zero]; split_ifs <;> norm_num
  have hAvg :
      (∑ c' ∈ spec.A_cur k, spec.pCell k c' * ((1 / ((st.openSet ∩ spec.cellPts c').card : ℝ)) *
        ∑ w ∈ st.openSet ∩ spec.cellPts c', ∑ virt : L_idx → Bool,
          bernWeight (pVirtOfState spec k st) virt *
            ((if w ∈ band2KillerSet spec st v then (1 : ℝ) else 0) +
             (if w ∈ band3KillerSet spec st v then (1 : ℝ) else 0)))) ≤
      step3DelProb spec k st v := by
    unfold step3DelProb
    refine Finset.sum_le_sum fun c' hc' => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun virt _ =>
        mul_le_mul_of_nonneg_left (hPt w (Finset.mem_inter.mp hw).1 virt)
          (bernWeight_nonneg (fun l => (pVirtOfState_bounds spec k st l).1)
            (fun l => (pVirtOfState_bounds spec k st l).2) virt)) (by positivity))
      (spec.hp0 k c' hc')
  have hLhsEq : (∑ c' ∈ spec.A_cur k, spec.pCell k c' * ((1 / ((st.openSet ∩ spec.cellPts c').card : ℝ)) *
        ∑ w ∈ st.openSet ∩ spec.cellPts c', ∑ virt : L_idx → Bool,
          bernWeight (pVirtOfState spec k st) virt *
            ((if w ∈ band2KillerSet spec st v then (1 : ℝ) else 0) +
             (if w ∈ band3KillerSet spec st v then (1 : ℝ) else 0)))) =
      band2DelProb spec k st v + band3DelProb spec k st v := by
    have hSplit : ∀ (E : Finset (Fin n × Fin n)),
        (∑ c' ∈ spec.A_cur k, spec.pCell k c' * ((1 / ((st.openSet ∩ spec.cellPts c').card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c', ∑ virt : L_idx → Bool,
            bernWeight (pVirtOfState spec k st) virt * (if w ∈ E then (1 : ℝ) else 0))) =
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') E := by
      intro E; unfold realHitProb
      refine Finset.sum_congr rfl fun c' hc' => ?_
      rw [ite_eq_right_iff.mpr fun h => absurd h (hNonempty c' hc')]
      congr 1
      have hIn : ∀ w ∈ st.openSet ∩ spec.cellPts c',
          (∑ virt : L_idx → Bool,
            bernWeight (pVirtOfState spec k st) virt * (if w ∈ E then (1 : ℝ) else 0)) =
          if w ∈ E then (1 : ℝ) else 0 := fun w _ => by rw [← Finset.sum_mul, sum_bernWeight, one_mul]
      rw [Finset.sum_congr rfl hIn]
      have hCard : (∑ w ∈ st.openSet ∩ spec.cellPts c', if w ∈ E then (1 : ℝ) else 0) =
          ((E ∩ (st.openSet ∩ spec.cellPts c')).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast congrArg Finset.card (by ext w; simp [and_comm])
      rw [hCard, one_div, inv_mul_eq_div]
    simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (hSplit (band2KillerSet spec st v)) (hSplit (band3KillerSet spec st v))
  exact hLhsEq ▸ hAvg

set_option maxHeartbeats 600000 in
/-- **EXACT WEIGHTED OPEN-SUM ONE-STEP DRIFT & `L¹` INCREMENT (`concretePaperSpecFull_weightedOpenSum_oneStep_drift`)**:
    For ANY nonnegative weight `W : (Fin n × Fin n) → ℝ` on a live cell `c`, `Z_W st := ∑ v ∈ st.openSet ∩ C, W v`
    is monotone decreasing along transitions and satisfies BOTH:
    1. Exact negative one-step drift matching `concreteQSlHatGen` up to `δ_Y + P_thin_max * (D * R1_max + H_sl_max)`, and
    2. Exact `L¹` expected increment `≤ (D * R1_max + spec.hLowMax k + barAlphaRate + δ_Y) * Z_W st`! -/
theorem concretePaperSpecFull_weightedOpenSum_oneStep_drift
    {n N k R0 M_dir RB2 : ℕ} (hn : 0 < n) (hk : k < N)
    {C0 uMax eta1 : ℝ}
    (W : (Fin n × Fin n) → ℝ) (hW0 : ∀ v, 0 ≤ W v)
    (c : PaperRefinedCell R0)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hCLive : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c,
      v ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).livePts k)
    (hB2Le : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c,
      band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
        (ω ⟨k, Nat.lt_succ_of_le hk.le⟩) v ≤
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k)
    (hThinLe1 : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k -
        band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
          (ω ⟨k, Nat.lt_succ_of_le hk.le⟩) v +
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub k v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {R1_max H_sl_max P_thin_max δ_Y : ℝ}
    (hR1Le : ∀ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c.band1Band d) ≤ R1_max)
    (hSlLe : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c,
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st v + band3DelProb spec k st v ≤ H_sl_max ∧
      pThinOfState spec k st v ≤ P_thin_max)
    (hDeltaB3 : ∀ v ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c,
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      |band3DelProb spec k st v -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_Y) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let C := paperRefinedCellPts hn R0 M_dir c
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let Z : FullProcessState n (PaperBand1LineIdx n R0) → ℝ := fun s => ∑ v ∈ s.openSet ∩ C, W v
    let D : ℕ := Fintype.card (PaperBand1DirIdx R0)
    let barAlphaRate : ℝ :=
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c * (Real.log (n : ℝ) / (n : ℝ))
    μ.condExp ℱ k (fun ω' => Z (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) - Z st) ω ≤
      -((spec.hLowMax k + barAlphaRate) - δ_Y - P_thin_max * ((D : ℝ) * R1_max + H_sl_max)) * Z st ∧
    μ.condExp ℱ k (fun ω' => |Z (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) - Z st|) ω ≤
      ((D : ℝ) * R1_max + spec.hLowMax k + barAlphaRate + δ_Y) * Z st := by
  intro spec μ ℱ C st Z D barAlphaRate
  have hFiber : μ.fiberProb ℱ k ω ≠ 0 := by
    have hPos : 0 < μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      exact lt_of_lt_of_le hProb
        (Finset.single_le_sum (f := fun ω' => if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' else 0)
          (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω) |> fun h => by simpa using h)
    exact hPos.ne'
  have hB2Col : ∀ p w v', spec.isBand2Triple p w v' → Collinear (Process.toZ p) (Process.toZ w) (Process.toZ v') :=
    fun _ _ _ h => h.2.2.2.1
  -- On every positive-probability path in the `k`-fiber, `st'.openSet ⊆ st.openSet`, so `Z st' - Z st = - ∑_{v ∈ st.openSet ∩ C} W v * 1_{v ∉ st'.openSet}`!
  have hFiberDiff : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' →
      Z (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) - Z st =
        -(∑ v ∈ st.openSet ∩ C, W v * (if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0)) := by
    intro ω' hH hPos'
    have hSub := step_openSet_subset_of_fiber_pos_rs spec hk ω ω' hH hPos'
    have hSumEq : Z (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) =
        ∑ v ∈ st.openSet ∩ C, if v ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then W v else 0 := by
      dsimp only [Z]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v; simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun ⟨hv1, hvC⟩ => ⟨⟨hSub hv1, hvC⟩, hv1⟩, fun ⟨⟨_, hvC⟩, hv1⟩ => ⟨hv1, hvC⟩⟩
    rw [hSumEq]
    dsimp only [Z]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet <;> simp [hv]
  have hCondEq : μ.condExp ℱ k (fun ω' => Z (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) - Z st) ω =
      -(∑ v ∈ st.openSet ∩ C, W v *
        μ.condExp ℱ k (fun ω' => if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0) ω) := by
    have hCong : μ.condExp ℱ k (fun ω' => Z (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) - Z st) ω =
        μ.condExp ℱ k (fun ω' =>
          -(∑ v ∈ st.openSet ∩ C, W v * (if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0))) ω := by
      unfold FinProbSpace.condExp
      rw [ite_eq_right_iff.mpr fun h => absurd h hFiber, ite_eq_right_iff.mpr fun h => absurd h hFiber]
      congr 1; refine Finset.sum_congr rfl fun ω' _ => ?_
      by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
      · by_cases hPos' : 0 < μ.prob ω'
        · rw [if_pos hH, if_pos hH]
          exact congrArg (μ.prob ω' * ·) (hFiberDiff ω' hH hPos')
        · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hPos') (μ.prob_nonneg ω')
          simp [hH, h0]
      · simp [hH]
    rw [hCong]
    have hNegFn : (fun (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) =>
          -(∑ v ∈ st.openSet ∩ C, W v * (if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0))) =
        fun (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) =>
          (-1 : ℝ) * ∑ v ∈ st.openSet ∩ C, W v * (if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0) :=
      funext fun _ => (neg_one_mul _).symm
    rw [hNegFn, μ.condExp_const_mul ℱ k (-1), neg_one_mul, condExp_finset_sum_rs]
    congr 1; refine Finset.sum_congr rfl fun v _ => μ.condExp_const_mul ℱ k (W v) _ ω
  have hCondAbsEq : μ.condExp ℱ k (fun ω' => |Z (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) - Z st|) ω =
      ∑ v ∈ st.openSet ∩ C, W v *
        μ.condExp ℱ k (fun ω' => if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0) ω := by
    have hCong : μ.condExp ℱ k (fun ω' => |Z (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) - Z st|) ω =
        μ.condExp ℱ k (fun ω' =>
          ∑ v ∈ st.openSet ∩ C, W v * (if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0)) ω := by
      unfold FinProbSpace.condExp
      rw [ite_eq_right_iff.mpr fun h => absurd h hFiber, ite_eq_right_iff.mpr fun h => absurd h hFiber]
      congr 1; refine Finset.sum_congr rfl fun ω' _ => ?_
      by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
      · by_cases hPos' : 0 < μ.prob ω'
        · rw [if_pos hH, if_pos hH]
          refine congrArg (μ.prob ω' * ·) ?_
          have hD := hFiberDiff ω' hH hPos'
          dsimp only; rw [hD, abs_neg]
          exact abs_of_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (hW0 v) (by split_ifs <;> norm_num))
        · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hPos') (μ.prob_nonneg ω')
          simp [hH, h0]
      · simp [hH]
    rw [hCong, condExp_finset_sum_rs]
    refine Finset.sum_congr rfl fun v _ => μ.condExp_const_mul ℱ k (W v) _ ω
  -- Per-site lower and upper bounds on deletion probability `p_del(v)`:
  have hPerV : ∀ v ∈ st.openSet ∩ C,
      (spec.hLowMax k + barAlphaRate) - δ_Y - P_thin_max * ((D : ℝ) * R1_max + H_sl_max) ≤
        μ.condExp ℱ k (fun ω' => if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0) ω ∧
      μ.condExp ℱ k (fun ω' => if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0) ω ≤
        (D : ℝ) * R1_max + spec.hLowMax k + barAlphaRate + δ_Y := by
    intro v hv
    have hvO : v ∈ st.openSet := (Finset.mem_inter.mp hv).1
    have hvC : v ∈ C := (Finset.mem_inter.mp hv).2
    have hHaz := concretePaperSpecFull_siteHaz_eq_barAlpha_add_deltaB3 hn k st c hvO hvC
      (hCLive v hv) (hB2Le v hv) (hThinLe1 v hv)
    dsimp only at hHaz
    have hD3Abs := hDeltaB3 v hv
    have hSl := hSlLe v hv
    dsimp only at hSl
    have hB1SumLe : (∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) ≤ (D : ℝ) * R1_max := by
      have hImg := band1CloseSet_concrete_eq_image hn R0 M_dir RB2 C0 uMax eta1 st v
      rw [hImg, Finset.sum_image (fun d₁ _ d₂ _ h => band1LineOfPtDir_injective v h)]
      calc ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = true),
              spec.targetRate k (band1LineOfPtDir d v)
          ≤ ∑ d : PaperBand1DirIdx R0, spec.targetRate k (band1LineOfPtDir d v) :=
            Finset.sum_le_univ_sum_of_nonneg fun d =>
              (concreteTargetRateGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                (certStageOfStep n) hn k (band1LineOfPtDir d v)).le
        _ ≤ ∑ _d : PaperBand1DirIdx R0, R1_max := Finset.sum_le_sum fun d _ => by
              rw [concretePaperSpecFull_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 k c hvC d]
              exact hR1Le d
        _ = (D : ℝ) * R1_max := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hSlackV : ∀ l ∈ band1CloseSet spec st v,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
          spec.targetRate k l ∧
        spec.targetRate k l ≤ 1 ∧
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1 :=
      fun l hl => hSlackAll l (by have h1 : st.lineState l = 1 := (Finset.mem_filter.mp hl).2.1; rw [h1]; decide)
    have hStep3Upper := step3DelProb_le_band1_add_band2_add_band3 spec k st v hvO hNonempty hB2Col hSlackV
    have hStep3Lower := band2_add_band3_le_step3DelProb_spec spec k st v hvO hNonempty hB2Col
    have hDelEq := fullThreeBandKernel_oneStep_siteDel_eq spec hk v ω hFiber hNotAb hNonempty
    have hStep3NN := (step3DelProb_bounds spec k st v hNonempty).1
    have hThinNN := (pThinOfState_bounds spec k st v).1
    have hStep3LeSum : step3DelProb spec k st v ≤ (D : ℝ) * R1_max + H_sl_max := by
      have h1 : band2DelProb spec k st v + band3DelProb spec k st v ≤ H_sl_max := hSl.1
      linarith
    have hProdLe : pThinOfState spec k st v * step3DelProb spec k st v ≤ P_thin_max * ((D : ℝ) * R1_max + H_sl_max) :=
      mul_le_mul hSl.2 hStep3LeSum hStep3NN (le_trans hThinNN hSl.2)
    have hProdNN : 0 ≤ pThinOfState spec k st v * step3DelProb spec k st v := mul_nonneg hThinNN hStep3NN
    have hAbsLo := (abs_le.mp hD3Abs).1
    have hAbsHi := (abs_le.mp hD3Abs).2
    constructor <;> linarith
  rw [hCondEq, hCondAbsEq]
  constructor
  · have hSum : ((spec.hLowMax k + barAlphaRate) - δ_Y - P_thin_max * ((D : ℝ) * R1_max + H_sl_max)) * Z st ≤
        ∑ v ∈ st.openSet ∩ C, W v *
          μ.condExp ℱ k (fun ω' => if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0) ω := by
      dsimp only [Z]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [mul_comm (W v)]
      exact mul_le_mul_of_nonneg_right (hPerV v hv).1 (hW0 v)
    linarith
  · dsimp only [Z]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [mul_comm (W v)]
    exact mul_le_mul_of_nonneg_right (hPerV v hv).2 (hW0 v)

/-! ### 3b. Weighted Oscillation Supermartingale (`ruleGloOscWeight`) -/

/-- Subtype of refined cells in `paperRefinedCellFinset R0 M_dir`. -/
abbrev RefinedCellIdx (R0 M_dir : ℕ) :=
  {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir}

/-- Subtype of micro-subcells `(c, ix, iy)` with `c ∈ paperRefinedCellFinset R0 M_dir`. -/
abbrev MicroSubCellIdx (R0 M_dir m : ℕ) := RefinedCellIdx R0 M_dir × Fin m × Fin m

/-- Convert `MicroSubCellIdx` to `MicroSubCell`. -/
def MicroSubCellIdx.toMicro {R0 M_dir m : ℕ} (b : MicroSubCellIdx R0 M_dir m) : MicroSubCell R0 m :=
  ⟨b.1.1, b.2.1, b.2.2⟩

/-- Unified finite index set for all 6 `L¹` Band-3 oscillation weight families from
    `ConcreteGloRSOsc.exists_N_eglo_rs_osc_rpow` (`T2`, `T1`, `T2Hat`, `T1Hat`, `Sin2`, `Sin1`). -/
abbrev EgloOscWtIdx (R0 M_dir m D₀ : ℕ) :=
  (RefinedCellIdx R0 M_dir × RefinedCellIdx R0 M_dir × MicroSubCellIdx R0 M_dir m) ⊕
  (RefinedCellIdx R0 M_dir × RefinedCellIdx R0 M_dir × MicroSubCellIdx R0 M_dir m) ⊕
  (RefinedCellIdx R0 M_dir × RefinedCellIdx R0 M_dir × MicroSubCellIdx R0 M_dir m × NonTrivCharIdx D₀) ⊕
  (RefinedCellIdx R0 M_dir × RefinedCellIdx R0 M_dir × MicroSubCellIdx R0 M_dir m × NonTrivCharIdx D₀) ⊕
  (RefinedCellIdx R0 M_dir × RefinedCellIdx R0 M_dir × MicroSubCellIdx R0 M_dir m × NonTrivCharIdx D₀) ⊕
  (RefinedCellIdx R0 M_dir × RefinedCellIdx R0 M_dir × MicroSubCellIdx R0 M_dir m × NonTrivCharIdx D₀)

/-- Underlying refined cell `c` on which `EgloOscWtIdx` sums open weights (`c₂` for `T2/T2Hat/Sin2`, `c₁` for `T1/T1Hat/Sin1`). -/
def egloOscWeightCell {R0 M_dir m D₀ : ℕ} (idx : EgloOscWtIdx R0 M_dir m D₀) : RefinedCellIdx R0 M_dir :=
  match idx with
  | Sum.inl (_, c₂, _) => c₂
  | Sum.inr (Sum.inl (c₁, _, _)) => c₁
  | Sum.inr (Sum.inr (Sum.inl (_, c₂, _, _))) => c₂
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (c₁, _, _, _)))) => c₁
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, c₂, _, _))))) => c₂
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c₁, _, _, _))))) => c₁

/-- Nonnegative pointwise oscillation weight `W_idx(u)` on `Fin n × Fin n` for all 6 families! -/
noncomputable def egloOscWeightFn {n R0 M_dir RB2 m D₀ : ℕ} (hn : 0 < n) (hm : 0 < m)
    (idx : EgloOscWtIdx R0 M_dir m D₀) (u : Fin n × Fin n) : ℝ :=
  match idx with
  | Sum.inl (c₁, c₂, b₃) =>
      let ij := microSquareOfPt hn hm u
      |(∑ v ∈ microSubCellPts hn R0 M_dir hm b₃.toMicro,
          (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁.1) {u} : ℝ)) -
        egloT2 hn R0 M_dir RB2 hm c₁.1 ⟨c₂.1, ij.1, ij.2⟩ b₃.toMicro|
  | Sum.inr (Sum.inl (c₁, c₂, b₃)) =>
      let ij := microSquareOfPt hn hm u
      |(∑ v ∈ microSubCellPts hn R0 M_dir hm b₃.toMicro,
          (band3CollinearPairs RB2 v {u} (paperRefinedCellPts hn R0 M_dir c₂.1) : ℝ)) -
        egloT1 hn R0 M_dir RB2 hm ⟨c₁.1, ij.1, ij.2⟩ c₂.1 b₃.toMicro|
  | Sum.inr (Sum.inr (Sum.inl (c₁, c₂, b₃, a))) =>
      let ij := microSquareOfPt hn hm u
      |(∑ v ∈ microSubCellPts hn R0 M_dir hm b₃.toMicro,
          band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁.1) {u} false) -
        egloT2Hat hn R0 M_dir RB2 D₀ hm a false c₁.1 ⟨c₂.1, ij.1, ij.2⟩ b₃.toMicro|
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (c₁, c₂, b₃, a)))) =>
      let ij := microSquareOfPt hn hm u
      |(∑ v ∈ microSubCellPts hn R0 M_dir hm b₃.toMicro,
          band3CollinearPairsCos D₀ a RB2 v {u} (paperRefinedCellPts hn R0 M_dir c₂.1) true) -
        egloT1Hat hn R0 M_dir RB2 D₀ hm a false ⟨c₁.1, ij.1, ij.2⟩ c₂.1 b₃.toMicro|
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c₁, _, b₃, a))))) =>
      |∑ v ∈ microSubCellPts hn R0 M_dir hm b₃.toMicro,
        band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁.1) {u} false|
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, c₂, b₃, a))))) =>
      |∑ v ∈ microSubCellPts hn R0 M_dir hm b₃.toMicro,
        band3CollinearPairsSin D₀ a RB2 v {u} (paperRefinedCellPts hn R0 M_dir c₂.1) true|

lemma egloOscWeightFn_nonneg {n R0 M_dir RB2 m D₀ : ℕ} (hn : 0 < n) (hm : 0 < m)
    (idx : EgloOscWtIdx R0 M_dir m D₀) (u : Fin n × Fin n) :
    0 ≤ egloOscWeightFn hn hm (RB2 := RB2) (D₀ := D₀) idx u := by
  rcases idx with _ | _ | _ | _ | _ | _ <;> exact abs_nonneg _

private lemma abs_band3CollinearPairsSin_le_rs {n D₀ RB2 : ℕ} (a : NonTrivCharIdx D₀)
    (v : Fin n × Fin n) (S₁ S₂ : Finset (Fin n × Fin n)) (useF : Bool) :
    |band3CollinearPairsSin D₀ a RB2 v S₁ S₂ useF| ≤ (band3CollinearPairs RB2 v S₁ S₂ : ℝ) := by
  unfold band3CollinearPairsSin band3CollinearPairs
  set F := (S₁ ×ˢ S₂).filter (fun wz =>
    v ≠ wz.1 ∧ v ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧
    Collinear (Process.toZ v) (Process.toZ wz.1) (Process.toZ wz.2) ∧
    RB2 < rInfVec (primVec ((wz.1.1 : ℤ) - (v.1 : ℤ), (wz.1.2 : ℤ) - (v.2 : ℤ))))
  calc |∑ wz ∈ F, _|
      ≤ ∑ wz ∈ F, |Real.sin _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _wz ∈ F, (1 : ℝ) := Finset.sum_le_sum fun _ _ => Real.abs_sin_le_one _
    _ = (F.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma sum_band3CollinearPairs_micro_right_le {n R0 M_dir RB2 m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hRB2 : 1 ≤ RB2) (c₁ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) (w : Fin n × Fin n) :
    (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
      (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} : ℝ)) ≤
      egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1) := by
  calc _ ≤ ∑ _v ∈ microSubCellPts hn R0 M_dir hm B₃, (2 * ((n / RB2 : ℕ) : ℝ) + 1) :=
        Finset.sum_le_sum fun v _ => by exact_mod_cast band3CollinearPairs_singleton_le hn hRB2 v w _
    _ = ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * (2 * ((n / RB2 : ℕ) : ℝ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (microSubCellPts_card_le_egloScaleB hn R0 M_dir hm B₃) (by positivity)

private lemma sum_band3CollinearPairs_micro_left_le {n R0 M_dir RB2 m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hRB2 : 1 ≤ RB2) (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) (q : Fin n × Fin n) :
    (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
      (band3CollinearPairs RB2 v {q} (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) ≤
      egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1) := by
  calc _ ≤ ∑ _v ∈ microSubCellPts hn R0 M_dir hm B₃, (2 * ((n / RB2 : ℕ) : ℝ) + 1) :=
        Finset.sum_le_sum fun v _ => by exact_mod_cast band3CollinearPairs_singleton_left_le hn hRB2 v q _
    _ = ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) * (2 * ((n / RB2 : ℕ) : ℝ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (microSubCellPts_card_le_egloScaleB hn R0 M_dir hm B₃) (by positivity)

private lemma band3CollinearPairs_eq_sum_singletons_right {n RB2 : ℕ}
    (v : Fin n × Fin n) (S₁ S₂ : Finset (Fin n × Fin n)) :
    (band3CollinearPairs RB2 v S₁ S₂ : ℝ) = ∑ w ∈ S₂, (band3CollinearPairs RB2 v S₁ {w} : ℝ) := by
  have hDisj : (S₂ : Set (Fin n × Fin n)).PairwiseDisjoint (fun w => ({w} : Finset (Fin n × Fin n))) :=
    fun a _ b _ h => Finset.disjoint_singleton.mpr h
  have hBi : S₂.biUnion (fun w => ({w} : Finset (Fin n × Fin n))) = S₂ := by ext x; simp
  have hSing : (({0} : Finset (Fin 1)).biUnion fun _ => S₁) = S₁ := by simp
  have hSplit := band3CollinearPairs_biUnion RB2 v ({0} : Finset (Fin 1)) (fun _ => S₁) (by simp) S₂ (fun w => {w}) hDisj
  rw [hSing, hBi, Finset.sum_singleton] at hSplit
  exact hSplit

private lemma abs_egloT2_le_rs {n R0 M_dir RB2 m : ℕ} (hn : 0 < n) (hm : 0 < m) (hRB2 : 1 ≤ RB2)
    (c₁ : PaperRefinedCell R0) (B₂ B₃ : MicroSubCell R0 m) :
    |egloT2 hn R0 M_dir RB2 hm c₁ B₂ B₃| ≤ egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1) := by
  set K : ℝ := egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1)
  have hKNN : 0 ≤ K := mul_nonneg (egloScaleB_pos n m).le (by positivity)
  unfold egloT2; dsimp only
  split_ifs with h0
  · rw [abs_zero]; exact hKNN
  · have hPos : 0 < ((microSubCellPts hn R0 M_dir hm B₂).card : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
    rw [abs_div, abs_of_pos hPos, div_le_iff₀ hPos,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
    have hSwap : (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
          (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₂) : ℝ)) =
        ∑ w ∈ microSubCellPts hn R0 M_dir hm B₂, ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
          (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} : ℝ) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
      exact band3CollinearPairs_eq_sum_singletons_right v _ _
    rw [hSwap]
    calc _ ≤ ∑ _w ∈ microSubCellPts hn R0 M_dir hm B₂, K :=
          Finset.sum_le_sum fun w _ => sum_band3CollinearPairs_micro_right_le (M_dir := M_dir) hn hm hRB2 c₁ B₃ w
      _ = K * ((microSubCellPts hn R0 M_dir hm B₂).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma abs_egloT1_le_rs {n R0 M_dir RB2 m : ℕ} (hn : 0 < n) (hm : 0 < m) (hRB2 : 1 ≤ RB2)
    (B₁ : MicroSubCell R0 m) (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    |egloT1 hn R0 M_dir RB2 hm B₁ c₂ B₃| ≤ egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1) := by
  set K : ℝ := egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1)
  have hKNN : 0 ≤ K := mul_nonneg (egloScaleB_pos n m).le (by positivity)
  unfold egloT1; dsimp only
  split_ifs with h0
  · rw [abs_zero]; exact hKNN
  · have hPos : 0 < ((microSubCellPts hn R0 M_dir hm B₁).card : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
    rw [abs_div, abs_of_pos hPos, div_le_iff₀ hPos,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
    have hSwap : (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
          (band3CollinearPairs RB2 v (microSubCellPts hn R0 M_dir hm B₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) =
        ∑ q ∈ microSubCellPts hn R0 M_dir hm B₁, ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
          (band3CollinearPairs RB2 v {q} (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [band3CollinearPairs_symm, band3CollinearPairs_eq_sum_singletons_right]
      exact Finset.sum_congr rfl fun q _ => by rw [band3CollinearPairs_symm]
    rw [hSwap]
    calc _ ≤ ∑ _q ∈ microSubCellPts hn R0 M_dir hm B₁, K :=
          Finset.sum_le_sum fun q _ => sum_band3CollinearPairs_micro_left_le (M_dir := M_dir) hn hm hRB2 c₂ B₃ q
      _ = K * ((microSubCellPts hn R0 M_dir hm B₁).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma abs_egloT2Hat_le_rs {n R0 M_dir RB2 D₀ m : ℕ} (hn : 0 < n) (hm : 0 < m) (hRB2 : 1 ≤ RB2)
    (a : NonTrivCharIdx D₀) (c₁ : PaperRefinedCell R0) (B₂ B₃ : MicroSubCell R0 m) :
    |egloT2Hat hn R0 M_dir RB2 D₀ hm a false c₁ B₂ B₃| ≤ egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1) := by
  set K : ℝ := egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1)
  have hKNN : 0 ≤ K := mul_nonneg (egloScaleB_pos n m).le (by positivity)
  unfold egloT2Hat; dsimp only
  split_ifs with h0
  · rw [abs_zero]; exact hKNN
  · have hPos : 0 < ((microSubCellPts hn R0 M_dir hm B₂).card : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
    rw [abs_div, abs_of_pos hPos, div_le_iff₀ hPos]
    calc _ ≤ ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₂) : ℝ) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun v _ => abs_band3CollinearPairsCos_le D₀ a RB2 v _ _ false)
      _ = ∑ w ∈ microSubCellPts hn R0 M_dir hm B₂, ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) {w} : ℝ) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
          exact band3CollinearPairs_eq_sum_singletons_right v _ _
      _ ≤ ∑ _w ∈ microSubCellPts hn R0 M_dir hm B₂, K :=
          Finset.sum_le_sum fun w _ => sum_band3CollinearPairs_micro_right_le (M_dir := M_dir) hn hm hRB2 c₁ B₃ w
      _ = K * ((microSubCellPts hn R0 M_dir hm B₂).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma abs_egloT1Hat_le_rs {n R0 M_dir RB2 D₀ m : ℕ} (hn : 0 < n) (hm : 0 < m) (hRB2 : 1 ≤ RB2)
    (a : NonTrivCharIdx D₀) (B₁ : MicroSubCell R0 m) (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    |egloT1Hat hn R0 M_dir RB2 D₀ hm a false B₁ c₂ B₃| ≤ egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1) := by
  set K : ℝ := egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1)
  have hKNN : 0 ≤ K := mul_nonneg (egloScaleB_pos n m).le (by positivity)
  unfold egloT1Hat; dsimp only
  split_ifs with h0
  · rw [abs_zero]; exact hKNN
  · have hPos : 0 < ((microSubCellPts hn R0 M_dir hm B₁).card : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
    rw [abs_div, abs_of_pos hPos, div_le_iff₀ hPos]
    calc _ ≤ ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
            (band3CollinearPairs RB2 v (microSubCellPts hn R0 M_dir hm B₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun v _ => abs_band3CollinearPairsCos_le D₀ a RB2 v _ _ true)
      _ = ∑ q ∈ microSubCellPts hn R0 M_dir hm B₁, ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
            (band3CollinearPairs RB2 v {q} (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
          rw [band3CollinearPairs_symm, band3CollinearPairs_eq_sum_singletons_right]
          exact Finset.sum_congr rfl fun q _ => by rw [band3CollinearPairs_symm]
      _ ≤ ∑ _q ∈ microSubCellPts hn R0 M_dir hm B₁, K :=
          Finset.sum_le_sum fun q _ => sum_band3CollinearPairs_micro_left_le (M_dir := M_dir) hn hm hRB2 c₂ B₃ q
      _ = K * ((microSubCellPts hn R0 M_dir hm B₁).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Uniform pointwise cap `egloOscWeightFn idx u ≤ 2 * egloScaleB n m * (2 * (n / RB2) + 1)` across all 6 families! -/
lemma egloOscWeightFn_le {n R0 M_dir RB2 m D₀ : ℕ} (hn : 0 < n) (hm : 0 < m) (hRB2 : 1 ≤ RB2)
    (idx : EgloOscWtIdx R0 M_dir m D₀) (u : Fin n × Fin n) :
    egloOscWeightFn hn hm (RB2 := RB2) (D₀ := D₀) idx u ≤
      2 * egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1) := by
  set K : ℝ := egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1)
  have hKNN : 0 ≤ K := mul_nonneg (egloScaleB_pos n m).le (by positivity)
  have h2K : 2 * egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1) = 2 * K := by dsimp only [K]; ring
  rw [h2K]
  rcases idx with ⟨c₁, c₂, b₃⟩ | ⟨c₁, c₂, b₃⟩ | ⟨c₁, c₂, b₃, a⟩ | ⟨c₁, c₂, b₃, a⟩ | ⟨c₁, c₂, b₃, a⟩ | ⟨c₁, c₂, b₃, a⟩
  · dsimp only [egloOscWeightFn]
    have h1 := sum_band3CollinearPairs_micro_right_le (M_dir := M_dir) hn hm hRB2 c₁.1 b₃.toMicro u
    have h1NN : 0 ≤ ∑ v ∈ microSubCellPts hn R0 M_dir hm b₃.toMicro,
        (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁.1) {u} : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h2 := abs_egloT2_le_rs (M_dir := M_dir) hn hm hRB2 c₁.1 ⟨c₂.1, (microSquareOfPt hn hm u).1, (microSquareOfPt hn hm u).2⟩ b₃.toMicro
    linarith [abs_sub (∑ v ∈ microSubCellPts hn R0 M_dir hm b₃.toMicro,
        (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁.1) {u} : ℝ))
      (egloT2 hn R0 M_dir RB2 hm c₁.1 ⟨c₂.1, (microSquareOfPt hn hm u).1, (microSquareOfPt hn hm u).2⟩ b₃.toMicro),
      abs_of_nonneg h1NN]
  · dsimp only [egloOscWeightFn]
    have h1 := sum_band3CollinearPairs_micro_left_le (M_dir := M_dir) hn hm hRB2 c₂.1 b₃.toMicro u
    have h1NN : 0 ≤ ∑ v ∈ microSubCellPts hn R0 M_dir hm b₃.toMicro,
        (band3CollinearPairs RB2 v {u} (paperRefinedCellPts hn R0 M_dir c₂.1) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h2 := abs_egloT1_le_rs (M_dir := M_dir) hn hm hRB2 ⟨c₁.1, (microSquareOfPt hn hm u).1, (microSquareOfPt hn hm u).2⟩ c₂.1 b₃.toMicro
    linarith [abs_sub (∑ v ∈ microSubCellPts hn R0 M_dir hm b₃.toMicro,
        (band3CollinearPairs RB2 v {u} (paperRefinedCellPts hn R0 M_dir c₂.1) : ℝ))
      (egloT1 hn R0 M_dir RB2 hm ⟨c₁.1, (microSquareOfPt hn hm u).1, (microSquareOfPt hn hm u).2⟩ c₂.1 b₃.toMicro),
      abs_of_nonneg h1NN]
  · dsimp only [egloOscWeightFn]
    have h1 : |∑ v ∈ microSubCellPts hn R0 M_dir hm b₃.toMicro,
        band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁.1) {u} false| ≤ K :=
      le_trans (Finset.abs_sum_le_sum_abs _ _)
        (le_trans (Finset.sum_le_sum fun v _ => abs_band3CollinearPairsCos_le D₀ a RB2 v _ _ false)
          (sum_band3CollinearPairs_micro_right_le (M_dir := M_dir) hn hm hRB2 c₁.1 b₃.toMicro u))
    have h2 := abs_egloT2Hat_le_rs (M_dir := M_dir) hn hm hRB2 a c₁.1 ⟨c₂.1, (microSquareOfPt hn hm u).1, (microSquareOfPt hn hm u).2⟩ b₃.toMicro
    linarith [abs_sub (∑ v ∈ microSubCellPts hn R0 M_dir hm b₃.toMicro,
        band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁.1) {u} false)
      (egloT2Hat hn R0 M_dir RB2 D₀ hm a false c₁.1 ⟨c₂.1, (microSquareOfPt hn hm u).1, (microSquareOfPt hn hm u).2⟩ b₃.toMicro)]
  · dsimp only [egloOscWeightFn]
    have h1 : |∑ v ∈ microSubCellPts hn R0 M_dir hm b₃.toMicro,
        band3CollinearPairsCos D₀ a RB2 v {u} (paperRefinedCellPts hn R0 M_dir c₂.1) true| ≤ K :=
      le_trans (Finset.abs_sum_le_sum_abs _ _)
        (le_trans (Finset.sum_le_sum fun v _ => abs_band3CollinearPairsCos_le D₀ a RB2 v _ _ true)
          (sum_band3CollinearPairs_micro_left_le (M_dir := M_dir) hn hm hRB2 c₂.1 b₃.toMicro u))
    have h2 := abs_egloT1Hat_le_rs (M_dir := M_dir) hn hm hRB2 a ⟨c₁.1, (microSquareOfPt hn hm u).1, (microSquareOfPt hn hm u).2⟩ c₂.1 b₃.toMicro
    linarith [abs_sub (∑ v ∈ microSubCellPts hn R0 M_dir hm b₃.toMicro,
        band3CollinearPairsCos D₀ a RB2 v {u} (paperRefinedCellPts hn R0 M_dir c₂.1) true)
      (egloT1Hat hn R0 M_dir RB2 D₀ hm a false ⟨c₁.1, (microSquareOfPt hn hm u).1, (microSquareOfPt hn hm u).2⟩ c₂.1 b₃.toMicro)]
  · dsimp only [egloOscWeightFn]
    have h1 : |∑ v ∈ microSubCellPts hn R0 M_dir hm b₃.toMicro,
        band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁.1) {u} false| ≤ K :=
      le_trans (Finset.abs_sum_le_sum_abs _ _)
        (le_trans (Finset.sum_le_sum fun v _ => abs_band3CollinearPairsSin_le_rs a v _ _ false)
          (sum_band3CollinearPairs_micro_right_le (M_dir := M_dir) hn hm hRB2 c₁.1 b₃.toMicro u))
    linarith
  · dsimp only [egloOscWeightFn]
    have h1 : |∑ v ∈ microSubCellPts hn R0 M_dir hm b₃.toMicro,
        band3CollinearPairsSin D₀ a RB2 v {u} (paperRefinedCellPts hn R0 M_dir c₂.1) true| ≤ K :=
      le_trans (Finset.abs_sum_le_sum_abs _ _)
        (le_trans (Finset.sum_le_sum fun v _ => abs_band3CollinearPairsSin_le_rs a v _ _ true)
          (sum_band3CollinearPairs_micro_left_le (M_dir := M_dir) hn hm hRB2 c₂.1 b₃.toMicro u))
    linarith

/-- State-level weighted oscillation sum `Z_idx(st) = ∑_{u ∈ st.openSet ∩ cell(idx)} W_idx(u)`. -/
noncomputable def egloOscWeightSum {n R0 M_dir RB2 m D₀ : ℕ} (hn : 0 < n) (hm : 0 < m)
    (idx : EgloOscWtIdx R0 M_dir m D₀)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  ∑ u ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir (egloOscWeightCell idx).1,
    egloOscWeightFn hn hm (RB2 := RB2) (D₀ := D₀) idx u

/-- **Weighted Oscillation Failure Rule (`ruleGloOscWeight`)**:
    Fires iff some `idx : EgloOscWtIdx` on a live cell `c` (`k ≤ exitTick c`) exceeds
    `3 * n^(-0.065 * p.eta1) * qSl(k, c) * egloRScale n m`! -/
noncomputable def ruleGloOscWeight (p : ScheduleBase) {n : ℕ} (hn : 0 < n)
    (M_dir RB2 D₀ : ℕ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))) :=
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  fun k pref =>
    ∃ idx : EgloOscWtIdx p.R0 M_dir m D₀,
      let c := (egloOscWeightCell idx).1
      paperRefinedCellIsLive p.R0 c ∧ k.1 ≤ paperRefinedCellExitTick n p.R0 c ∧
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c *
        (3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) * egloRScale n m) <
        egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (pref (Fin.last k.1))

/-- At `k = 0`, `egloOscWeightSum` equals the exact full-cell `L¹` oscillation sum controlled by
    `ConcreteGloRSOsc.exists_N_eglo_rs_osc_rpow`! -/
lemma egloOscWeightSum_init_le_of_rpow
    (p : ScheduleBase) {n M_dir RB2 D₀ : ℕ} (hn : 0 < n)
    (hOsc :
      let m := egloMicroGridM p n
      let hm : 0 < m := egloMicroGridM_pos p n
      let δ_pow : ℝ := (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)
      ∀ (c₁ c₂ : PaperRefinedCell p.R0) (B₃ : MicroSubCell p.R0 m),
        (∑ ij : Fin m × Fin m,
          ∑ w ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
            |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) {w} : ℝ)) -
             egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤ δ_pow * egloRScale n m ∧
        (∑ ij : Fin m × Fin m,
          ∑ q ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
            |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                (band3CollinearPairs RB2 v {q} (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ)) -
             egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤ δ_pow * egloRScale n m ∧
        (∀ (a : NonTrivCharIdx D₀) (isIm : Bool),
          (∑ ij : Fin m × Fin m,
            ∑ w ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
              |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                  band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) {w} false) -
               egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤ δ_pow * egloRScale n m ∧
          (∑ ij : Fin m × Fin m,
            ∑ q ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
              |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                  band3CollinearPairsCos D₀ a RB2 v {q} (paperRefinedCellPts hn p.R0 M_dir c₂) true) -
               egloT1Hat hn p.R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤ δ_pow * egloRScale n m ∧
          (∑ w ∈ paperRefinedCellPts hn p.R0 M_dir c₂,
            |∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) {w} false|) ≤
            δ_pow * egloRScale n m ∧
          (∑ q ∈ paperRefinedCellPts hn p.R0 M_dir c₁,
            |∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                band3CollinearPairsSin D₀ a RB2 v {q} (paperRefinedCellPts hn p.R0 M_dir c₂) true|) ≤
            δ_pow * egloRScale n m))
    (idx : EgloOscWtIdx p.R0 M_dir (egloMicroGridM p n) D₀) :
    egloOscWeightSum hn (egloMicroGridM_pos p n) (RB2 := RB2) (D₀ := D₀) idx
      (initFullState n (PaperBand1LineIdx n p.R0)) ≤
      ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) * egloRScale n (egloMicroGridM p n) := by
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  have hInitOpen : (initFullState n (PaperBand1LineIdx n p.R0)).openSet = Finset.univ := rfl
  unfold egloOscWeightSum
  rw [hInitOpen, Finset.univ_inter]
  rcases idx with ⟨c₁, c₂, b₃⟩ | ⟨c₁, c₂, b₃⟩ | ⟨c₁, c₂, b₃, a⟩ | ⟨c₁, c₂, b₃, a⟩ | ⟨c₁, c₂, b₃, a⟩ | ⟨c₁, c₂, b₃, a⟩
  · dsimp only [egloOscWeightCell]
    rw [← sum_microSubCellPts_eq_cell hn p.R0 M_dir hm c₂.1]
    have hEq : ∀ ij : Fin m × Fin m, ∀ w ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₂.1, ij.1, ij.2⟩,
        egloOscWeightFn hn hm (RB2 := RB2) (D₀ := D₀) (Sum.inl (c₁, c₂, b₃)) w =
        |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm b₃.toMicro,
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁.1) {w} : ℝ)) -
          egloT2 hn p.R0 M_dir RB2 hm c₁.1 ⟨c₂.1, ij.1, ij.2⟩ b₃.toMicro| := fun ij w hw => by
      dsimp only [egloOscWeightFn]
      have hSq := (mem_microSubCellPts_iff hn p.R0 M_dir hm ⟨c₂.1, ij.1, ij.2⟩ w).mp hw
      rw [hSq.2]
    rw [Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl (hEq ij)]
    exact (hOsc c₁.1 c₂.1 b₃.toMicro).1
  · dsimp only [egloOscWeightCell]
    rw [← sum_microSubCellPts_eq_cell hn p.R0 M_dir hm c₁.1]
    have hEq : ∀ ij : Fin m × Fin m, ∀ q ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₁.1, ij.1, ij.2⟩,
        egloOscWeightFn hn hm (RB2 := RB2) (D₀ := D₀) (Sum.inr (Sum.inl (c₁, c₂, b₃))) q =
        |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm b₃.toMicro,
            (band3CollinearPairs RB2 v {q} (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ)) -
          egloT1 hn p.R0 M_dir RB2 hm ⟨c₁.1, ij.1, ij.2⟩ c₂.1 b₃.toMicro| := fun ij q hq => by
      dsimp only [egloOscWeightFn]
      have hSq := (mem_microSubCellPts_iff hn p.R0 M_dir hm ⟨c₁.1, ij.1, ij.2⟩ q).mp hq
      rw [hSq.2]
    rw [Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl (hEq ij)]
    exact (hOsc c₁.1 c₂.1 b₃.toMicro).2.1
  · dsimp only [egloOscWeightCell]
    rw [← sum_microSubCellPts_eq_cell hn p.R0 M_dir hm c₂.1]
    have hEq : ∀ ij : Fin m × Fin m, ∀ w ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₂.1, ij.1, ij.2⟩,
        egloOscWeightFn hn hm (RB2 := RB2) (D₀ := D₀) (Sum.inr (Sum.inr (Sum.inl (c₁, c₂, b₃, a)))) w =
        |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm b₃.toMicro,
            band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁.1) {w} false) -
          egloT2Hat hn p.R0 M_dir RB2 D₀ hm a false c₁.1 ⟨c₂.1, ij.1, ij.2⟩ b₃.toMicro| := fun ij w hw => by
      dsimp only [egloOscWeightFn]
      have hSq := (mem_microSubCellPts_iff hn p.R0 M_dir hm ⟨c₂.1, ij.1, ij.2⟩ w).mp hw
      rw [hSq.2]
    rw [Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl (hEq ij)]
    exact ((hOsc c₁.1 c₂.1 b₃.toMicro).2.2 a false).1
  · dsimp only [egloOscWeightCell]
    rw [← sum_microSubCellPts_eq_cell hn p.R0 M_dir hm c₁.1]
    have hEq : ∀ ij : Fin m × Fin m, ∀ q ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₁.1, ij.1, ij.2⟩,
        egloOscWeightFn hn hm (RB2 := RB2) (D₀ := D₀) (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c₁, c₂, b₃, a))))) q =
        |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm b₃.toMicro,
            band3CollinearPairsCos D₀ a RB2 v {q} (paperRefinedCellPts hn p.R0 M_dir c₂.1) true) -
          egloT1Hat hn p.R0 M_dir RB2 D₀ hm a false ⟨c₁.1, ij.1, ij.2⟩ c₂.1 b₃.toMicro| := fun ij q hq => by
      dsimp only [egloOscWeightFn]
      have hSq := (mem_microSubCellPts_iff hn p.R0 M_dir hm ⟨c₁.1, ij.1, ij.2⟩ q).mp hq
      rw [hSq.2]
    rw [Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl (hEq ij)]
    exact ((hOsc c₁.1 c₂.1 b₃.toMicro).2.2 a false).2.1
  · exact ((hOsc c₁.1 c₂.1 b₃.toMicro).2.2 a false).2.2.1
  · exact ((hOsc c₁.1 c₂.1 b₃.toMicro).2.2 a false).2.2.2

set_option maxHeartbeats 800000 in
/-- **SUPER-POLYNOMIAL FIRST-FAILURE TAIL FOR `ruleGloOscWeight`**:
    Discharges `ruleGloOscWeight` directly on `markovPathSpace (fullThreeBandKernel spec)` via
    `concretePaperSpecFull_scalarSupermart_truncated_firstFailure_tail_var`,
    `concretePaperSpecFull_weightedOpenSum_oneStep_drift`,
    `stepFromCoins_cell_openSet_del_card_le`, and `fullThreeBandKernel_oneStep_bad_of_large_coin_count`! -/
theorem concretePaperSpecFull_oscWeight_firstFailure_tail
    (p : ScheduleBase) {n M_dir RB2 D₀ : ℕ} (hn3 : 3 ≤ n)
    (hRB2 : 1 ≤ RB2) (hR0RB2 : p.R0 ≤ RB2)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))))
    (hOsc :
      let hn : 0 < n := by omega
      let m := egloMicroGridM p n
      let hm : 0 < m := egloMicroGridM_pos p n
      let δ_pow : ℝ := (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)
      ∀ (c₁ c₂ : PaperRefinedCell p.R0) (B₃ : MicroSubCell p.R0 m),
        (∑ ij : Fin m × Fin m,
          ∑ w ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
            |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) {w} : ℝ)) -
             egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤ δ_pow * egloRScale n m ∧
        (∑ ij : Fin m × Fin m,
          ∑ q ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
            |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                (band3CollinearPairs RB2 v {q} (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ)) -
             egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤ δ_pow * egloRScale n m ∧
        (∀ (a : NonTrivCharIdx D₀) (isIm : Bool),
          (∑ ij : Fin m × Fin m,
            ∑ w ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
              |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                  band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) {w} false) -
               egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤ δ_pow * egloRScale n m ∧
          (∑ ij : Fin m × Fin m,
            ∑ q ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
              |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                  band3CollinearPairsCos D₀ a RB2 v {q} (paperRefinedCellPts hn p.R0 M_dir c₂) true) -
               egloT1Hat hn p.R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤ δ_pow * egloRScale n m ∧
          (∑ w ∈ paperRefinedCellPts hn p.R0 M_dir c₂,
            |∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) {w} false|) ≤
            δ_pow * egloRScale n m ∧
          (∑ q ∈ paperRefinedCellPts hn p.R0 M_dir c₁,
            |∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                band3CollinearPairsSin D₀ a RB2 v {q} (paperRefinedCellPts hn p.R0 M_dir c₂) true|) ≤
            δ_pow * egloRScale n m))
    {qSl_min B_del R1_max H_sl_max P_thin_max δ_Y Δ_max p_bad R_F : ℝ}
    (hqMinPos : 0 < qSl_min) (hBdelPos : 0 < B_del)
    (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max)
    (hδYNN : 0 ≤ δ_Y) (hΔmaxLe1 : Δ_max ≤ Real.log 2) (hpBad0 : 0 ≤ p_bad)
    (hQSlMin : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, paperRefinedCellIsLive p.R0 c →
      ∀ j ≤ paperRefinedCellExitTick n p.R0 c,
        qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c)
    (hStepΔ : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, ∀ j < Nat.floor (certMass * (n : ℝ)),
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c) * Real.log (n : ℝ) ≤ Δ_max)
    (hDampLog :
      let D := Fintype.card (PaperBand1DirIdx p.R0)
      let d_step := 2 * (δ_Y + P_thin_max * ((D : ℝ) * R1_max + H_sl_max) +
        (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)))
      (Nat.floor (certMass * (n : ℝ)) : ℝ) * d_step ≤ Real.log 2)
    (hBias :
      let m := egloMicroGridM p n
      let thresh := 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) * egloRScale n m
      let M_W := 2 * egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1)
      let M_abs := ((n : ℝ) ^ 2) * M_W
      (Nat.floor (certMass * (n : ℝ)) : ℝ) * (M_abs / qSl_min) * p_bad ≤ thresh / 24)
    (hRatio :
      let m := egloMicroGridM p n
      let N := Nat.floor (certMass * (n : ℝ))
      let D := Fintype.card (PaperBand1DirIdx p.R0)
      let thresh := 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) * egloRScale n m
      let M_W := 2 * egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1)
      let B_norm := M_W * B_del
      let A_step := 2 * ((D : ℝ) * R1_max +
        concreteHLowMax p.C0 p.uMax p.eta1 n 0 +
        certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) + δ_Y) * thresh
      let lam := thresh / 8
      R_F ≤ lam ^ 2 / (2 * (max 1 (N : ℝ) * (B_norm * A_step) + (2 / 3) * (2 * B_norm) * lam)))
    (hGood : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
      (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
      j < prefixStop rStop ω →
      0 < (markovPathSpace (fullThreeBandKernel
            (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1))
            (initFullState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω →
      let hn : 0 < n := by omega
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0) ∧
      (∀ l : PaperBand1LineIdx n p.R0, (st.lineState l).1 < 2 →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
          spec.targetRate j l ∧
        spec.targetRate j l ≤ 1 ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1) ∧
      (∀ c ∈ paperRefinedCellFinset p.R0 M_dir, paperRefinedCellIsLive p.R0 c →
        j ≤ paperRefinedCellExitTick n p.R0 c →
        (∀ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d) ≤ R1_max) ∧
        (∀ v ∈ st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c,
          v ∈ spec.livePts j ∧
          band2DelProb spec j st v ≤ spec.hLowMax j ∧
          spec.hLowMax j - band2DelProb spec j st v + spec.pSub j v ≤ 1 ∧
          band2DelProb spec j st v + band3DelProb spec j st v ≤ H_sl_max ∧
          pThinOfState spec j st v ≤ P_thin_max ∧
          |band3DelProb spec j st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_Y) ∧
        -- One-step bad-deletion probability bound `ℙ(|(st.openSet \ st'.openSet) ∩ C| / qSl(j+1, c) > B_del | ℱ_j) ≤ p_bad`!
        let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ)))
        let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ)))
        let qNext := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c
        μ.condExp ℱ j (fun ω' =>
          if B_del < (((st.openSet \ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet) ∩
              paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) / qNext
          then (1 : ℝ) else 0) ω ≤ p_bad))
    (hStopIncl : ∀ j (hj : j < Nat.floor (certMass * (n : ℝ)))
      (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
      j < prefixStop rStop ω →
      ¬ ruleGloOscWeight p (by omega : 0 < n) M_dir RB2 D₀ ⟨j, Nat.lt_succ_of_lt hj⟩
          (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩)) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let m := egloMicroGridM p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let rOsc := ruleGloOscWeight p hn M_dir RB2 D₀
    μ.probOf (fun ω => prefixStop rOsc ω ≤ N ∧ prefixStop rOsc ω ≤ prefixStop rStop ω) ≤
      (Fintype.card (EgloOscWtIdx p.R0 M_dir m D₀) : ℝ) * Real.exp (-R_F) +
      (Fintype.card (EgloOscWtIdx p.R0 M_dir m D₀) : ℝ) * ((N : ℝ) * p_bad) := by
  intro hn N m spec μ rOsc
  let hm : 0 < m := egloMicroGridM_pos p n
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let thresh : ℝ := 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) * egloRScale n m
  have hThreshPos : 0 < thresh := by
    dsimp only [thresh]; unfold egloRScale
    have hPowPos : 0 < (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) := Real.rpow_pos_of_pos hnPos _
    have hScPos : 0 < egloScaleB n m := egloScaleB_pos n m
    positivity
  let M_W : ℝ := 2 * egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1)
  have hMWPos : 0 < M_W := by
    dsimp only [M_W]; have hScPos : 0 < egloScaleB n m := egloScaleB_pos n m; positivity
  let M_abs : ℝ := ((n : ℝ) ^ 2) * M_W
  have hMabsNN : 0 ≤ M_abs := by positivity
  let B_norm : ℝ := M_W * B_del
  have hBnormPos : 0 < B_norm := mul_pos hMWPos hBdelPos
  let A_step : ℝ := 2 * ((D : ℝ) * R1_max +
    concreteHLowMax p.C0 p.uMax p.eta1 n 0 +
    certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) + δ_Y) * thresh
  have hAstepPos : 0 < A_step := by
    dsimp only [A_step]
    have hLow0 : 0 ≤ concreteHLowMax p.C0 p.uMax p.eta1 n 0 := by
      unfold concreteHLowMax; have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity
    have hDMax : 0 < certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; norm_num
    positivity
  let d_step : ℝ := 2 * (δ_Y + P_thin_max * ((D : ℝ) * R1_max + H_sl_max) +
    (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)))
  have hdStepNN : 0 ≤ d_step := by
    dsimp only [d_step]; unfold certAlphaDiscStepLip; positivity
  let Z : EgloOscWtIdx p.R0 M_dir m D₀ → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ :=
    fun idx k pref => egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (pref (Fin.last k.1))
  let qDen : EgloOscWtIdx p.R0 M_dir m D₀ → ℕ → ℝ := fun idx k =>
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k (egloOscWeightCell idx).1
  let isLive : EgloOscWtIdx p.R0 M_dir m D₀ → Prop := fun idx =>
    paperRefinedCellIsLive p.R0 (egloOscWeightCell idx).1
  let T_exit : EgloOscWtIdx p.R0 M_dir m D₀ → ℕ := fun idx =>
    paperRefinedCellExitTick n p.R0 (egloOscWeightCell idx).1
  have hQPos : ∀ idx k, 0 < qDen idx k := fun _ _ => Real.exp_pos _
  have hQ0 : ∀ idx, qDen idx 0 = 1 := fun idx => by
    dsimp only [qDen]; unfold concreteQSlHatGen concreteAlphaTotGen; simp
  have hQStepRatio : ∀ idx j, j < N → qDen idx j / qDen idx (j + 1) ≤ 2 := fun idx j hj => by
    dsimp only [qDen]; unfold concreteQSlHatGen
    rw [← Real.exp_sub]
    have hSub : -((concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j (egloOscWeightCell idx).1) * Real.log (n : ℝ)) -
        -((concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) (egloOscWeightCell idx).1) * Real.log (n : ℝ)) =
        (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) (egloOscWeightCell idx).1 -
         concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j (egloOscWeightCell idx).1) * Real.log (n : ℝ) := by ring
    rw [hSub]
    calc Real.exp _ ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.mpr (le_trans (hStepΔ (egloOscWeightCell idx).1 (egloOscWeightCell idx).2 j hj) hΔmaxLe1)
      _ = 2 := Real.exp_log (by norm_num)
  have hInitLe : ∀ idx, isLive idx → Z idx ⟨0, Nat.succ_pos N⟩ (pathPrefix (fun _ => initFullState n _) ⟨0, Nat.succ_pos N⟩) / qDen idx 0 ≤ thresh / 3 := by
    intro idx _
    rw [hQ0 idx, div_one]
    have h0 := egloOscWeightSum_init_le_of_rpow p hn hOsc idx
    dsimp only [Z, thresh]
    have hPt : pathPrefix (fun _ : Fin (N + 1) => initFullState n (PaperBand1LineIdx n p.R0)) ⟨0, Nat.succ_pos N⟩ (Fin.last 0) =
        initFullState n (PaperBand1LineIdx n p.R0) := rfl
    rw [hPt]; linarith
  have hRatioMul : R_F * (2 * (max 1 (N : ℝ) * (B_norm * A_step) + (2 * B_norm) * (thresh / 8) / 3)) ≤ (thresh / 8) ^ 2 := by
    have hDenPos : 0 < 2 * (max 1 (N : ℝ) * (B_norm * A_step) + (2 / 3 : ℝ) * (2 * B_norm) * (thresh / 8)) := by
      have : (0 : ℝ) < max 1 (N : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      positivity
    have hR := (le_div_iff₀ hDenPos).mp hRatio
    have hEqD : 2 * (max 1 (N : ℝ) * (B_norm * A_step) + (2 / 3 : ℝ) * (2 * B_norm) * (thresh / 8)) =
        2 * (max 1 (N : ℝ) * (B_norm * A_step) + (2 * B_norm) * (thresh / 8) / 3) +
        (2 / 3 : ℝ) * (2 * B_norm) * (thresh / 8) := by ring
    have hRF0 : 0 ≤ R_F ∨ R_F < 0 := le_or_gt 0 R_F
    rcases hRF0 with hNN | hNeg
    · have hMono : R_F * (2 * (max 1 (N : ℝ) * (B_norm * A_step) + (2 * B_norm) * (thresh / 8) / 3)) ≤
          R_F * (2 * (max 1 (N : ℝ) * (B_norm * A_step) + (2 / 3 : ℝ) * (2 * B_norm) * (thresh / 8))) :=
        mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤ (2 / 3 : ℝ) * (2 * B_norm) * (thresh / 8) by positivity]) hNN
      exact le_trans hMono hR
    · have hNegLHS : R_F * (2 * (max 1 (N : ℝ) * (B_norm * A_step) + (2 * B_norm) * (thresh / 8) / 3)) ≤ 0 := by
        have hP : 0 < 2 * (max 1 (N : ℝ) * (B_norm * A_step) + (2 * B_norm) * (thresh / 8) / 3) := by
          have : (0 : ℝ) < max 1 (N : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          positivity
        nlinarith
      exact le_trans hNegLHS (sq_nonneg _)
  exact concretePaperSpecFull_scalarSupermart_truncated_firstFailure_tail_var p hn3 rStop isLive T_exit Z qDen
    (d_step := d_step) (initCap := thresh / 3) (thresh := thresh) (qDen_min := qSl_min)
    (B_norm := B_norm) (A_step := A_step) (M_abs := M_abs) (lam := thresh / 8) (R_F := R_F) (p_bad := p_bad)
    hdStepNN hDampLog hQPos hqMinPos hBnormPos hAstepPos hMabsNN (by positivity) hpBad0
    (by
      have hB : (N : ℝ) * (M_abs / qSl_min) * p_bad ≤ thresh / 24 := hBias
      linarith)
    hRatioMul
    (fun idx hLive j _ hjEx => hQSlMin (egloOscWeightCell idx).1 (egloOscWeightCell idx).2 hLive (j + 1) hjEx)
    (fun idx _ _ _ => Finset.sum_nonneg fun u _ => egloOscWeightFn_nonneg hn hm idx u)
    (fun idx _ ω hPos => by
      have h0 : ω 0 = initFullState n (PaperBand1LineIdx n p.R0) :=
        (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hPos).1
      rw [hQ0 idx, div_one]
      have hPt : pathPrefix ω 0 (Fin.last (0 : Fin (N + 1)).1) = initFullState n (PaperBand1LineIdx n p.R0) := by
        unfold pathPrefix; simpa using h0
      dsimp only [Z]; rw [hPt]
      have hBd := egloOscWeightSum_init_le_of_rpow p hn hOsc idx
      dsimp only [thresh]; linarith)
    (fun idx _ j hj ω => by
      have hPt1 : pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) = ω ⟨j + 1, Nat.succ_lt_succ hj⟩ := by
        unfold pathPrefix; congr 1
      have hPt0 : pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j) = ω ⟨j, Nat.lt_succ_of_lt hj⟩ := by
        unfold pathPrefix; congr 1
      dsimp only [Z]; rw [hPt1, hPt0]
      have hB : ∀ st : FullProcessState n (PaperBand1LineIdx n p.R0),
          0 ≤ egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx st ∧
          egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx st ≤ M_abs := fun st => by
        constructor
        · exact Finset.sum_nonneg fun u _ => egloOscWeightFn_nonneg hn hm idx u
        · calc egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx st
              ≤ ∑ _u ∈ st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir (egloOscWeightCell idx).1, M_W :=
                Finset.sum_le_sum fun u _ => egloOscWeightFn_le hn hm hRB2 idx u
            _ = ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir (egloOscWeightCell idx).1).card : ℝ) * M_W := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((n : ℝ) ^ 2) * M_W := mul_le_mul_of_nonneg_right (by
                have hC : (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir (egloOscWeightCell idx).1).card ≤
                    Fintype.card (Fin n × Fin n) := Finset.card_le_univ _
                rw [Fintype.card_prod, Fintype.card_fin] at hC
                have hR : ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir (egloOscWeightCell idx).1).card : ℝ) ≤
                    ((n * n : ℕ) : ℝ) := by exact_mod_cast hC
                push_cast at hR; linarith) hMWPos.le
      have h1 := hB (ω ⟨j + 1, Nat.succ_lt_succ hj⟩)
      have h0 := hB (ω ⟨j, Nat.lt_succ_of_lt hj⟩)
      rw [abs_le]; constructor <;> linarith)
    (fun idx hLive j hj ω hjI => by
      dsimp only
      by_cases hFib : μ.fiberProb ℱ j ω = 0
      · change μ.condExp ℱ j _ ω ≤ p_bad
        unfold FinProbSpace.condExp; rw [if_pos hFib]; exact hpBad0
      · obtain ⟨ω0, hH0, hPos0⟩ : ∃ ω0, ℱ.hist j ω0 = ℱ.hist j ω ∧ 0 < μ.prob ω0 := by
          by_contra hNo; push Not at hNo
          apply hFib; unfold FinProbSpace.fiberProb
          refine Finset.sum_eq_zero fun ω' _ => ?_
          split_ifs with hH
          · exact le_antisymm (hNo ω' hH) (μ.prob_nonneg ω')
          · rfl
        have hBoth := (lt_prefixStop_ruleOrCut_iff rStop (T_exit idx) ω hj.le).mp hjI
        have hjEx : j ≤ T_exit idx := hBoth.2.le
        have hjIStop0 : j < prefixStop rStop ω0 := by
          have hM := prefixStop_gt_isMeasurable hj.le rStop ω0 ω hH0
          simp only [decide_eq_decide] at hM; exact hM.mpr hBoth.1
        have hBadBound := ((hGood j hj ω0 hjIStop0 hPos0).2.2.2 (egloOscWeightCell idx).1
          (egloOscWeightCell idx).2 hLive hjEx).2.2
        have hFibEq : μ.fiberProb ℱ j ω0 = μ.fiberProb ℱ j ω := by
          unfold FinProbSpace.fiberProb; exact Finset.sum_congr rfl fun ω' _ => by rw [hH0]
        have hFib0 : μ.fiberProb ℱ j ω0 ≠ 0 := by rwa [hFibEq]
        change μ.condExp ℱ j _ ω ≤ p_bad
        rw [(μ.condExp_isMeasurable ℱ j _ ω0 ω hH0).symm]
        refine le_trans ?_ hBadBound
        unfold FinProbSpace.condExp
        rw [ite_eq_right_iff.mpr fun h => absurd h hFib0, ite_eq_right_iff.mpr fun h => absurd h hFib0]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω' _ => ?_) (by
          unfold FinProbSpace.fiberProb; exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl])
        by_cases hH' : ℱ.hist j ω' = ℱ.hist j ω0
        · by_cases hPos' : 0 < μ.prob ω'
          · rw [if_pos hH', if_pos hH']
            refine mul_le_mul_of_nonneg_left ?_ (μ.prob_nonneg ω')
            dsimp only
            unfold badIndicator
            change (if B_norm < |(1 / qDen idx (j + 1)) *
                (Z idx ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
                 Z idx ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩))| then (1 : ℝ) else 0) ≤
              (if B_del < ((((ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet \
                  (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet) ∩
                  paperRefinedCellPts hn p.R0 M_dir (egloOscWeightCell idx).1).card : ℝ) / qDen idx (j + 1)
                then (1 : ℝ) else 0)
            by_cases h1 : B_norm < |(1 / qDen idx (j + 1)) *
                (Z idx ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
                 Z idx ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩))|
            · rw [if_pos h1]
              have h2 : B_del < ((((ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet \
                  (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet) ∩
                  paperRefinedCellPts hn p.R0 M_dir (egloOscWeightCell idx).1).card : ℝ) / qDen idx (j + 1) := by
                have hSub := step_openSet_subset_of_fiber_pos_rs spec hj ω0 ω' hH' hPos'
                have hSt'0 : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩ :=
                  agree_of_pathFiltration_eq hj.le hH' ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
                have hPt1 : pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) = ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ := by
                  unfold pathPrefix; congr 1
                have hPt0 : pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j) = ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩ := by
                  unfold pathPrefix; simpa using hSt'0
                dsimp only [Z] at h1; rw [hPt1, hPt0] at h1
                set C := paperRefinedCellPts hn p.R0 M_dir (egloOscWeightCell idx).1
                have hDiffEq : egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩) -
                    egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) =
                    ∑ u ∈ ((ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet \ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet) ∩ C,
                      egloOscWeightFn hn hm (RB2 := RB2) (D₀ := D₀) idx u := by
                  unfold egloOscWeightSum
                  have hInterSub : (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet ∩ C ⊆ (ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ C :=
                    Finset.inter_subset_inter_right hSub
                  have hSetEq : ((ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ C) \ ((ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet ∩ C) =
                      ((ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet \ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet) ∩ C := by
                    ext u; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
                  rw [← hSetEq, Finset.sum_sdiff_eq_sub hInterSub]
                have hAbsDiffLe : |egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
                    egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩)| ≤
                    M_W * ((((ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet \ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet) ∩ C).card : ℝ) := by
                  rw [abs_sub_comm, hDiffEq, abs_of_nonneg (Finset.sum_nonneg fun u _ => egloOscWeightFn_nonneg hn hm idx u)]
                  calc _ ≤ ∑ _u ∈ ((ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet \ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet) ∩ C, M_W :=
                        Finset.sum_le_sum fun u _ => egloOscWeightFn_le hn hm hRB2 idx u
                    _ = M_W * _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
                have hqPos' : 0 < qDen idx (j + 1) := hQPos idx (j + 1)
                rw [abs_mul, abs_of_pos (one_div_pos.mpr hqPos'), one_div_mul_eq_div] at h1
                have hLeNorm : |egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
                    egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩)| / qDen idx (j + 1) ≤
                    M_W * (((((ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet \ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet) ∩ C).card : ℝ) / qDen idx (j + 1)) := by
                  rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hAbsDiffLe hqPos'.le
                have hGt : M_W * B_del < M_W * (((((ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet \ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet) ∩ C).card : ℝ) / qDen idx (j + 1)) :=
                  lt_of_lt_of_le h1 hLeNorm
                exact lt_of_mul_lt_mul_left hGt hMWPos.le
              rw [if_pos h2]
            · rw [if_neg h1]; split_ifs <;> norm_num
          · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hPos') (μ.prob_nonneg ω')
            rw [if_pos hH', if_pos hH', h0, zero_mul, zero_mul]
        · rw [if_neg hH', if_neg hH'])
    (fun idx hLive j hj ω hjI => by
      dsimp only
      by_cases hFib : μ.fiberProb ℱ j ω = 0
      · change μ.condExp ℱ j _ ω ≤ A_step
        unfold FinProbSpace.condExp; rw [if_pos hFib]; exact hAstepPos.le
      · obtain ⟨ω0, hH0, hPos0⟩ : ∃ ω0, ℱ.hist j ω0 = ℱ.hist j ω ∧ 0 < μ.prob ω0 := by
          by_contra hNo; push Not at hNo
          apply hFib; unfold FinProbSpace.fiberProb
          refine Finset.sum_eq_zero fun ω' _ => ?_
          split_ifs with hH
          · exact le_antisymm (hNo ω' hH) (μ.prob_nonneg ω')
          · rfl
        have hBoth := (lt_prefixStop_ruleOrCut_iff rStop (T_exit idx) ω hj.le).mp hjI
        have hjEx : j ≤ T_exit idx := hBoth.2.le
        have hjIStop0 : j < prefixStop rStop ω0 := by
          have hM := prefixStop_gt_isMeasurable hj.le rStop ω0 ω hH0
          simp only [decide_eq_decide] at hM; exact hM.mpr hBoth.1
        have hFibEq : μ.fiberProb ℱ j ω0 = μ.fiberProb ℱ j ω := by
          unfold FinProbSpace.fiberProb; exact Finset.sum_congr rfl fun ω' _ => by rw [hH0]
        have hFib0 : μ.fiberProb ℱ j ω0 ≠ 0 := by rwa [hFibEq]
        have hG := hGood j hj ω0 hjIStop0 hPos0
        have hGc := hG.2.2.2 (egloOscWeightCell idx).1 (egloOscWeightCell idx).2 hLive hjEx
        have hDrift2 := (concretePaperSpecFull_weightedOpenSum_oneStep_drift hn hj
          (egloOscWeightFn hn hm (RB2 := RB2) (D₀ := D₀) idx) (egloOscWeightFn_nonneg hn hm idx)
          (egloOscWeightCell idx).1 ω0 hPos0 hG.1 hG.2.1
          (fun v hv => (hGc.2.1 v hv).1) (fun v hv => (hGc.2.1 v hv).2.1)
          (fun v hv => (hGc.2.1 v hv).2.2.1) hG.2.2.1 hGc.1
          (fun v hv => ⟨(hGc.2.1 v hv).2.2.2.1, (hGc.2.1 v hv).2.2.2.2.1⟩)
          (fun v hv => (hGc.2.1 v hv).2.2.2.2.2)).2
        have hZLe : egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩) ≤
            qDen idx j * thresh := by
          by_contra hGt; push Not at hGt
          apply hStopIncl j hj ω0 hjIStop0
          refine ⟨idx, hLive, hjEx, ?_⟩
          have hPt : pathPrefix ω0 ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j) = ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩ := by
            unfold pathPrefix; congr 1
          rw [hPt]; exact hGt
        have hCEEq : μ.condExp ℱ j (fun ω' => |(1 / qDen idx (j + 1)) *
            (Z idx ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
             Z idx ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩))|) ω =
            (1 / qDen idx (j + 1)) * μ.condExp ℱ j (fun ω' =>
              |egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
               egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩)|) ω0 := by
          rw [← μ.condExp_const_mul ℱ j (1 / qDen idx (j + 1)) _ ω0]
          have hM := (μ.condExp_isMeasurable ℱ j (fun ω' => |(1 / qDen idx (j + 1)) *
            (Z idx ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
             Z idx ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩))|) ω0 ω hH0).symm
          rw [hM]; unfold FinProbSpace.condExp
          rw [ite_eq_right_iff.mpr fun h => absurd h hFib0, ite_eq_right_iff.mpr fun h => absurd h hFib0]
          congr 1; refine Finset.sum_congr rfl fun ω' _ => ?_
          by_cases hH' : ℱ.hist j ω' = ℱ.hist j ω0
          · rw [if_pos hH', if_pos hH']
            have hSt'0 : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩ :=
              agree_of_pathFiltration_eq hj.le hH' ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
            have hPt1 : pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) = ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ := by
              unfold pathPrefix; congr 1
            have hPt0 : pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j) = ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩ := by
              unfold pathPrefix; simpa using hSt'0
            dsimp only [Z]; rw [hPt1, hPt0, abs_mul, abs_of_pos (one_div_pos.mpr (hQPos idx (j + 1)))]
          · simp [hH']
        change μ.condExp ℱ j (fun ω' => |(1 / qDen idx (j + 1)) *
            (Z idx ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
             Z idx ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩))|) ω ≤ A_step
        rw [hCEEq]
        have hBarLe : concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (egloOscWeightCell idx).1 ≤ certAlphaDiscDerivMax := by
          unfold concreteAlphaDiscDerivBarGen finsetMaxReal
          split_ifs with hNe
          · exact Finset.sup'_le hNe _ fun v' _ => concreteAlphaDiscDerivGen_le_const hn3 p.R0 M_dir RB2 hj.le v'
          · unfold certAlphaDiscDerivMax; norm_num
        have hLowEq : spec.hLowMax j = concreteHLowMax p.C0 p.uMax p.eta1 n 0 := rfl
        have hCoefLe : (D : ℝ) * R1_max + spec.hLowMax j +
            concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (egloOscWeightCell idx).1 *
              (Real.log (n : ℝ) / (n : ℝ)) + δ_Y ≤
            (D : ℝ) * R1_max + concreteHLowMax p.C0 p.uMax p.eta1 n 0 +
              certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) + δ_Y := by
          rw [hLowEq]
          have hMul := mul_le_mul_of_nonneg_right hBarLe (by positivity : (0 : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ))
          linarith
        have hZNN : 0 ≤ egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩) :=
          Finset.sum_nonneg fun u _ => egloOscWeightFn_nonneg hn hm idx u
        have hLow0 : 0 ≤ concreteHLowMax p.C0 p.uMax p.eta1 n 0 := by
          unfold concreteHLowMax; have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity
        have hDMaxNN : 0 ≤ certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; norm_num
        have hCoefBigNN : 0 ≤ (D : ℝ) * R1_max + concreteHLowMax p.C0 p.uMax p.eta1 n 0 +
            certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) + δ_Y := by positivity
        have hZDiv : (1 / qDen idx (j + 1)) * egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩) ≤
            2 * thresh := by
          calc (1 / qDen idx (j + 1)) * egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩)
              ≤ (1 / qDen idx (j + 1)) * (qDen idx j * thresh) :=
                mul_le_mul_of_nonneg_left hZLe (one_div_nonneg.mpr (hQPos idx (j + 1)).le)
            _ = (qDen idx j / qDen idx (j + 1)) * thresh := by ring
            _ ≤ 2 * thresh := mul_le_mul_of_nonneg_right (hQStepRatio idx j hj) hThreshPos.le
        calc (1 / qDen idx (j + 1)) * μ.condExp ℱ j _ ω0
            ≤ (1 / qDen idx (j + 1)) * (((D : ℝ) * R1_max + spec.hLowMax j +
                concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (egloOscWeightCell idx).1 *
                  (Real.log (n : ℝ) / (n : ℝ)) + δ_Y) *
                egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩)) :=
              mul_le_mul_of_nonneg_left hDrift2 (one_div_nonneg.mpr (hQPos idx (j + 1)).le)
          _ ≤ (1 / qDen idx (j + 1)) * (((D : ℝ) * R1_max + concreteHLowMax p.C0 p.uMax p.eta1 n 0 +
                certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) + δ_Y) *
                egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCoefLe hZNN) (one_div_nonneg.mpr (hQPos idx (j + 1)).le)
          _ = ((D : ℝ) * R1_max + concreteHLowMax p.C0 p.uMax p.eta1 n 0 +
                certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) + δ_Y) *
              ((1 / qDen idx (j + 1)) * egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω0 ⟨j, Nat.lt_succ_of_le hj.le⟩)) := by ring
          _ ≤ ((D : ℝ) * R1_max + concreteHLowMax p.C0 p.uMax p.eta1 n 0 +
                certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) + δ_Y) * (2 * thresh) :=
              mul_le_mul_of_nonneg_left hZDiv hCoefBigNN
          _ = A_step := by dsimp only [A_step]; ring)
    (fun idx hLive j hj hjEx ω hjI hPos => by
      -- Discharge `hDrift` via `concretePaperSpecFull_weightedOpenSum_oneStep_drift.1` + `concreteAlphaTotGen_step_sub_left_le`!
      have hG := hGood j hj ω hjI hPos
      have hGc := hG.2.2.2 (egloOscWeightCell idx).1 (egloOscWeightCell idx).2 hLive hjEx
      have hDrift1 := (concretePaperSpecFull_weightedOpenSum_oneStep_drift hn hj
        (egloOscWeightFn hn hm (RB2 := RB2) (D₀ := D₀) idx) (egloOscWeightFn_nonneg hn hm idx)
        (egloOscWeightCell idx).1 ω hPos hG.1 hG.2.1
        (fun v hv => (hGc.2.1 v hv).1) (fun v hv => (hGc.2.1 v hv).2.1)
        (fun v hv => (hGc.2.1 v hv).2.2.1) hG.2.2.1 hGc.1
        (fun v hv => ⟨(hGc.2.1 v hv).2.2.2.1, (hGc.2.1 v hv).2.2.2.2.1⟩)
        (fun v hv => (hGc.2.1 v hv).2.2.2.2.2)).1
      have hCEEq : μ.condExp ℱ j (fun ω' =>
          Z idx ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
          Z idx ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩)) ω =
          μ.condExp ℱ j (fun ω' =>
            egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)) ω := by
        have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
          have hP : 0 < μ.fiberProb ℱ j ω := by
            unfold FinProbSpace.fiberProb
            exact lt_of_lt_of_le hPos
              (Finset.single_le_sum (f := fun ω' => if ℱ.hist j ω' = ℱ.hist j ω then μ.prob ω' else 0)
                (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω) |> fun h => by simpa using h)
          exact hP.ne'
        unfold FinProbSpace.condExp
        rw [ite_eq_right_iff.mpr fun h => absurd h hFib, ite_eq_right_iff.mpr fun h => absurd h hFib]
        congr 1; refine Finset.sum_congr rfl fun ω' _ => ?_
        by_cases hH' : ℱ.hist j ω' = ℱ.hist j ω
        · rw [if_pos hH', if_pos hH']
          have hSt'0 : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = ω ⟨j, Nat.lt_succ_of_le hj.le⟩ :=
            agree_of_pathFiltration_eq hj.le hH' ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
          have hPt1 : pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) = ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ := by
            unfold pathPrefix; congr 1
          have hPt0 : pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j) = ω ⟨j, Nat.lt_succ_of_le hj.le⟩ := by
            unfold pathPrefix; simpa using hSt'0
          dsimp only [Z]; rw [hPt1, hPt0]
        · simp [hH']
      have hPt0 : pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j) = ω ⟨j, Nat.lt_succ_of_le hj.le⟩ := by
        unfold pathPrefix; congr 1
      change (1 / qDen idx (j + 1)) *
          μ.condExp ℱ j (fun ω' =>
            Z idx ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            Z idx ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩)) ω +
        (1 / qDen idx (j + 1) - 1 / qDen idx j) *
          Z idx ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) ≤
        d_step * (Z idx ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) / qDen idx j)
      rw [hCEEq]
      dsimp only [Z]
      rw [hPt0]
      set Zj := egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)
      have hZjNN : 0 ≤ Zj := Finset.sum_nonneg fun u _ => egloOscWeightFn_nonneg hn hm idx u
      -- Exact `1 / qDen(j+1) - 1 / qDen(j) = (1 / qDen(j+1)) * (1 - exp(-Δexact)) ≤ (1 / qDen(j+1)) * Δexact`:
      set Δexact : ℝ := (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) (egloOscWeightCell idx).1 -
          concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j (egloOscWeightCell idx).1) * Real.log (n : ℝ)
      have hQuad := (concreteAlphaTotGen_step_sub_left_le hn3 p.R0 M_dir RB2
        (C0 := p.C0) (uMax := p.uMax) (eta1 := p.eta1) j (egloOscWeightCell idx).1).2
      have hInvDiff : 1 / qDen idx (j + 1) - 1 / qDen idx j ≤ (1 / qDen idx (j + 1)) * Δexact := by
        have hRatioEq : qDen idx (j + 1) / qDen idx j = Real.exp (-Δexact) := by
          dsimp only [qDen, Δexact]; unfold concreteQSlHatGen
          rw [← Real.exp_sub]; congr 1; ring
        have hEq : 1 / qDen idx (j + 1) - 1 / qDen idx j =
            (1 / qDen idx (j + 1)) * (1 - Real.exp (-Δexact)) := by
          rw [← hRatioEq]; field_simp [(hQPos idx j).ne', (hQPos idx (j + 1)).ne']
        rw [hEq]
        refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (hQPos idx (j + 1)).le)
        linarith [Real.add_one_le_exp (-Δexact)]
      have hDrCombined : (1 / qDen idx (j + 1)) *
          μ.condExp ℱ j (fun ω' =>
            egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)) ω +
          (1 / qDen idx (j + 1) - 1 / qDen idx j) * Zj ≤
          (1 / qDen idx (j + 1)) * ((d_step / 2) * Zj) := by
        have hDrift1' : μ.condExp ℱ j (fun ω' =>
            egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)) ω ≤
            -((spec.hLowMax j +
              concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (egloOscWeightCell idx).1 *
                (Real.log (n : ℝ) / (n : ℝ))) - δ_Y - P_thin_max * ((D : ℝ) * R1_max + H_sl_max)) * Zj := hDrift1
        have h1 := mul_le_mul_of_nonneg_left hDrift1' (one_div_nonneg.mpr (hQPos idx (j + 1)).le)
        have h2 := mul_le_mul_of_nonneg_right hInvDiff hZjNN
        have hLowEq : spec.hLowMax j = concreteHLowMax p.C0 p.uMax p.eta1 n j := rfl
        have hGap : Δexact - ((spec.hLowMax j +
            concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (egloOscWeightCell idx).1 *
              (Real.log (n : ℝ) / (n : ℝ))) - δ_Y - P_thin_max * ((D : ℝ) * R1_max + H_sl_max)) ≤ d_step / 2 := by
          rw [hLowEq]; dsimp only [d_step, Δexact] at hQuad ⊢; linarith
        have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGap hZjNN)
          (one_div_nonneg.mpr (hQPos idx (j + 1)).le)
        have hAlg : (1 / qDen idx (j + 1)) * (-((spec.hLowMax j +
            concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (egloOscWeightCell idx).1 *
              (Real.log (n : ℝ) / (n : ℝ))) - δ_Y - P_thin_max * ((D : ℝ) * R1_max + H_sl_max)) * Zj) +
            (1 / qDen idx (j + 1)) * Δexact * Zj =
            (1 / qDen idx (j + 1)) * ((Δexact - ((spec.hLowMax j +
              concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (egloOscWeightCell idx).1 *
                (Real.log (n : ℝ) / (n : ℝ))) - δ_Y - P_thin_max * ((D : ℝ) * R1_max + H_sl_max))) * Zj) := by ring
        linarith [h1, h2, h3, hAlg]
      have hRatio2 : (1 / qDen idx (j + 1)) * ((d_step / 2) * Zj) ≤ d_step * (Zj / qDen idx j) := by
        have hEq : (1 / qDen idx (j + 1)) * ((d_step / 2) * Zj) =
            (qDen idx j / qDen idx (j + 1)) * ((d_step / 2) * (Zj / qDen idx j)) := by
          field_simp [(hQPos idx j).ne', (hQPos idx (j + 1)).ne']
        rw [hEq]
        have hRHSNN : 0 ≤ (d_step / 2) * (Zj / qDen idx j) := by
          have := hQPos idx j; positivity
        calc _ ≤ 2 * ((d_step / 2) * (Zj / qDen idx j)) := mul_le_mul_of_nonneg_right (hQStepRatio idx j hj) hRHSNN
          _ = d_step * (Zj / qDen idx j) := by ring
      exact le_trans hDrCombined hRatio2)

/-! ### 4. Character Trig Shift & `qSl` Inverse-Step Taylor Helpers for `ConcreteGloRSTail` -/

/-- Exact trigonometric angle-addition shift identity connecting `egloCharWeight D₀ a isIm v`
    and `egloCharWeight D₀ a isIm w` via `cos(2π a · (v - w) / D₀)` and `sin(2π a · (v - w) / D₀)`. -/
lemma egloCharWeight_shift_cos_sin {n D₀ : ℕ} (a : NonTrivCharIdx D₀) (isIm : Bool)
    (v w : Fin n × Fin n) :
    let Δθ : ℝ := 2 * Real.pi *
      (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (w.1.1 : ℤ)) +
        (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (w.2.1 : ℤ))) : ℝ) / (D₀ : ℝ)
    egloCharWeight D₀ a isIm v =
      egloCharWeight D₀ a isIm w * Real.cos Δθ +
      (if isIm then (1 : ℝ) else -1) * egloCharWeight D₀ a (!isIm) w * Real.sin Δθ := by
  intro Δθ
  set θv : ℝ := 2 * Real.pi * (((a.1.1 : ℤ) * (v.1.1 : ℤ) + (a.1.2 : ℤ) * (v.2.1 : ℤ) : ℤ) : ℝ) / (D₀ : ℝ)
  set θw : ℝ := 2 * Real.pi * (((a.1.1 : ℤ) * (w.1.1 : ℤ) + (a.1.2 : ℤ) * (w.2.1 : ℤ) : ℤ) : ℝ) / (D₀ : ℝ)
  have hθEq : θv = θw + Δθ := by
    dsimp only [θv, θw, Δθ]; push_cast; ring
  have hRe : ∀ u : Fin n × Fin n,
      egloCharWeight D₀ a false u =
        Real.cos (2 * Real.pi * (((a.1.1 : ℤ) * (u.1.1 : ℤ) + (a.1.2 : ℤ) * (u.2.1 : ℤ) : ℤ) : ℝ) / (D₀ : ℝ)) := by
    intro u; unfold egloCharWeight addChar2D Process.toZ
    simp only [Bool.false_eq_true, ↓reduceIte, Complex.exp_ofReal_mul_I_re]
  have hIm : ∀ u : Fin n × Fin n,
      egloCharWeight D₀ a true u =
        Real.sin (2 * Real.pi * (((a.1.1 : ℤ) * (u.1.1 : ℤ) + (a.1.2 : ℤ) * (u.2.1 : ℤ) : ℤ) : ℝ) / (D₀ : ℝ)) := by
    intro u; unfold egloCharWeight addChar2D Process.toZ
    simp only [↓reduceIte, Complex.exp_ofReal_mul_I_im]
  cases isIm
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [hRe v, hRe w, hIm w]
    change Real.cos θv = Real.cos θw * Real.cos Δθ + -1 * Real.sin θw * Real.sin Δθ
    rw [hθEq, Real.cos_add]; ring
  · simp only [↓reduceIte, Bool.not_true]
    rw [hIm v, hIm w, hRe w]
    change Real.sin θv = Real.sin θw * Real.cos Δθ + 1 * Real.cos θw * Real.sin Δθ
    rw [hθEq, Real.sin_add]; ring

/-- Exact character-weight `cos`/`sin` decomposition for a fixed second endpoint `w`. -/
lemma sum_egloCharWeight_band3CollinearPairs_singleton_right {n D₀ RB2 : ℕ}
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (B₃ C₁ : Finset (Fin n × Fin n)) (w : Fin n × Fin n) :
    (∑ v ∈ B₃, egloCharWeight D₀ a isIm v * (band3CollinearPairs RB2 v C₁ {w} : ℝ)) =
      egloCharWeight D₀ a isIm w * (∑ v ∈ B₃, band3CollinearPairsCos D₀ a RB2 v C₁ {w} false) +
      (if isIm then (1 : ℝ) else -1) * egloCharWeight D₀ a (!isIm) w *
        (∑ v ∈ B₃, band3CollinearPairsSin D₀ a RB2 v C₁ {w} false) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold band3CollinearPairs band3CollinearPairsCos band3CollinearPairsSin
  have hConst : ∀ S : Finset ((Fin n × Fin n) × (Fin n × Fin n)),
      (∀ wz ∈ S, wz.2 = w) →
      egloCharWeight D₀ a isIm v * (S.card : ℝ) =
        egloCharWeight D₀ a isIm w * (∑ wz ∈ S, Real.cos (2 * Real.pi *
          (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (wz.2.1.1 : ℤ)) +
            (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (wz.2.2.1 : ℤ))) : ℝ) / (D₀ : ℝ))) +
        (if isIm then (1 : ℝ) else -1) * egloCharWeight D₀ a (!isIm) w * (∑ wz ∈ S, Real.sin (2 * Real.pi *
          (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (wz.2.1.1 : ℤ)) +
            (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (wz.2.2.1 : ℤ))) : ℝ) / (D₀ : ℝ))) := by
    intro S hS
    have hShift := egloCharWeight_shift_cos_sin a isIm v w
    dsimp only at hShift
    have hC : (∑ wz ∈ S, Real.cos (2 * Real.pi *
          (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (wz.2.1.1 : ℤ)) +
            (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (wz.2.2.1 : ℤ))) : ℝ) / (D₀ : ℝ))) =
        (S.card : ℝ) * Real.cos (2 * Real.pi *
          (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (w.1.1 : ℤ)) +
            (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (w.2.1 : ℤ))) : ℝ) / (D₀ : ℝ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun wz hwz => by rw [hS wz hwz]
    have hSn : (∑ wz ∈ S, Real.sin (2 * Real.pi *
          (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (wz.2.1.1 : ℤ)) +
            (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (wz.2.2.1 : ℤ))) : ℝ) / (D₀ : ℝ))) =
        (S.card : ℝ) * Real.sin (2 * Real.pi *
          (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (w.1.1 : ℤ)) +
            (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (w.2.1 : ℤ))) : ℝ) / (D₀ : ℝ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun wz hwz => by rw [hS wz hwz]
    rw [hC, hSn, hShift]; ring
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact hConst _ fun wz hwz => Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hwz).1).2

/-- Symmetric character-weight `cos`/`sin` decomposition for a fixed first endpoint `q`. -/
lemma sum_egloCharWeight_band3CollinearPairs_singleton_left {n D₀ RB2 : ℕ}
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (B₃ C₂ : Finset (Fin n × Fin n)) (q : Fin n × Fin n) :
    (∑ v ∈ B₃, egloCharWeight D₀ a isIm v * (band3CollinearPairs RB2 v {q} C₂ : ℝ)) =
      egloCharWeight D₀ a isIm q * (∑ v ∈ B₃, band3CollinearPairsCos D₀ a RB2 v {q} C₂ true) +
      (if isIm then (1 : ℝ) else -1) * egloCharWeight D₀ a (!isIm) q *
        (∑ v ∈ B₃, band3CollinearPairsSin D₀ a RB2 v {q} C₂ true) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold band3CollinearPairs band3CollinearPairsCos band3CollinearPairsSin
  have hConst : ∀ S : Finset ((Fin n × Fin n) × (Fin n × Fin n)),
      (∀ wz ∈ S, wz.1 = q) →
      egloCharWeight D₀ a isIm v * (S.card : ℝ) =
        egloCharWeight D₀ a isIm q * (∑ wz ∈ S, Real.cos (2 * Real.pi *
          (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (wz.1.1.1 : ℤ)) +
            (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (wz.1.2.1 : ℤ))) : ℝ) / (D₀ : ℝ))) +
        (if isIm then (1 : ℝ) else -1) * egloCharWeight D₀ a (!isIm) q * (∑ wz ∈ S, Real.sin (2 * Real.pi *
          (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (wz.1.1.1 : ℤ)) +
            (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (wz.1.2.1 : ℤ))) : ℝ) / (D₀ : ℝ))) := by
    intro S hS
    have hShift := egloCharWeight_shift_cos_sin a isIm v q
    dsimp only at hShift
    have hC : (∑ wz ∈ S, Real.cos (2 * Real.pi *
          (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (wz.1.1.1 : ℤ)) +
            (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (wz.1.2.1 : ℤ))) : ℝ) / (D₀ : ℝ))) =
        (S.card : ℝ) * Real.cos (2 * Real.pi *
          (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (q.1.1 : ℤ)) +
            (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (q.2.1 : ℤ))) : ℝ) / (D₀ : ℝ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun wz hwz => by rw [hS wz hwz]
    have hSn : (∑ wz ∈ S, Real.sin (2 * Real.pi *
          (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (wz.1.1.1 : ℤ)) +
            (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (wz.1.2.1 : ℤ))) : ℝ) / (D₀ : ℝ))) =
        (S.card : ℝ) * Real.sin (2 * Real.pi *
          (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (q.1.1 : ℤ)) +
            (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (q.2.1 : ℤ))) : ℝ) / (D₀ : ℝ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun wz hwz => by rw [hS wz hwz]
    rw [hC, hSn, hShift]; ring
  simp only [↓reduceIte]
  exact hConst _ fun wz hwz => Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hwz).1).1

/-- Exact one-step `1 / qSl(j+1, c) - 1 / qSl(j, c)` Taylor + quadrature approximation! -/
lemma concreteQSlHatGen_inv_step_sub_err {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (j : ℕ) (c : PaperRefinedCell R0)
    (hΔLe1 :
      let hn : 0 < n := by omega
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ) ≤ 1) :
    let hn : 0 < n := by omega
    let qSl : ℕ → ℝ := fun t => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let Δleft : ℝ := concreteHLowMax C0 uMax eta1 n j +
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ))
    let Δexact : ℝ := (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ)
    |(1 / qSl (j + 1) - 1 / qSl j) - (1 / qSl (j + 1)) * Δleft| ≤
      (1 / qSl (j + 1)) * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δexact ^ 2) := by
  intro hn qSl Δleft Δexact
  have hQuad := concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) j c
  have hQPos : ∀ t, 0 < qSl t := fun _ => Real.exp_pos _
  have hLeftNN : 0 ≤ Δleft := by
    dsimp only [Δleft]; unfold concreteHLowMax
    have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hBarNN : 0 ≤ concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c :=
      concreteAlphaDiscDerivBarGen_nonneg _ _ _ _ hn R0 M_dir RB2 j c
    positivity
  have hΔNN : 0 ≤ Δexact := by linarith [hQuad.1, hLeftNN]
  have hRatioEq : qSl (j + 1) / qSl j = Real.exp (-Δexact) := by
    dsimp only [qSl, Δexact]; unfold concreteQSlHatGen; rw [← Real.exp_sub]; congr 1; ring
  have hEq : (1 / qSl (j + 1) - 1 / qSl j) - (1 / qSl (j + 1)) * Δleft =
      (1 / qSl (j + 1)) * (((1 - Real.exp (-Δexact)) - Δexact) + (Δexact - Δleft)) := by
    have hInv : 1 / qSl (j + 1) - 1 / qSl j = (1 / qSl (j + 1)) * (1 - Real.exp (-Δexact)) := by
      rw [← hRatioEq]; field_simp [(hQPos j).ne', (hQPos (j + 1)).ne']
    rw [hInv]; ring
  rw [hEq, abs_mul, abs_of_pos (one_div_pos.mpr (hQPos (j + 1)))]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (hQPos (j + 1)).le)
  have hTaylor : |(1 - Real.exp (-Δexact)) - Δexact| ≤ Δexact ^ 2 := by
    have hLo : 1 - Δexact ≤ Real.exp (-Δexact) := by linarith [Real.add_one_le_exp (-Δexact)]
    have hB := Real.exp_bound (x := -Δexact) (n := 2) (by rw [abs_neg, abs_of_nonneg hΔNN]; exact hΔLe1) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, abs_neg, abs_of_nonneg hΔNN] at hB
    have hHi := (abs_le.mp hB).2
    rw [abs_le]; constructor <;> nlinarith
  have hQuadAbs : |Δexact - Δleft| ≤ (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := by
    rw [abs_of_nonneg hQuad.1]; exact hQuad.2
  calc _ ≤ |(1 - Real.exp (-Δexact)) - Δexact| + |Δexact - Δleft| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- Exact one-step inverse-product error for `qDen_2(t) = qSl(t, c₂) * qSl(t, c₃)` (used by `S_k, Ŝ_k`). -/
lemma concreteQSlHatGen_prod2_inv_step_sub_err {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (j : ℕ) (c₂ c₃ : PaperRefinedCell R0)
    (hΔLe1 :
      let hn : 0 < n := by omega
      let d := fun c => (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
          concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ)
      d c₂ + d c₃ ≤ 1) :
    let hn : 0 < n := by omega
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₂ * qSl t c₃
    let Δleft : PaperRefinedCell R0 → ℝ := fun c => concreteHLowMax C0 uMax eta1 n j +
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ))
    let Δexact : PaperRefinedCell R0 → ℝ := fun c =>
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ)
    |(1 / qDen (j + 1) - 1 / qDen j) - (1 / qDen (j + 1)) * (Δleft c₂ + Δleft c₃)| ≤
      (1 / qDen (j + 1)) * (certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (Δexact c₂ + Δexact c₃) ^ 2) := by
  intro hn qSl qDen Δleft Δexact
  have hQ2 := concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) j c₂
  have hQ3 := concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) j c₃
  have hQPos : ∀ t, 0 < qDen t := fun _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hLeftNN : ∀ c, 0 ≤ Δleft c := fun c => by
    dsimp only [Δleft]; unfold concreteHLowMax
    have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hBarNN : 0 ≤ concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c :=
      concreteAlphaDiscDerivBarGen_nonneg _ _ _ _ hn R0 M_dir RB2 j c
    positivity
  set Δsum : ℝ := Δexact c₂ + Δexact c₃
  have hΔNN : 0 ≤ Δsum := by dsimp only [Δsum]; linarith [hQ2.1, hQ3.1, hLeftNN c₂, hLeftNN c₃]
  have hRatioEq : qDen (j + 1) / qDen j = Real.exp (-Δsum) := by
    dsimp only [qDen, qSl, Δsum, Δexact]; unfold concreteQSlHatGen
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  have hEq : (1 / qDen (j + 1) - 1 / qDen j) - (1 / qDen (j + 1)) * (Δleft c₂ + Δleft c₃) =
      (1 / qDen (j + 1)) * (((1 - Real.exp (-Δsum)) - Δsum) + ((Δexact c₂ - Δleft c₂) + (Δexact c₃ - Δleft c₃))) := by
    have hInv : 1 / qDen (j + 1) - 1 / qDen j = (1 / qDen (j + 1)) * (1 - Real.exp (-Δsum)) := by
      rw [← hRatioEq]; field_simp [(hQPos j).ne', (hQPos (j + 1)).ne']
    rw [hInv]; dsimp only [Δsum]; ring
  rw [hEq, abs_mul, abs_of_pos (one_div_pos.mpr (hQPos (j + 1)))]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (hQPos (j + 1)).le)
  have hTaylor : |(1 - Real.exp (-Δsum)) - Δsum| ≤ Δsum ^ 2 := by
    have hLo : 1 - Δsum ≤ Real.exp (-Δsum) := by linarith [Real.add_one_le_exp (-Δsum)]
    have hB := Real.exp_bound (x := -Δsum) (n := 2) (by rw [abs_neg, abs_of_nonneg hΔNN]; exact hΔLe1) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, abs_neg, abs_of_nonneg hΔNN] at hB
    have hHi := (abs_le.mp hB).2
    rw [abs_le]; constructor <;> nlinarith
  have hQuadAbs : |(Δexact c₂ - Δleft c₂) + (Δexact c₃ - Δleft c₃)| ≤
      certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := by
    rw [abs_of_nonneg (add_nonneg hQ2.1 hQ3.1)]; linarith [hQ2.2, hQ3.2]
  calc _ ≤ |(1 - Real.exp (-Δsum)) - Δsum| + |(Δexact c₂ - Δleft c₂) + (Δexact c₃ - Δleft c₃)| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- Exact one-step inverse-product error for `qDen_3(t) = qSl(t, c₁) * qSl(t, c₂) * qSl(t, c₃)` (used by `R_k, R̂_k`). -/
lemma concreteQSlHatGen_prod3_inv_step_sub_err {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (j : ℕ) (c₁ c₂ c₃ : PaperRefinedCell R0)
    (hΔLe1 :
      let hn : 0 < n := by omega
      let d := fun c => (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
          concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ)
      d c₁ + d c₂ + d c₃ ≤ 1) :
    let hn : 0 < n := by omega
    let qSl : ℕ → PaperRefinedCell R0 → ℝ := fun t c =>
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen : ℕ → ℝ := fun t => qSl t c₁ * qSl t c₂ * qSl t c₃
    let Δleft : PaperRefinedCell R0 → ℝ := fun c => concreteHLowMax C0 uMax eta1 n j +
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        (certStageOfStep n) hn R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ))
    let Δexact : PaperRefinedCell R0 → ℝ := fun c =>
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ)
    |(1 / qDen (j + 1) - 1 / qDen j) - (1 / qDen (j + 1)) * (Δleft c₁ + Δleft c₂ + Δleft c₃)| ≤
      (1 / qDen (j + 1)) * ((3 / 2 : ℝ) * certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) +
        (Δexact c₁ + Δexact c₂ + Δexact c₃) ^ 2) := by
  intro hn qSl qDen Δleft Δexact
  have hQ1 := concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) j c₁
  have hQ2 := concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) j c₂
  have hQ3 := concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) j c₃
  have hQPos : ∀ t, 0 < qDen t := fun _ => mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _)
  have hLeftNN : ∀ c, 0 ≤ Δleft c := fun c => by
    dsimp only [Δleft]; unfold concreteHLowMax
    have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hBarNN : 0 ≤ concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c :=
      concreteAlphaDiscDerivBarGen_nonneg _ _ _ _ hn R0 M_dir RB2 j c
    positivity
  set Δsum : ℝ := Δexact c₁ + Δexact c₂ + Δexact c₃
  have hΔNN : 0 ≤ Δsum := by dsimp only [Δsum]; linarith [hQ1.1, hQ2.1, hQ3.1, hLeftNN c₁, hLeftNN c₂, hLeftNN c₃]
  have hRatioEq : qDen (j + 1) / qDen j = Real.exp (-Δsum) := by
    dsimp only [qDen, qSl, Δsum, Δexact]; unfold concreteQSlHatGen
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  have hEq : (1 / qDen (j + 1) - 1 / qDen j) - (1 / qDen (j + 1)) * (Δleft c₁ + Δleft c₂ + Δleft c₃) =
      (1 / qDen (j + 1)) * (((1 - Real.exp (-Δsum)) - Δsum) +
        ((Δexact c₁ - Δleft c₁) + (Δexact c₂ - Δleft c₂) + (Δexact c₃ - Δleft c₃))) := by
    have hInv : 1 / qDen (j + 1) - 1 / qDen j = (1 / qDen (j + 1)) * (1 - Real.exp (-Δsum)) := by
      rw [← hRatioEq]; field_simp [(hQPos j).ne', (hQPos (j + 1)).ne']
    rw [hInv]; dsimp only [Δsum]; ring
  rw [hEq, abs_mul, abs_of_pos (one_div_pos.mpr (hQPos (j + 1)))]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (hQPos (j + 1)).le)
  have hTaylor : |(1 - Real.exp (-Δsum)) - Δsum| ≤ Δsum ^ 2 := by
    have hLo : 1 - Δsum ≤ Real.exp (-Δsum) := by linarith [Real.add_one_le_exp (-Δsum)]
    have hB := Real.exp_bound (x := -Δsum) (n := 2) (by rw [abs_neg, abs_of_nonneg hΔNN]; exact hΔLe1) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, abs_neg, abs_of_nonneg hΔNN] at hB
    have hHi := (abs_le.mp hB).2
    rw [abs_le]; constructor <;> nlinarith
  have hQuadAbs : |(Δexact c₁ - Δleft c₁) + (Δexact c₂ - Δleft c₂) + (Δexact c₃ - Δleft c₃)| ≤
      (3 / 2 : ℝ) * certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := by
    rw [abs_of_nonneg (by linarith [hQ1.1, hQ2.1, hQ3.1])]; linarith [hQ1.2, hQ2.2, hQ3.2]
  calc _ ≤ |(1 - Real.exp (-Δsum)) - Δsum| +
        |(Δexact c₁ - Δleft c₁) + (Δexact c₂ - Δleft c₂) + (Δexact c₃ - Δleft c₃)| := abs_add_le _ _
    _ ≤ _ := by linarith

end NoThreeInLine.Closure
