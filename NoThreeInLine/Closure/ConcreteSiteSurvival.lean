import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcretePaperProcess
import NoThreeInLine.Closure.ConcreteStoppingRules
import NoThreeInLine.Closure.ConcreteFirstTail
import NoThreeInLine.Closure.ConcreteSecondTail
import NoThreeInLine.Closure.ConcreteBand1ODETracking

/-!
# Concrete Site-Survival Physics, Exact Band-2 Cancellation & Target-Rule Elimination (`ConcreteSiteSurvival`)

Establishes four core concrete bridges directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`
(ZERO `sorry`, ZERO `native_decide`, standard axioms only):

1. **Complete Deterministic Elimination of `ruleGloTargetLeOne` (`concreteTargetRate_le_one_of_dirCap`,
   `prefixStop_or_ruleGloTargetLeOne_eq`)**:
   Uses `ConcreteBand1ODETracking.band1CumLoadStep_le_cap_of_dirCap` and `band1TildeLambda_le_certMaxStageRate`
   to prove `spec.targetRate k l ≤ 1` deterministically for every `k < N` and every Band-1 line `l`
   whenever `2 * certMaxStageRate ≤ (45/100) * certEpsDir * n`, removing `ruleGloTargetLeOne` from `I_glo`!
2. **Support-Level Band-1 Line-State Invariant (`FullBand1Invariant`,
   `fullThreeBandKernel_fullBand1Invariant_of_prob_pos`)**:
   Proves along every positive-probability trajectory of `fullThreeBandKernel` that closed Band-1 lines
   (`lineState l = 2`) contain zero open points and every Band-1 line containing a placed point has
   `lineState l ≥ 1`.
3. **Exact One-Step Site-Deletion Decomposition & Exact `band2DelProb` Cancellation
   (`fullThreeBandKernel_oneStep_siteDel_upper_exact`, `fullThreeBandKernel_oneStep_siteDel_lower_exact`)**:
   Proves BOTH upper and lower conditional one-step deletion bounds for every live open site
   `v ∈ st.openSet ∩ spec.livePts k`, in which the random Band-2 geometric deletion probability
   `band2DelProb spec k st v` cancels IDENTICALLY against `- band2DelProb spec k st v` inside
   `pThinOfState`, leaving the exact deterministic Band-2 ceiling `spec.hLowMax k` plus the Band-1
   state-1 target-rate sum `∑_{l ∈ band1CloseSet} spec.targetRate k l`, Band-3 geometric deletion
   `band3DelProb`, and site regularization `spec.pSub k v`!
4. **Subset Open-Count Conditional Drift & `ruleGloBand1Slack` Elimination**:
   Lifts the per-site deletion bounds to any live subset `A ⊆ spec.livePts k` (`|(ω k).openSet ∩ A|`),
   and proves deterministically that open-site tracking + the `+ 0.01 * certEpsDir` slack in
   `band1TildeLambda` forces `realHitProb ≤ spec.targetRate k l` and `realHitProb < 1` (`ruleGloBand1Slack`).
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Process NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace
open NoThreeInLine.Continuum NoThreeInLine.Geometry

/-! ### 1. Deterministic Elimination of `ruleGloTargetLeOne` on `concretePaperSpecFull` -/

/-- Uniform `O(1 / n)` upper bound on EVERY concrete Band-1 target rate `concreteTargetRate M_dir n R0 j l`
    from `hDirCap` (`certM400_all_directions_pure`). -/
theorem concreteTargetRate_le_of_dirCap {R0 M_dir n : ℕ}
    (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    {j : ℕ} (hj : j ≤ Nat.floor (certMass * (n : ℝ))) (l : PaperBand1LineIdx n R0) :
    concreteTargetRate M_dir n R0 j l ≤
      (2 * certMaxStageRate / ((45 / 100 : ℝ) * certEpsDir)) / (n : ℝ) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  set b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
  have hCapN : band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) l.dirIdx.1 b ≤
      2 - (45 / 100 : ℝ) * certEpsDir :=
    band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize l.dirIdx b
  have hCapJ : band1CumLoadStep M_dir n j l.dir b ≤ 2 - 0.45 * certEpsDir := by
    have hSub : band1CumLoadStep M_dir n j l.dir b ≤
        band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) l.dir b := by
      unfold band1CumLoadStep band1CumLoadStepGen
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
        (fun i _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le)
    have hEq : (45 / 100 : ℝ) * certEpsDir = 0.45 * certEpsDir := by ring
    have hCapN' : band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) l.dir b ≤
        2 - (45 / 100 : ℝ) * certEpsDir := hCapN
    linarith [hCapN', hSub, hEq]
  have hΛNN : 0 ≤ band1CumLoadStep M_dir n j l.dir b :=
    band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
  have hβGe : 0.225 * certEpsDir ≤ band1BetaTotStep M_dir n j l.dir b :=
    betaTotOf_band1ParamOfLoad_ge_of_cap hΛNN hCapJ
  have hβLowPos : (0 : ℝ) < 0.225 * certEpsDir := by positivity
  have hβPos : 0 < band1BetaTotStep M_dir n j l.dir b := lt_of_lt_of_le hβLowPos hβGe
  have hTildeLe : band1TildeLambda M_dir (certStageOfStep n j) l.dir b ≤ certMaxStageRate :=
    band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n j) l.dir b
  have hDiv : band1TildeLambda M_dir (certStageOfStep n j) l.dir b /
      band1BetaTotStep M_dir n j l.dir b ≤
      2 * certMaxStageRate / ((45 / 100 : ℝ) * certEpsDir) := by
    have h1 := (div_le_div_of_nonneg_right hTildeLe hβPos.le).trans
      (div_le_div_of_nonneg_left certMaxStageRate_pos.le hβLowPos hβGe)
    have hEq : certMaxStageRate / (0.225 * certEpsDir) =
        2 * certMaxStageRate / ((45 / 100 : ℝ) * certEpsDir) := by
      field_simp [hEpsPos.ne']; ring
    linarith
  unfold concreteTargetRate concreteTargetRateGen
  change band1BlockTargetRate M_dir n j l.dir b ≤ _
  unfold band1BlockTargetRate band1BlockTargetRateGen
  change band1TildeLambda M_dir (certStageOfStep n j) l.dir b /
    (band1BetaTotStep M_dir n j l.dir b * (n : ℝ)) ≤ _
  rw [← div_div]
  exact div_le_div_of_nonneg_right hDiv hnPos.le

/-- **Deterministic `targetRate ≤ 1` Theorem**: for all sufficiently large `n`
    (already implied by `hnSize` since `10594 * certMaxStageRate ≤ 0.03 * certEpsDir * n`!),
    EVERY concrete Band-1 target rate is `≤ 1` unconditionally! -/
theorem concreteTargetRate_le_one_of_dirCap {R0 M_dir n : ℕ}
    (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    {j : ℕ} (hj : j ≤ Nat.floor (certMass * (n : ℝ))) (l : PaperBand1LineIdx n R0) :
    concreteTargetRate M_dir n R0 j l ≤ 1 := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hBase := concreteTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj l
  refine le_trans hBase ?_
  rw [div_le_one hnPos, div_le_iff₀ (by positivity : (0 : ℝ) < (45 / 100 : ℝ) * certEpsDir)]
  have hPos := certMaxStageRate_pos
  nlinarith

/-- Generic elimination lemma: whenever `spec.targetRate k l ≤ 1` for all `k < N` and all `l`,
    `ruleGloTargetLeOne spec` NEVER triggers, so `prefixStop (orFailureRule (ruleGloTargetLeOne spec) rRest) = prefixStop rRest`! -/
theorem prefixStop_or_ruleGloTargetLeOne_eq {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (hLeOne : ∀ k < N, ∀ l : L_idx, spec.targetRate k l ≤ 1)
    (rRest : FailureRule (FullProcessState n L_idx) N) :
    prefixStop (orFailureRule (ruleGloTargetLeOne spec) rRest) = prefixStop rRest := by
  have hRuleEq : orFailureRule (ruleGloTargetLeOne spec) rRest = rRest := by
    funext k pref
    apply propext
    unfold orFailureRule ruleGloTargetLeOne
    constructor
    · rintro (⟨hk, l, _, hGt⟩ | hR)
      · exact absurd (hLeOne k.1 hk l) (not_le.mpr hGt)
      · exact hR
    · exact Or.inr
  rw [hRuleEq]

/-- **Clean Band-1 ODE All-Occupancy First-Failure Tail WITHOUT `ruleGloTargetLeOne`**:
    Directly on `rPaper = ruleGloOpenLower ∨ ruleGloBand1Slack ∨ rExtra`! -/
theorem concretePaperSpecFull_band1_ode_all_occupancies_tail_noTargetRule
    {n R0 M_dir : ℕ} (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir) (RB2 : ℕ)
    (C0 uMax eta1 : ℝ)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hNPos : 0 < Nat.floor (certMass * (n : ℝ)))
    (rExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {ι : Type*} [Fintype ι]
    (blockIdx : ι → PaperBand1DirIdx R0 × ℤ)
    {a : ℝ} (ha : 0 < a) :
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let rGlo := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
                  (orFailureRule (ruleGloBand1Slack spec) rExtra)
    let I := prefixStop rGlo
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let mMax : ℝ := ((4 * R0 + 1 : ℕ) : ℝ) * (n : ℝ)
    let c : ℝ := (45 / 100 : ℝ) * certEpsDir
    let L : ℝ := certMaxStageRate
    let Q : ℝ := (2 * L / c) / (n : ℝ)
    let V : ℝ := (N : ℝ) * mMax * Q
    let E_eul : ℝ := mMax * (N : ℝ) * (2 * (L / (n : ℝ)) ^ 2 / c)
    let err : ℝ := (2 * a + E_eul) * Real.exp ((N : ℝ) * (2 * Q))
    μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
        let blk := paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2
        let m : ℝ := (blk.card : ℝ)
        let Λk := band1CumLoadStep M_dir n k (blockIdx r).1.1 (blockIdx r).2
        let uk := band1ParamOfLoad Λk
        2 * err < |band1BlockZeroCount blk k ω - m * beta0Of uk| ∨
        2 * err < |band1BlockOpenCount blk k ω - m * betaTotOf uk| ∨
        2 * err < |band1BlockOneCount blk k ω - m * beta1Of uk|) ≤
      4 * (Fintype.card ι : ℝ) * Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) := by
  intro N spec rGlo I μ mMax c L Q V E_eul err
  have hLeOne : ∀ k < N, ∀ l : PaperBand1LineIdx n R0, spec.targetRate k l ≤ 1 := fun k hk l =>
    concreteTargetRate_le_one_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hk.le l
  have hStopEq :
      prefixStop (orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
        (orFailureRule (ruleGloBand1Slack spec) (orFailureRule (ruleGloTargetLeOne spec) rExtra))) = I := by
    have hInner := prefixStop_or_ruleGloTargetLeOne_eq spec hLeOne rExtra
    funext ω
    dsimp only [I, rGlo]
    rw [prefixStop_orFailureRule, prefixStop_orFailureRule,
        congrFun hInner ω, ← prefixStop_orFailureRule, ← prefixStop_orFailureRule]
  have hMain := concretePaperSpecFull_band1_ode_all_occupancies_tail_of_dirCap
    hn hM hDiv80k RB2 C0 uMax eta1 hDirCap hMSize hnSize hNPos rExtra blockIdx ha
  dsimp only at hMain
  change (μ.probOf fun ω => ∃ r, ∃ k ≤ N, k ≤ I ω ∧ _) ≤ _
  rw [← hStopEq]
  exact hMain

/-! ### 2. Support-Level Band-1 Line-State Invariant on `fullThreeBandKernel` -/

/-- Exact Band-1 consistency invariant maintained along every positive-probability path of
    `fullThreeBandKernel spec`:
    1. Every closed Band-1 line (`lineState l = 2`) is completely disjoint from `openSet`;
    2. Every Band-1 line containing a placed point has `lineState l ≥ 1`. -/
def FullBand1Invariant {n : ℕ} {C L_idx : Type*} (spec : ThreeBandSpec n C L_idx)
    (st : FullProcessState n L_idx) : Prop :=
  (∀ l : L_idx, st.lineState l = 2 → Disjoint st.openSet (spec.linePts l)) ∧
  (∀ l : L_idx, ∀ p ∈ st.placed, p ∈ spec.linePts l → 1 ≤ (st.lineState l).1)

lemma initFullState_fullBand1Invariant {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) :
    FullBand1Invariant spec (initFullState n L_idx) := by
  refine ⟨fun l h2 => ?_, fun l p hp => absurd hp (Finset.notMem_empty p)⟩
  change (0 : Fin 3) = 2 at h2
  cases h2

lemma stepFromCoins_lineState_mono {n : ℕ} {L_idx : Type*} [Fintype L_idx]
    (linePts : L_idx → Finset (Fin n × Fin n)) (st : FullProcessState n L_idx)
    (w : Fin n × Fin n) (virtCoins : L_idx → Bool) (thinCoins : (Fin n × Fin n) → Bool)
    (l : L_idx) :
    (st.lineState l).1 ≤ ((stepFromCoins linePts st w virtCoins thinCoins).lineState l).1 := by
  have hBump : ∀ s : Fin 3, s.1 ≤ (bumpLineState s).1 := fun s => by
    unfold bumpLineState; split_ifs with h <;> simp only <;> omega
  unfold stepFromCoins; dsimp only
  split_ifs with h1 h2 h3
  · exact le_trans (hBump _) (hBump _)
  · exact hBump _
  · exact hBump _
  · exact le_rfl

theorem stepFromCoins_preserves_fullBand1Invariant {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx)
    (hInv : FullBand1Invariant spec st) (w : Fin n × Fin n)
    (virtCoins : L_idx → Bool) (thinCoins : (Fin n × Fin n) → Bool) :
    FullBand1Invariant spec (stepFromCoins spec.linePts st w virtCoins thinCoins) := by
  set next := stepFromCoins spec.linePts st w virtCoins thinCoins
  refine ⟨?_, ?_⟩
  · intro l hNext2
    rw [Finset.disjoint_left]
    intro v hvOpen hvLine
    have hvSurv : v ∈ st.openSet \
        (geometricBlocked st.placed w ∪
          ((Finset.univ : Finset L_idx).biUnion fun l' =>
            if w ∈ spec.linePts l' ∧ st.lineState l' = 1 then spec.linePts l' else ∅) ∪
          ((Finset.univ : Finset L_idx).biUnion fun l' =>
            if ((st.lineState l').1 < 2 ∧ w ∉ spec.linePts l' ∧ virtCoins l' = true) ∧
                next.lineState l' = 2 then spec.linePts l' else ∅)) :=
      (Finset.mem_filter.mp hvOpen).1
    rw [Finset.mem_sdiff] at hvSurv
    rcases (by have := (st.lineState l).2; omega :
        (st.lineState l).1 = 0 ∨ (st.lineState l).1 = 1 ∨ (st.lineState l).1 = 2) with hV0 | hV1 | hV2
    · have hSt : st.lineState l = 0 := Fin.ext hV0
      have hNextLe1 : (next.lineState l).1 ≤ 1 := by
        dsimp only [next]; unfold stepFromCoins; dsimp only
        rw [hSt]
        by_cases hw : w ∈ spec.linePts l
        · simp [hw]
        · by_cases hv : virtCoins l = true <;> simp [hw, hv]
      have hVal2 : (next.lineState l).1 = 2 := congrArg Fin.val hNext2
      omega
    · have hSt : st.lineState l = 1 := Fin.ext hV1
      by_cases hw : w ∈ spec.linePts l
      · apply hvSurv.2
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, ?_⟩
        simp [hw, hSt, hvLine]
      · have hvTrue : virtCoins l = true := by
          by_contra hFalse
          have hNextEq1 : next.lineState l = 1 := by
            dsimp only [next]; unfold stepFromCoins; dsimp only
            simp [hw, hFalse, hSt]
          rw [hNextEq1] at hNext2
          cases hNext2
        apply hvSurv.2
        apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, ?_⟩
        have hOpen : (st.lineState l).1 < 2 := by rw [hSt]; decide
        simp [hOpen, hw, hvTrue, hNext2, hvLine]
    · have hSt : st.lineState l = 2 := Fin.ext hV2
      exact Finset.disjoint_left.mp (hInv.1 l hSt) hvSurv.1 hvLine
  · intro l p hp hpLine
    have hpMem : p = w ∨ p ∈ st.placed := Finset.mem_insert.mp hp
    rcases hpMem with rfl | hpOld
    · dsimp only [next]; unfold stepFromCoins; dsimp only
      have hNotV : ¬ ((st.lineState l).1 < 2 ∧ p ∉ spec.linePts l ∧ virtCoins l = true) :=
        fun h => h.2.1 hpLine
      rw [ite_eq_right_iff.mpr fun h => absurd h hNotV, ite_eq_left_iff.mpr fun h => absurd hpLine h]
      unfold bumpLineState; split_ifs with h <;> simp only <;> omega
    · exact le_trans (hInv.2 l p hpOld hpLine)
        (stepFromCoins_lineState_mono spec.linePts st w virtCoins thinCoins l)

theorem fullThreeBandTrans_preserves_fullBand1Invariant {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st next : FullProcessState n L_idx)
    (hInv : FullBand1Invariant spec st) (hPos : 0 < fullThreeBandTrans spec k st next) :
    FullBand1Invariant spec next := by
  unfold fullThreeBandTrans at hPos
  cases hAb : st.aborted
  · rw [hAb] at hPos
    simp only [Bool.false_eq_true, ↓reduceIte] at hPos
    obtain ⟨c, hc, hcPos⟩ : ∃ c ∈ spec.A_cur k, 0 < spec.pCell k c * (
        let Vc := st.openSet ∩ spec.cellPts c
        if Vc.card = 0 then
          if next = { st with aborted := true } then (1 : ℝ) else 0
        else
          (1 / (Vc.card : ℝ)) *
            ∑ w ∈ Vc,
              ∑ virtCoins : L_idx → Bool,
                bernWeight (pVirtOfState spec k st) virtCoins *
                  ∑ thinCoins : (Fin n × Fin n) → Bool,
                    bernWeight (pThinOfState spec k st) thinCoins *
                      (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then 1 else 0)) := by
      by_contra hAll; push Not at hAll
      have hZ : _ ≤ (0 : ℝ) := (Finset.sum_le_sum hAll).trans_eq Finset.sum_const_zero
      exact absurd hPos (not_lt_of_ge hZ)
    dsimp only at hcPos
    by_cases h0 : (st.openSet ∩ spec.cellPts c).card = 0
    · simp only [h0, ↓reduceIte] at hcPos
      have hEq : next = { st with aborted := true } := by
        by_contra hne; simp only [hne, ↓reduceIte, mul_zero] at hcPos; exact lt_irrefl 0 hcPos
      subst hEq; exact hInv
    · simp only [h0, ↓reduceIte] at hcPos
      obtain ⟨w, _, hwPos⟩ : ∃ w ∈ st.openSet ∩ spec.cellPts c,
          0 < ∑ virtCoins : L_idx → Bool,
                bernWeight (pVirtOfState spec k st) virtCoins *
                  ∑ thinCoins : (Fin n × Fin n) → Bool,
                    bernWeight (pThinOfState spec k st) thinCoins *
                      (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then (1 : ℝ) else 0) := by
        by_contra hAll; push Not at hAll
        have hZ : _ ≤ (0 : ℝ) := (Finset.sum_le_sum hAll).trans_eq Finset.sum_const_zero
        have hFac : 0 ≤ spec.pCell k c * (1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) :=
          mul_nonneg (spec.hp0 k c hc) (by positivity)
        rw [← mul_assoc] at hcPos
        exact absurd hcPos (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hFac hZ))
      obtain ⟨virt, _, hvPos⟩ : ∃ virt ∈ (Finset.univ : Finset (L_idx → Bool)),
          0 < bernWeight (pVirtOfState spec k st) virt *
                ∑ thinCoins : (Fin n × Fin n) → Bool,
                  bernWeight (pThinOfState spec k st) thinCoins *
                    (if next = stepFromCoins spec.linePts st w virt thinCoins then (1 : ℝ) else 0) := by
        by_contra hAll; push Not at hAll
        have hZ : _ ≤ (0 : ℝ) := (Finset.sum_le_sum hAll).trans_eq Finset.sum_const_zero
        exact absurd hwPos (not_lt_of_ge hZ)
      obtain ⟨thin, _, htPos⟩ : ∃ thin ∈ (Finset.univ : Finset ((Fin n × Fin n) → Bool)),
          0 < bernWeight (pThinOfState spec k st) thin *
                (if next = stepFromCoins spec.linePts st w virt thin then (1 : ℝ) else 0) := by
        by_contra hAll; push Not at hAll
        have hZ : _ ≤ (0 : ℝ) := (Finset.sum_le_sum hAll).trans_eq Finset.sum_const_zero
        have hvNN := bernWeight_nonneg
          (fun l => (pVirtOfState_bounds spec k st l).1)
          (fun l => (pVirtOfState_bounds spec k st l).2) virt
        exact absurd hvPos (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hvNN hZ))
      have hNextEq : next = stepFromCoins spec.linePts st w virt thin := by
        by_contra hne; simp only [hne, ↓reduceIte, mul_zero] at htPos; exact lt_irrefl 0 htPos
      subst hNextEq
      exact stepFromCoins_preserves_fullBand1Invariant spec st hInv w virt thin
  · rw [hAb] at hPos
    simp only [↓reduceIte] at hPos
    have hEq : next = st := by
      by_contra hne; simp only [hne, ↓reduceIte] at hPos; exact lt_irrefl 0 hPos
    subst hEq; exact hInv

/-- Along EVERY positive-probability trajectory of `markovPathSpace (fullThreeBandKernel spec)`,
    `FullBand1Invariant spec (ω j)` holds at every step `j ≤ N`! -/
theorem fullThreeBandKernel_fullBand1Invariant_of_prob_pos {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω) :
    ∀ (j : ℕ) (hj : j ≤ N), FullBand1Invariant spec (ω ⟨j, Nat.lt_succ_of_le hj⟩) := by
  have hInit : ω 0 = initFullState n L_idx := by
    by_contra hne
    have h0 : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω = 0 := by
      change pathWeight (fullThreeBandKernel spec) (initFullState n L_idx) N ω = 0
      unfold pathWeight; rw [ite_eq_right_iff.mpr fun h => absurd h hne, zero_mul]
    linarith
  have hStepPos : ∀ k : Fin N, 0 < fullThreeBandTrans spec k.1 (ω k.castSucc) (ω k.succ) := by
    intro k; by_contra hle
    have h0 : (fullThreeBandKernel spec).trans k.1 (ω k.castSucc) (ω k.succ) = 0 :=
      le_antisymm (not_lt.mp hle) ((fullThreeBandKernel spec).nonneg k.1 _ _)
    have hProd0 : ∏ j : Fin N, (fullThreeBandKernel spec).trans j.1 (ω j.castSucc) (ω j.succ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) h0
    have hw0 : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω = 0 := by
      change pathWeight (fullThreeBandKernel spec) (initFullState n L_idx) N ω = 0
      unfold pathWeight; rw [hProd0, mul_zero]
    linarith
  intro j
  induction j with
  | zero =>
    intro _
    have h0 : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := rfl
    rw [h0, hInit]
    exact initFullState_fullBand1Invariant spec
  | succ m ih =>
    intro hm
    have hmLt : m < N := Nat.lt_of_succ_le hm
    exact fullThreeBandTrans_preserves_fullBand1Invariant spec m _ _ (ih hmLt.le) (hStepPos ⟨m, hmLt⟩)

/-! ### 3. Exact One-Step Site-Deletion Decomposition & Exact `band2DelProb` Cancellation -/

/-- State-1 Band-1 lines passing through site `v` (each closes and deletes `v` on the next hit). -/
noncomputable def band1CloseSet {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx) (v : Fin n × Fin n) :
    Finset L_idx :=
  Finset.univ.filter fun l => st.lineState l = 1 ∧ v ∈ spec.linePts l

/-- Exact Band-2 geometric killer set for site `v` (matches `band2DelProb` verbatim). -/
noncomputable def band2KillerSet {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx) (v : Fin n × Fin n) :
    Finset (Fin n × Fin n) :=
  st.openSet.filter fun w => ∃ p ∈ st.placed, spec.isBand2Triple p w v

/-- Exact residual (Band-3 + self-hit) geometric killer set for site `v`, disjoint from BOTH
    `band2KillerSet` AND every state-1 Band-1 line `l ∈ band1CloseSet`! -/
noncomputable def band3KillerSet {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx) (v : Fin n × Fin n) :
    Finset (Fin n × Fin n) :=
  st.openSet.filter fun w =>
    v ∈ geometricBlocked st.placed w ∧
    w ∉ band2KillerSet spec st v ∧
    ∀ l ∈ band1CloseSet spec st v, w ∉ spec.linePts l

/-- Exact Band-3 (+ self-hit) one-step deletion probability `h_k^{Band3}(v)`. -/
noncomputable def band3DelProb {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx) (v : Fin n × Fin n) : ℝ :=
  realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
    (band3KillerSet spec st v)

/-- Exact Step (1)–(3) pre-thinning deletion probability of site `v` under `(c, w, virtCoins)`. -/
noncomputable def step3DelProb {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx) (v : Fin n × Fin n) : ℝ :=
  ∑ c ∈ spec.A_cur k,
    spec.pCell k c *
      ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ w ∈ st.openSet ∩ spec.cellPts c,
          ∑ virtCoins : L_idx → Bool,
            bernWeight (pVirtOfState spec k st) virtCoins *
              (if ¬ survAfterStep3 spec.linePts st w virtCoins v then (1 : ℝ) else 0))

lemma step3DelProb_bounds {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx) (v : Fin n × Fin n)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0) :
    0 ≤ step3DelProb spec k st v ∧ step3DelProb spec k st v ≤ 1 := by
  unfold step3DelProb
  constructor
  · refine Finset.sum_nonneg fun c hc => mul_nonneg (spec.hp0 k c hc) ?_
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun virt _ => ?_)
    have hvNN := bernWeight_nonneg (fun l => (pVirtOfState_bounds spec k st l).1)
      (fun l => (pVirtOfState_bounds spec k st l).2) virt
    split_ifs <;> positivity
  · calc ∑ c ∈ spec.A_cur k, spec.pCell k c *
            ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ w ∈ st.openSet ∩ spec.cellPts c,
                ∑ virtCoins : L_idx → Bool,
                  bernWeight (pVirtOfState spec k st) virtCoins *
                    (if ¬ survAfterStep3 spec.linePts st w virtCoins v then (1 : ℝ) else 0))
        ≤ ∑ c ∈ spec.A_cur k, spec.pCell k c * 1 := by
          refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ?_ (spec.hp0 k c hc)
          have hPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c).card : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hNonempty c hc))
          calc (1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
                  ∑ w ∈ st.openSet ∩ spec.cellPts c,
                    ∑ virtCoins : L_idx → Bool,
                      bernWeight (pVirtOfState spec k st) virtCoins *
                        (if ¬ survAfterStep3 spec.linePts st w virtCoins v then (1 : ℝ) else 0)
              ≤ (1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
                  ∑ _w ∈ st.openSet ∩ spec.cellPts c, (1 : ℝ) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
                calc ∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
                        (if ¬ survAfterStep3 spec.linePts st w virt v then (1 : ℝ) else 0)
                    ≤ ∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt := by
                      refine Finset.sum_le_sum fun virt _ => ?_
                      have hvNN := bernWeight_nonneg (fun l => (pVirtOfState_bounds spec k st l).1)
                        (fun l => (pVirtOfState_bounds spec k st l).2) virt
                      split_ifs <;> linarith
                  _ = 1 := sum_bernWeight _
            _ = 1 := by simp [hPos.ne']
      _ = 1 := by simp [spec.hpSum k]

/-- **Exact One-Step Deletion Formula on `markovPathSpace (fullThreeBandKernel spec)`**:
    `ℙ(v ∉ openSet_{k+1} | ℱ_k) = step3DelProb + pThinOfState - pThinOfState * step3DelProb`! -/
theorem fullThreeBandKernel_oneStep_siteDel_eq {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N) (v : Fin n × Fin n)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0) :
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
        (pathFiltration (FullProcessState n L_idx) N) k
        (fun ω' => if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0) ω =
      step3DelProb spec k st v + pThinOfState spec k st v -
        pThinOfState spec k st v * step3DelProb spec k st v := by
  intro st
  set μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
  set ℱ := pathFiltration (FullProcessState n L_idx) N
  have hCompl : μ.condExp ℱ k (fun ω' => if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0) ω =
      1 - μ.condExp ℱ k (fun ω' => if v ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0) ω := by
    have hFib' : μ.fiberProb ℱ k ω ≠ 0 := hFiber
    unfold FinProbSpace.condExp
    rw [ite_eq_right_iff.mpr fun h => absurd h hFib', ite_eq_right_iff.mpr fun h => absurd h hFib']
    rw [eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib]
    have hNum : (∑ ω' : Fin (N + 1) → FullProcessState n L_idx,
        ((if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' * (if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0) else 0) +
         (if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' * (if v ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0) else 0))) =
        μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      refine Finset.sum_congr rfl fun ω' _ => ?_
      by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
      · by_cases hM : v ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet <;> simp [hH, hM]
      · simp [hH]
    rw [hNum, div_self hFib']
  have hSurv3Add :
      (∑ c ∈ spec.A_cur k, spec.pCell k c *
        ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c,
            ∑ virtCoins : L_idx → Bool,
              bernWeight (pVirtOfState spec k st) virtCoins *
                (if survAfterStep3 spec.linePts st w virtCoins v then (1 : ℝ) else 0))) =
      1 - step3DelProb spec k st v := by
    have hSum1 :
        (∑ c ∈ spec.A_cur k, spec.pCell k c *
          ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
            ∑ w ∈ st.openSet ∩ spec.cellPts c,
              ∑ virtCoins : L_idx → Bool,
                bernWeight (pVirtOfState spec k st) virtCoins *
                  (if survAfterStep3 spec.linePts st w virtCoins v then (1 : ℝ) else 0))) +
        step3DelProb spec k st v = 1 := by
      unfold step3DelProb
      rw [← Finset.sum_add_distrib]
      trans (∑ c ∈ spec.A_cur k, spec.pCell k c)
      · refine Finset.sum_congr rfl fun c hc => ?_
        have hPos : ((st.openSet ∩ spec.cellPts c).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (hNonempty c hc)
        rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib]
        have hW1 : (∑ w ∈ st.openSet ∩ spec.cellPts c,
            ((∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
                (if survAfterStep3 spec.linePts st w virt v then (1 : ℝ) else 0)) +
             (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
                (if ¬ survAfterStep3 spec.linePts st w virt v then (1 : ℝ) else 0)))) =
            ((st.openSet ∩ spec.cellPts c).card : ℝ) := by
          trans (∑ _w ∈ st.openSet ∩ spec.cellPts c, (1 : ℝ))
          · refine Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.sum_add_distrib]
            trans (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt)
            · refine Finset.sum_congr rfl fun virt _ => ?_
              by_cases h : survAfterStep3 spec.linePts st w virt v <;> simp [h]
            · exact sum_bernWeight _
          · simp
        rw [hW1]; field_simp [hPos]
      · exact spec.hpSum k
    linarith
  rw [hCompl, fullThreeBandKernel_oneStep_siteSurv_prob spec hk v ω hFiber hNotAb hNonempty, hSurv3Add]
  ring

/-- Exact pointwise characterization of Step (1)–(3) deletion for an open site `v ∈ st.openSet`
    and chosen placement `w ∈ st.openSet` whenever `spec.isBand2Triple` implies `Collinear`! -/
theorem not_survAfterStep3_iff {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx)
    (hB2Col : ∀ p w v, spec.isBand2Triple p w v → Collinear (toZ p) (toZ w) (toZ v))
    {v w : Fin n × Fin n} (hv : v ∈ st.openSet) (hw : w ∈ st.openSet)
    (virtCoins : L_idx → Bool) :
    ¬ survAfterStep3 spec.linePts st w virtCoins v ↔
      w ∈ band2KillerSet spec st v ∨
      w ∈ band3KillerSet spec st v ∨
      ∃ l ∈ band1CloseSet spec st v, w ∈ spec.linePts l ∨ virtCoins l = true := by
  unfold survAfterStep3
  dsimp only
  rw [Finset.mem_sdiff]
  have hNotIff : ¬ (v ∈ st.openSet ∧ v ∉ geometricBlocked st.placed w ∪
      ((Finset.univ : Finset L_idx).biUnion fun l =>
        if w ∈ spec.linePts l ∧ st.lineState l = 1 then spec.linePts l else ∅) ∪
      ((Finset.univ : Finset L_idx).biUnion fun l =>
        if ((st.lineState l).1 < 2 ∧ w ∉ spec.linePts l ∧ virtCoins l = true) ∧
            (if (st.lineState l).1 < 2 ∧ w ∉ spec.linePts l ∧ virtCoins l = true then
              bumpLineState (if w ∈ spec.linePts l then bumpLineState (st.lineState l) else st.lineState l)
             else if w ∈ spec.linePts l then bumpLineState (st.lineState l) else st.lineState l) = 2
        then spec.linePts l else ∅)) ↔
      v ∈ geometricBlocked st.placed w ∨
      (∃ l : L_idx, w ∈ spec.linePts l ∧ st.lineState l = 1 ∧ v ∈ spec.linePts l) ∨
      (∃ l : L_idx, st.lineState l = 1 ∧ w ∉ spec.linePts l ∧ virtCoins l = true ∧ v ∈ spec.linePts l) := by
    simp only [hv, true_and, not_not, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ]
    constructor
    · rintro ((hG | ⟨l, hl⟩) | ⟨l, hl⟩)
      · exact Or.inl hG
      · by_cases hC : w ∈ spec.linePts l ∧ st.lineState l = 1
        · rw [ite_eq_left_iff.mpr fun h => absurd hC h] at hl
          exact Or.inr (Or.inl ⟨l, hC.1, hC.2, hl⟩)
        · rw [ite_eq_right_iff.mpr fun h => absurd h hC] at hl
          exact absurd hl (Finset.notMem_empty v)
      · by_cases hV : (st.lineState l).1 < 2 ∧ w ∉ spec.linePts l ∧ virtCoins l = true
        · rw [ite_eq_left_iff.mpr fun h => absurd hV h,
              ite_eq_right_iff.mpr fun h => absurd h hV.2.1] at hl
          by_cases hEq2 : bumpLineState (st.lineState l) = 2
          · rw [ite_eq_left_iff.mpr fun h => absurd ⟨hV, hEq2⟩ h] at hl
            have hSt1 : st.lineState l = 1 := by
              have hLt := hV.1
              apply Fin.ext
              by_contra hne
              have h0 : st.lineState l = 0 := Fin.ext (by omega)
              rw [h0] at hEq2; simp at hEq2
            exact Or.inr (Or.inr ⟨l, hSt1, hV.2.1, hV.2.2, hl⟩)
          · rw [ite_eq_right_iff.mpr fun h => absurd h.2 hEq2] at hl
            exact absurd hl (Finset.notMem_empty v)
        · rw [ite_eq_right_iff.mpr fun h => absurd h.1 hV] at hl
          exact absurd hl (Finset.notMem_empty v)
    · rintro (hG | ⟨l, hwL, hSt1, hvL⟩ | ⟨l, hSt1, hwNot, hVirt, hvL⟩)
      · exact Or.inl (Or.inl hG)
      · exact Or.inl (Or.inr ⟨l, by simp [hwL, hSt1, hvL]⟩)
      · refine Or.inr ⟨l, ?_⟩
        simp [hwNot, hVirt, hSt1, hvL]
  rw [hNotIff]
  constructor
  · rintro (hG | ⟨l, hwL, hSt1, hvL⟩ | ⟨l, hSt1, _, hVirt, hvL⟩)
    · by_cases hB2 : w ∈ band2KillerSet spec st v
      · exact Or.inl hB2
      · by_cases hB1 : ∃ l ∈ band1CloseSet spec st v, w ∈ spec.linePts l
        · rcases hB1 with ⟨l, hl, hwL⟩
          exact Or.inr (Or.inr ⟨l, hl, Or.inl hwL⟩)
        · push Not at hB1
          exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hw, hG, hB2, hB1⟩))
    · exact Or.inr (Or.inr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hSt1, hvL⟩, Or.inl hwL⟩)
    · exact Or.inr (Or.inr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hSt1, hvL⟩, Or.inr hVirt⟩)
  · rintro (hB2 | hB3 | ⟨l, hl, hwL | hVirt⟩)
    · obtain ⟨_, p, hp, hTri⟩ := Finset.mem_filter.mp hB2
      exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr ⟨p, hp, hB2Col p w v hTri⟩⟩)
    · exact Or.inl (Finset.mem_filter.mp hB3).2.1
    · have hlM := (Finset.mem_filter.mp hl).2
      exact Or.inr (Or.inl ⟨l, hwL, hlM.1, hlM.2⟩)
    · have hlM := (Finset.mem_filter.mp hl).2
      by_cases hwL : w ∈ spec.linePts l
      · exact Or.inr (Or.inl ⟨l, hwL, hlM.1, hlM.2⟩)
      · exact Or.inr (Or.inr ⟨l, hlM.1, hwL, hVirt, hlM.2⟩)

private lemma cellAvg_const_indicator {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (E : Finset (Fin n × Fin n)) :
    (∑ c ∈ spec.A_cur k,
      spec.pCell k c *
        ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c,
            ∑ virt : L_idx → Bool,
              bernWeight (pVirtOfState spec k st) virt * (if w ∈ E then (1 : ℝ) else 0))) =
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) E := by
  unfold realHitProb
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [ite_eq_right_iff.mpr fun h => absurd h (hNonempty c hc)]
  apply congrArg (spec.pCell k c * ·)
  have hInner : ∀ w ∈ st.openSet ∩ spec.cellPts c,
      (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt * (if w ∈ E then (1 : ℝ) else 0)) =
      if w ∈ E then (1 : ℝ) else 0 := fun w _ => by
    rw [← Finset.sum_mul, sum_bernWeight, one_mul]
  rw [Finset.sum_congr rfl hInner]
  have hCard : (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ E then (1 : ℝ) else 0) =
      ((E ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    apply congrArg (fun s : Finset (Fin n × Fin n) => (s.card : ℝ)); ext w; simp [and_comm]
  rw [hCard, one_div, inv_mul_eq_div]

private lemma cellAvg_band1_hit {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (l : L_idx) :
    let hReal := realHitProb (spec.A_cur k) (spec.pCell k)
      (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l)
    (∑ c ∈ spec.A_cur k,
      spec.pCell k c *
        ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c,
            ∑ virt : L_idx → Bool,
              bernWeight (pVirtOfState spec k st) virt *
                (if w ∈ spec.linePts l ∨ virt l = true then (1 : ℝ) else 0))) =
      hReal + (1 - hReal) * pVirtOfState spec k st l := by
  intro hReal
  have hVirt : ∀ w : Fin n × Fin n,
      (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
        (if w ∈ spec.linePts l ∨ virt l = true then (1 : ℝ) else 0)) =
      if w ∈ spec.linePts l then (1 : ℝ) else pVirtOfState spec k st l := fun w => by
    by_cases hw : w ∈ spec.linePts l
    · simp only [hw, true_or, ↓reduceIte, mul_one]; exact sum_bernWeight _
    · simp only [hw, false_or, ↓reduceIte]; exact sum_bernWeight_ite_true (pVirtOfState spec k st) l
  simp_rw [hVirt]
  have hSplit : ∀ c ∈ spec.A_cur k,
      spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ spec.linePts l then (1 : ℝ) else pVirtOfState spec k st l) =
      spec.pCell k c * (((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) /
        ((st.openSet ∩ spec.cellPts c).card : ℝ)) +
      (spec.pCell k c - spec.pCell k c * (((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) /
        ((st.openSet ∩ spec.cellPts c).card : ℝ))) * pVirtOfState spec k st l := by
    intro c hc
    have hPos : ((st.openSet ∩ spec.cellPts c).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hNonempty c hc)
    have hSumW : (∑ w ∈ st.openSet ∩ spec.cellPts c,
        if w ∈ spec.linePts l then (1 : ℝ) else pVirtOfState spec k st l) =
        ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) +
        (((st.openSet ∩ spec.cellPts c).card : ℝ) -
          ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ)) * pVirtOfState spec k st l := by
      have hIte : ∀ w : Fin n × Fin n,
          (if w ∈ spec.linePts l then (1 : ℝ) else pVirtOfState spec k st l) =
          (if w ∈ spec.linePts l then (1 : ℝ) else 0) +
          (if w ∉ spec.linePts l then (1 : ℝ) else 0) * pVirtOfState spec k st l := fun w => by
        by_cases hw : w ∈ spec.linePts l <;> simp [hw]
      simp_rw [hIte]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have hIn : (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ spec.linePts l then (1 : ℝ) else 0) =
          ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        apply congrArg (fun s : Finset (Fin n × Fin n) => (s.card : ℝ)); ext w; simp [and_comm]
      have hOut : (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∉ spec.linePts l then (1 : ℝ) else 0) =
          ((st.openSet ∩ spec.cellPts c).card : ℝ) -
          ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := by
        have hTot : (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ spec.linePts l then (1 : ℝ) else 0) +
            (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∉ spec.linePts l then (1 : ℝ) else 0) =
            ((st.openSet ∩ spec.cellPts c).card : ℝ) := by
          rw [← Finset.sum_add_distrib]
          trans (∑ _w ∈ st.openSet ∩ spec.cellPts c, (1 : ℝ))
          · refine Finset.sum_congr rfl fun w _ => by by_cases hw : w ∈ spec.linePts l <;> simp [hw]
          · simp
        linarith
      rw [hIn, hOut]
    rw [hSumW]; field_simp [hPos]
  rw [Finset.sum_congr rfl hSplit, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      spec.hpSum k]
  have hRealEq : (∑ c ∈ spec.A_cur k, spec.pCell k c *
      (((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) /
        ((st.openSet ∩ spec.cellPts c).card : ℝ))) = hReal := by
    unfold hReal realHitProb
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [ite_eq_right_iff.mpr fun h => absurd h (hNonempty c hc)]
  rw [hRealEq]

/-- **Exact Step (1)–(3) Union Upper Bound**:
    `step3DelProb spec k st v ≤ (∑ l ∈ band1CloseSet, spec.targetRate k l) + band2DelProb + band3DelProb`! -/
theorem step3DelProb_le_band1_add_band2_add_band3 {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx) (v : Fin n × Fin n)
    (hv : v ∈ st.openSet)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (hB2Col : ∀ p w v, spec.isBand2Triple p w v → Collinear (toZ p) (toZ w) (toZ v))
    (hSlack : ∀ l ∈ band1CloseSet spec st v,
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) < 1) :
    step3DelProb spec k st v ≤
      (∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) +
      band2DelProb spec k st v +
      band3DelProb spec k st v := by
  have hPt : ∀ w ∈ st.openSet, ∀ virt : L_idx → Bool,
      (if ¬ survAfterStep3 spec.linePts st w virt v then (1 : ℝ) else 0) ≤
        (if w ∈ band2KillerSet spec st v then (1 : ℝ) else 0) +
        (if w ∈ band3KillerSet spec st v then (1 : ℝ) else 0) +
        ∑ l ∈ band1CloseSet spec st v, (if w ∈ spec.linePts l ∨ virt l = true then (1 : ℝ) else 0) := by
    intro w hw virt
    have hNonnegB2 : (0 : ℝ) ≤ if w ∈ band2KillerSet spec st v then 1 else 0 := by split_ifs <;> norm_num
    have hNonnegB3 : (0 : ℝ) ≤ if w ∈ band3KillerSet spec st v then 1 else 0 := by split_ifs <;> norm_num
    have hNonnegB1 : (0 : ℝ) ≤ ∑ l ∈ band1CloseSet spec st v,
        if w ∈ spec.linePts l ∨ virt l = true then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun l _ => by split_ifs <;> norm_num
    by_cases hDel : ¬ survAfterStep3 spec.linePts st w virt v
    · rw [ite_eq_left_iff.mpr fun h => absurd hDel h]
      rcases (not_survAfterStep3_iff spec st hB2Col hv hw virt).mp hDel with hB2 | hB3 | ⟨l, hl, hL⟩
      · rw [ite_eq_left_iff.mpr fun h => absurd hB2 h]; linarith
      · rw [ite_eq_left_iff.mpr fun h => absurd hB3 h]; linarith
      · have hSingle : (1 : ℝ) ≤ ∑ l' ∈ band1CloseSet spec st v,
            if w ∈ spec.linePts l' ∨ virt l' = true then (1 : ℝ) else 0 := by
          calc (1 : ℝ) = (if w ∈ spec.linePts l ∨ virt l = true then (1 : ℝ) else 0) := by simp [hL]
            _ ≤ ∑ l' ∈ band1CloseSet spec st v,
                  if w ∈ spec.linePts l' ∨ virt l' = true then (1 : ℝ) else 0 :=
                Finset.single_le_sum
                  (f := fun l' => if w ∈ spec.linePts l' ∨ virt l' = true then (1 : ℝ) else 0)
                  (fun l' _ => by split_ifs <;> norm_num) hl
        linarith
    · rw [ite_eq_right_iff.mpr fun h => absurd h hDel]; linarith
  let avg : ((Fin n × Fin n) → (L_idx → Bool) → ℝ) → ℝ := fun F =>
    ∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
      ∑ w ∈ st.openSet ∩ spec.cellPts c, ∑ virt : L_idx → Bool,
        bernWeight (pVirtOfState spec k st) virt * F w virt)
  have hAvgMono : ∀ F G, (∀ w ∈ st.openSet, ∀ virt, F w virt ≤ G w virt) → avg F ≤ avg G := by
    intro F G hFG
    refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun virt _ =>
        mul_le_mul_of_nonneg_left (hFG w (Finset.mem_inter.mp hw).1 virt)
          (bernWeight_nonneg (fun l => (pVirtOfState_bounds spec k st l).1)
            (fun l => (pVirtOfState_bounds spec k st l).2) virt)) (by positivity))
      (spec.hp0 k c hc)
  have hAvgAdd : ∀ F G, avg (fun w v' => F w v' + G w v') = avg F + avg G := fun F G => by
    dsimp only [avg]
    simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  have hAvgSum : ∀ (t : Finset L_idx) (F : L_idx → (Fin n × Fin n) → (L_idx → Bool) → ℝ),
      avg (fun w v' => ∑ x ∈ t, F x w v') = ∑ x ∈ t, avg (F x) := by
    intro t F
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; dsimp only [avg]; simp
    | @insert x s hx ih => simp only [Finset.sum_insert hx]; rw [hAvgAdd, ih]
  have hStep3 := hAvgMono _ _ hPt
  rw [hAvgAdd, hAvgAdd, hAvgSum (band1CloseSet spec st v)] at hStep3
  change step3DelProb spec k st v ≤
      avg (fun w _ => if w ∈ band2KillerSet spec st v then (1 : ℝ) else 0) +
      avg (fun w _ => if w ∈ band3KillerSet spec st v then (1 : ℝ) else 0) +
      ∑ l ∈ band1CloseSet spec st v, avg (fun w virt => if w ∈ spec.linePts l ∨ virt l = true then (1 : ℝ) else 0) at hStep3
  have hB2Eq : avg (fun w _ => if w ∈ band2KillerSet spec st v then (1 : ℝ) else 0) = band2DelProb spec k st v :=
    cellAvg_const_indicator spec k st hNonempty (band2KillerSet spec st v)
  have hB3Eq : avg (fun w _ => if w ∈ band3KillerSet spec st v then (1 : ℝ) else 0) = band3DelProb spec k st v :=
    cellAvg_const_indicator spec k st hNonempty (band3KillerSet spec st v)
  have hB1Sum :
      (∑ l ∈ band1CloseSet spec st v,
        avg (fun w virt => if w ∈ spec.linePts l ∨ virt l = true then (1 : ℝ) else 0)) =
      ∑ l ∈ band1CloseSet spec st v, spec.targetRate k l := by
    refine Finset.sum_congr rfl fun l hl => ?_
    dsimp only [avg]; rw [cellAvg_band1_hit spec k st hNonempty l]
    have hSt1 : st.lineState l = 1 := (Finset.mem_filter.mp hl).2.1
    have hOpen : (st.lineState l).1 < 2 := by rw [hSt1]; decide
    unfold pVirtOfState
    rw [ite_eq_left_iff.mpr fun h => absurd hOpen h]
    have hR0 : 0 ≤ realHitProb (spec.A_cur k) (spec.pCell k)
        (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) :=
      (realHitProb_bounds (spec.A_cur k) (spec.pCell k) _ _ (spec.hp0 k) (spec.hpSum k).le).1
    have hSl := hSlack l hl
    exact band1_virtual_hit_exact hR0 hSl.1 hSl.2.1 hSl.2.2
  rw [hB2Eq, hB3Eq, hB1Sum] at hStep3
  linarith

/-- **EXACT ONE-STEP SITE-DELETION UPPER BOUND WITH IDENTICAL `band2DelProb` CANCELLATION**
    (Definition 4.1(4), Eq. (4.14)–(4.15)):
    Directly on `markovPathSpace (fullThreeBandKernel spec)`, for every live open site
    `v ∈ st.openSet ∩ spec.livePts k`, whenever `band2DelProb ≤ hLowMax`, `0 ≤ pSub`, and
    `hLowMax - band2DelProb + pSub ≤ 1`, the random `band2DelProb` cancels IDENTICALLY, giving:
    `ℙ(v ∉ openSet_{k+1} | ℱ_k) ≤ (∑_{l ∈ band1CloseSet} targetRate k l) + hLowMax k + band3DelProb + pSub k v`! -/
theorem fullThreeBandKernel_oneStep_siteDel_upper_exact {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N) (v : Fin n × Fin n)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (hB2Col : ∀ p w v', spec.isBand2Triple p w v' → Collinear (toZ p) (toZ w) (toZ v'))
    (hvOpen : v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet)
    (hvLive : v ∈ spec.livePts k)
    (hB2Le : band2DelProb spec k (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v ≤ spec.hLowMax k)
    (hPSubNN : 0 ≤ spec.pSub k v)
    (hThinLe1 : spec.hLowMax k - band2DelProb spec k (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v + spec.pSub k v ≤ 1)
    (hSlack : ∀ l ∈ band1CloseSet spec (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v,
      realHitProb (spec.A_cur k) (spec.pCell k)
        (fun c => (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c) (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k)
        (fun c => (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c) (spec.linePts l) < 1) :
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
        (pathFiltration (FullProcessState n L_idx) N) k
        (fun ω' => if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0) ω ≤
      (∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) +
      spec.hLowMax k +
      band3DelProb spec k st v +
      spec.pSub k v := by
  intro st
  rw [fullThreeBandKernel_oneStep_siteDel_eq spec hk v ω hFiber hNotAb hNonempty]
  have hThinEq : pThinOfState spec k st v =
      spec.hLowMax k - band2DelProb spec k st v + spec.pSub k v := by
    unfold pThinOfState
    have hMem : v ∈ st.openSet ∩ spec.livePts k := Finset.mem_inter.mpr ⟨hvOpen, hvLive⟩
    rw [ite_eq_left_iff.mpr fun h => absurd hMem h,
        max_eq_right (sub_nonneg.mpr hB2Le),
        max_eq_right (add_nonneg (sub_nonneg.mpr hB2Le) hPSubNN),
        min_eq_right hThinLe1]
  have hStep3Le := step3DelProb_le_band1_add_band2_add_band3 spec k st v hvOpen hNonempty hB2Col hSlack
  have hStep3NN := (step3DelProb_bounds spec k st v hNonempty).1
  have hThinNN := (pThinOfState_bounds spec k st v).1
  have hProdNN : 0 ≤ pThinOfState spec k st v * step3DelProb spec k st v := mul_nonneg hThinNN hStep3NN
  rw [hThinEq] at hProdNN ⊢
  linarith

/-! ### 3b. Exact Bonferroni Pairwise-Overlap Lower Bound with Identical `band2DelProb` Cancellation -/

private lemma sum_bernWeight_ite_and_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) {i₁ i₂ : ι} (hne : i₁ ≠ i₂) :
    (∑ ω : ι → Bool, bernWeight p ω *
      (if ω i₁ = true ∧ ω i₂ = true then (1 : ℝ) else 0)) = p i₁ * p i₂ := by
  have hTerm : ∀ ω : ι → Bool,
      bernWeight p ω * (if ω i₁ = true ∧ ω i₂ = true then (1 : ℝ) else 0) =
        ∏ i : ι, (if ω i then p i else 1 - p i) *
          (if i = i₁ ∨ i = i₂ then (if ω i = true then (1 : ℝ) else 0) else 1) := by
    intro ω
    unfold bernWeight
    rw [Finset.prod_mul_distrib]
    congr 1
    have hProd : (∏ i : ι, if i = i₁ ∨ i = i₂ then (if ω i = true then (1 : ℝ) else 0) else 1) =
        ∏ i ∈ ({i₁, i₂} : Finset ι), (if ω i = true then (1 : ℝ) else 0) := by
      rw [← Finset.univ_inter ({i₁, i₂} : Finset ι), ← Finset.prod_ite_mem]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [hProd, Finset.prod_pair hne]
    cases ω i₁ <;> cases ω i₂ <;> simp
  simp_rw [hTerm]
  rw [sum_boolFun_prod (fun i b =>
      (if b then p i else 1 - p i) *
        (if i = i₁ ∨ i = i₂ then (if b = true then (1 : ℝ) else 0) else 1))]
  have hFac : ∀ i : ι,
      ((if (true : Bool) then p i else 1 - p i) *
          (if i = i₁ ∨ i = i₂ then (if (true : Bool) = true then (1 : ℝ) else 0) else 1) +
       (if (false : Bool) then p i else 1 - p i) *
          (if i = i₁ ∨ i = i₂ then (if (false : Bool) = true then (1 : ℝ) else 0) else 1)) =
      if i ∈ ({i₁, i₂} : Finset ι) then p i else 1 := fun i => by
    by_cases h : i = i₁ ∨ i = i₂ <;> simp [h]
  rw [Finset.prod_congr rfl fun i _ => hFac i, Finset.prod_ite_mem Finset.univ ({i₁, i₂} : Finset ι),
      Finset.univ_inter, Finset.prod_pair hne]

private lemma bonferroni_indicator_ge {α : Type*} [DecidableEq α] (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (∑ a ∈ s, if P a then (1 : ℝ) else 0) -
      (∑ a ∈ s, ∑ b ∈ s.erase a, if P a ∧ P b then (1 : ℝ) else 0) ≤
    if ∃ a ∈ s, P a then (1 : ℝ) else 0 := by
  set t := s.filter P
  have h1 : (∑ a ∈ s, if P a then (1 : ℝ) else 0) = (t.card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : (∑ a ∈ s, ∑ b ∈ s.erase a, if P a ∧ P b then (1 : ℝ) else 0) =
      (t.card : ℝ) * ((t.card : ℝ) - 1) := by
    have hRewrite : ∀ a ∈ s,
        (∑ b ∈ s.erase a, if P a ∧ P b then (1 : ℝ) else 0) =
        if P a then ((t.card : ℝ) - 1) else 0 := fun a ha => by
      by_cases hPa : P a
      · rw [ite_eq_left_iff.mpr fun h => absurd hPa h]
        have hMemT : a ∈ t := Finset.mem_filter.mpr ⟨ha, hPa⟩
        have hF : (s.erase a).filter P = t.erase a := by
          ext b; simp only [t, Finset.mem_filter, Finset.mem_erase]; tauto
        have hSum : (∑ b ∈ s.erase a, if P a ∧ P b then (1 : ℝ) else 0) =
            (((s.erase a).filter P).card : ℝ) := by
          trans (∑ b ∈ s.erase a, if P b then (1 : ℝ) else 0)
          · refine Finset.sum_congr rfl fun b _ => by simp [hPa]
          · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hSum, hF, Finset.card_erase_of_mem hMemT, Nat.cast_sub (Finset.card_pos.mpr ⟨a, hMemT⟩), Nat.cast_one]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hPa]
        refine Finset.sum_eq_zero fun b _ => by simp [hPa]
    rw [Finset.sum_congr rfl hRewrite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2]
  by_cases hNe : t.Nonempty
  · have hEx : ∃ a ∈ s, P a := by rcases hNe with ⟨a, ha⟩; exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
    rw [ite_eq_left_iff.mpr fun h => absurd hEx h]
    nlinarith [sq_nonneg ((t.card : ℝ) - 1)]
  · have hCard0 : t.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hNe)
    have hNotEx : ¬ ∃ a ∈ s, P a := by
      rintro ⟨a, ha, hPa⟩; exact hNe ⟨a, Finset.mem_filter.mpr ⟨ha, hPa⟩⟩
    rw [ite_eq_right_iff.mpr fun h => absurd h hNotEx, hCard0]; norm_num

private lemma indicator_or3_bonferroni (A B D : Prop) [Decidable A] [Decidable B] [Decidable D]
    {α : Type*} [DecidableEq α] (s : Finset α) (P : α → Prop) [DecidablePred P]
    (hAB : ¬ (A ∧ B)) (hD : D ↔ A ∨ B ∨ ∃ a ∈ s, P a) :
    (if A then (1 : ℝ) else 0) + (if B then (1 : ℝ) else 0) +
      (∑ a ∈ s, if P a then (1 : ℝ) else 0) -
      (∑ a ∈ s, if A ∧ P a then (1 : ℝ) else 0) -
      (∑ a ∈ s, if B ∧ P a then (1 : ℝ) else 0) -
      (∑ a ∈ s, ∑ b ∈ s.erase a, if P a ∧ P b then (1 : ℝ) else 0) ≤
    if D then (1 : ℝ) else 0 := by
  have hS := bonferroni_indicator_ge s P
  have hAP : (if A ∧ ∃ a ∈ s, P a then (1 : ℝ) else 0) ≤ ∑ a ∈ s, if A ∧ P a then (1 : ℝ) else 0 := by
    by_cases h : A ∧ ∃ a ∈ s, P a
    · rcases h with ⟨hA, a, ha, hPa⟩
      rw [ite_eq_left_iff.mpr fun h' => absurd ⟨hA, a, ha, hPa⟩ h']
      calc (1 : ℝ) = (if A ∧ P a then (1 : ℝ) else 0) := by simp [hA, hPa]
        _ ≤ ∑ b ∈ s, if A ∧ P b then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun b => if A ∧ P b then (1 : ℝ) else 0)
              (fun b _ => by split_ifs <;> norm_num) ha
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' h]
      exact Finset.sum_nonneg fun b _ => by split_ifs <;> norm_num
  have hBP : (if B ∧ ∃ a ∈ s, P a then (1 : ℝ) else 0) ≤ ∑ a ∈ s, if B ∧ P a then (1 : ℝ) else 0 := by
    by_cases h : B ∧ ∃ a ∈ s, P a
    · rcases h with ⟨hB, a, ha, hPa⟩
      rw [ite_eq_left_iff.mpr fun h' => absurd ⟨hB, a, ha, hPa⟩ h']
      calc (1 : ℝ) = (if B ∧ P a then (1 : ℝ) else 0) := by simp [hB, hPa]
        _ ≤ ∑ b ∈ s, if B ∧ P b then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun b => if B ∧ P b then (1 : ℝ) else 0)
              (fun b _ => by split_ifs <;> norm_num) ha
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' h]
      exact Finset.sum_nonneg fun b _ => by split_ifs <;> norm_num
  have h3 : (if A then (1 : ℝ) else 0) + (if B then (1 : ℝ) else 0) +
      (if ∃ a ∈ s, P a then (1 : ℝ) else 0) -
      (if A ∧ ∃ a ∈ s, P a then (1 : ℝ) else 0) -
      (if B ∧ ∃ a ∈ s, P a then (1 : ℝ) else 0) ≤
      if D then (1 : ℝ) else 0 := by
    by_cases hA : A <;> by_cases hB : B <;> by_cases hE : ∃ a ∈ s, P a
    · exact absurd ⟨hA, hB⟩ hAB
    · exact absurd ⟨hA, hB⟩ hAB
    · have hDT : D := hD.mpr (Or.inl hA); simp [hA, hB, hE, hDT]
    · have hDT : D := hD.mpr (Or.inl hA); simp [hA, hB, hE, hDT]
    · have hDT : D := hD.mpr (Or.inr (Or.inl hB)); simp [hA, hB, hE, hDT]
    · have hDT : D := hD.mpr (Or.inr (Or.inl hB)); simp [hA, hB, hE, hDT]
    · have hDT : D := hD.mpr (Or.inr (Or.inr hE)); simp [hA, hB, hE, hDT]
    · have hDF : ¬ D := fun hd => by rcases hD.mp hd with h | h | h; exact hA h; exact hB h; exact hE h
      simp [hA, hB, hE, hDF]
  linarith

private lemma cellAvg_set_and_band1_le {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (E : Finset (Fin n × Fin n)) (l : L_idx)
    (hPVLe : pVirtOfState spec k st l ≤ spec.targetRate k l) :
    (∑ c ∈ spec.A_cur k,
      spec.pCell k c *
        ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c,
            ∑ virt : L_idx → Bool,
              bernWeight (pVirtOfState spec k st) virt *
                (if w ∈ E ∧ (w ∈ spec.linePts l ∨ virt l = true) then (1 : ℝ) else 0))) ≤
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (E ∩ spec.linePts l) +
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) E *
        spec.targetRate k l := by
  have hPt : ∀ w : Fin n × Fin n,
      (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
        (if w ∈ E ∧ (w ∈ spec.linePts l ∨ virt l = true) then (1 : ℝ) else 0)) ≤
      (if w ∈ E ∩ spec.linePts l then (1 : ℝ) else 0) +
      (if w ∈ E then (1 : ℝ) else 0) * spec.targetRate k l := fun w => by
    by_cases hwE : w ∈ E
    · by_cases hwL : w ∈ spec.linePts l
      · have hMem : w ∈ E ∩ spec.linePts l := Finset.mem_inter.mpr ⟨hwE, hwL⟩
        simp only [hwE, hwL, hMem, true_and, true_or, ↓reduceIte, mul_one, one_mul]
        rw [sum_bernWeight]
        have hT0 : 0 ≤ spec.targetRate k l := le_trans (pVirtOfState_bounds spec k st l).1 hPVLe
        linarith
      · have hNotMem : w ∉ E ∩ spec.linePts l := fun h => hwL (Finset.mem_inter.mp h).2
        simp only [hwE, hwL, hNotMem, true_and, false_or, ↓reduceIte, zero_add, one_mul]
        rw [sum_bernWeight_ite_true]
        exact hPVLe
    · have hNotMem : w ∉ E ∩ spec.linePts l := fun h => hwE (Finset.mem_inter.mp h).1
      simp [hwE, hNotMem]
  calc _ ≤ ∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
            ∑ w ∈ st.openSet ∩ spec.cellPts c,
              ((if w ∈ E ∩ spec.linePts l then (1 : ℝ) else 0) +
               (if w ∈ E then (1 : ℝ) else 0) * spec.targetRate k l)) := by
          refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hPt w) (by positivity))
            (spec.hp0 k c hc)
    _ = realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (E ∩ spec.linePts l) +
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) E *
          spec.targetRate k l := by
          simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
          congr 1
          · unfold realHitProb
            refine Finset.sum_congr rfl fun c hc => ?_
            rw [ite_eq_right_iff.mpr fun h => absurd h (hNonempty c hc)]
            apply congrArg (spec.pCell k c * ·)
            have hCard : (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ E ∩ spec.linePts l then (1 : ℝ) else 0) =
                (((E ∩ spec.linePts l) ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              apply congrArg (fun s : Finset (Fin n × Fin n) => (s.card : ℝ))
              ext w; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
            rw [hCard, one_div, inv_mul_eq_div]
          · unfold realHitProb
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c hc => ?_
            rw [ite_eq_right_iff.mpr fun h => absurd h (hNonempty c hc), ← Finset.sum_mul]
            have hCard : (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ E then (1 : ℝ) else 0) =
                ((E ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              apply congrArg (fun s : Finset (Fin n × Fin n) => (s.card : ℝ)); ext w; simp [and_comm]
            rw [hCard, one_div, inv_mul_eq_div]; ring

private lemma cellAvg_band1_pair_le {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    {l₁ l₂ : L_idx} (hne : l₁ ≠ l₂)
    (hPV1 : pVirtOfState spec k st l₁ ≤ spec.targetRate k l₁)
    (hPV2 : pVirtOfState spec k st l₂ ≤ spec.targetRate k l₂)
    (hR1 : realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₁) ≤
      spec.targetRate k l₁)
    (hR2 : realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₂) ≤
      spec.targetRate k l₂) :
    (∑ c ∈ spec.A_cur k,
      spec.pCell k c *
        ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c,
            ∑ virt : L_idx → Bool,
              bernWeight (pVirtOfState spec k st) virt *
                (if (w ∈ spec.linePts l₁ ∨ virt l₁ = true) ∧
                    (w ∈ spec.linePts l₂ ∨ virt l₂ = true) then (1 : ℝ) else 0))) ≤
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
        (spec.linePts l₁ ∩ spec.linePts l₂) +
      3 * (spec.targetRate k l₁ * spec.targetRate k l₂) := by
  have hT1NN : 0 ≤ spec.targetRate k l₁ := le_trans (pVirtOfState_bounds spec k st l₁).1 hPV1
  have hT2NN : 0 ≤ spec.targetRate k l₂ := le_trans (pVirtOfState_bounds spec k st l₂).1 hPV2
  have hPt : ∀ w : Fin n × Fin n,
      (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
        (if (w ∈ spec.linePts l₁ ∨ virt l₁ = true) ∧ (w ∈ spec.linePts l₂ ∨ virt l₂ = true) then (1 : ℝ) else 0)) ≤
      (if w ∈ spec.linePts l₁ ∩ spec.linePts l₂ then (1 : ℝ) else 0) +
      (if w ∈ spec.linePts l₁ then (1 : ℝ) else 0) * spec.targetRate k l₂ +
      (if w ∈ spec.linePts l₂ then (1 : ℝ) else 0) * spec.targetRate k l₁ +
      spec.targetRate k l₁ * spec.targetRate k l₂ := fun w => by
    by_cases h1 : w ∈ spec.linePts l₁ <;> by_cases h2 : w ∈ spec.linePts l₂
    · have hMem : w ∈ spec.linePts l₁ ∩ spec.linePts l₂ := Finset.mem_inter.mpr ⟨h1, h2⟩
      simp only [h1, h2, hMem, true_or, and_self, ↓reduceIte, mul_one, one_mul]
      rw [sum_bernWeight]; nlinarith
    · have hNot : w ∉ spec.linePts l₁ ∩ spec.linePts l₂ := fun h => h2 (Finset.mem_inter.mp h).2
      simp only [h1, h2, hNot, true_or, false_or, true_and, ↓reduceIte, zero_add, one_mul, zero_mul, add_zero]
      rw [sum_bernWeight_ite_true]; nlinarith
    · have hNot : w ∉ spec.linePts l₁ ∩ spec.linePts l₂ := fun h => h1 (Finset.mem_inter.mp h).1
      simp only [h1, h2, hNot, true_or, false_or, and_true, ↓reduceIte, zero_add, one_mul, zero_mul, add_zero]
      rw [sum_bernWeight_ite_true]; nlinarith
    · have hNot : w ∉ spec.linePts l₁ ∩ spec.linePts l₂ := fun h => h1 (Finset.mem_inter.mp h).1
      simp only [h1, h2, hNot, false_or, ↓reduceIte, zero_add, zero_mul, add_zero]
      rw [sum_bernWeight_ite_and_true _ hne]
      exact mul_le_mul hPV1 hPV2 (pVirtOfState_bounds spec k st l₂).1 hT1NN
  have hAvgSet : ∀ E : Finset (Fin n × Fin n),
      (∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ E then (1 : ℝ) else 0)) =
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) E := fun E => by
    unfold realHitProb
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [ite_eq_right_iff.mpr fun h => absurd h (hNonempty c hc)]
    apply congrArg (spec.pCell k c * ·)
    have hCard : (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ E then (1 : ℝ) else 0) =
        ((E ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      apply congrArg (fun s : Finset (Fin n × Fin n) => (s.card : ℝ)); ext w; simp [and_comm]
    rw [hCard, one_div, inv_mul_eq_div]
  have hAvgConst : ∀ r : ℝ,
      (∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ _w ∈ st.openSet ∩ spec.cellPts c, r)) = r := fun r => by
    have h1 : ∀ c ∈ spec.A_cur k,
        spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ _w ∈ st.openSet ∩ spec.cellPts c, r) = spec.pCell k c * r := fun c hc => by
      have hPos : ((st.openSet ∩ spec.cellPts c).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hNonempty c hc)
      rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hPos]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, spec.hpSum k, one_mul]
  calc _ ≤ ∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
            ∑ w ∈ st.openSet ∩ spec.cellPts c,
              ((if w ∈ spec.linePts l₁ ∩ spec.linePts l₂ then (1 : ℝ) else 0) +
               (if w ∈ spec.linePts l₁ then (1 : ℝ) else 0) * spec.targetRate k l₂ +
               (if w ∈ spec.linePts l₂ then (1 : ℝ) else 0) * spec.targetRate k l₁ +
               spec.targetRate k l₁ * spec.targetRate k l₂)) := by
          refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hPt w) (by positivity))
            (spec.hp0 k c hc)
    _ = realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
          (spec.linePts l₁ ∩ spec.linePts l₂) +
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₁) *
          spec.targetRate k l₂ +
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l₂) *
          spec.targetRate k l₁ +
        spec.targetRate k l₁ * spec.targetRate k l₂ := by
          simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
          rw [hAvgSet (spec.linePts l₁ ∩ spec.linePts l₂), hAvgConst]
          have hMulR : ∀ (E : Finset (Fin n × Fin n)) (r : ℝ),
              (∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
                ∑ w ∈ st.openSet ∩ spec.cellPts c, (if w ∈ E then (1 : ℝ) else 0) * r)) =
              realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) E * r := by
            intro E r
            rw [← hAvgSet E, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← Finset.sum_mul]; ring
          rw [hMulR, hMulR]
    _ ≤ _ := by
          have hM1 := mul_le_mul_of_nonneg_right hR1 hT2NN
          have hM2 := mul_le_mul_of_nonneg_right hR2 hT1NN
          linarith

/-- Explicit second-order pairwise-overlap error budget for Step (1)–(3) deletion of site `v`
    (all terms are `O(n^{-2+α})` when Band-1/Band-2/Band-3 are disjoint on distinct lines). -/
noncomputable def step3OverlapErr {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx) (v : Fin n × Fin n) : ℝ :=
  (∑ l ∈ band1CloseSet spec st v,
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
        (band2KillerSet spec st v ∩ spec.linePts l)) +
  (band2DelProb spec k st v + band3DelProb spec k st v) *
    (∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) +
  ∑ l₁ ∈ band1CloseSet spec st v, ∑ l₂ ∈ (band1CloseSet spec st v).erase l₁,
    (realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
       (spec.linePts l₁ ∩ spec.linePts l₂) +
     3 * (spec.targetRate k l₁ * spec.targetRate k l₂))

/-- **EXACT ONE-STEP SITE-DELETION LOWER BOUND WITH IDENTICAL `band2DelProb` CANCELLATION**
    (matching `fullThreeBandKernel_oneStep_siteDel_upper_exact` up to second-order `step3OverlapErr`
    plus `pThin * step3DelProb`!): -/
theorem fullThreeBandKernel_oneStep_siteDel_lower_exact {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N) (v : Fin n × Fin n)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (hB2Col : ∀ p w v', spec.isBand2Triple p w v' → Collinear (toZ p) (toZ w) (toZ v'))
    (hvOpen : v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet)
    (hvLive : v ∈ spec.livePts k)
    (hB2Le : band2DelProb spec k (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v ≤ spec.hLowMax k)
    (hPSubNN : 0 ≤ spec.pSub k v)
    (hThinLe1 : spec.hLowMax k - band2DelProb spec k (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v + spec.pSub k v ≤ 1)
    (hSlack : ∀ l ∈ band1CloseSet spec (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v,
      realHitProb (spec.A_cur k) (spec.pCell k)
        (fun c => (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c) (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k)
        (fun c => (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c) (spec.linePts l) < 1) :
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    (∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) +
      spec.hLowMax k +
      band3DelProb spec k st v +
      spec.pSub k v -
      step3OverlapErr spec k st v -
      (spec.hLowMax k + spec.pSub k v) *
        ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) + spec.hLowMax k + band3DelProb spec k st v) ≤
    (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
        (pathFiltration (FullProcessState n L_idx) N) k
        (fun ω' => if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0) ω := by
  intro st
  rw [fullThreeBandKernel_oneStep_siteDel_eq spec hk v ω hFiber hNotAb hNonempty]
  have hThinEq : pThinOfState spec k st v =
      spec.hLowMax k - band2DelProb spec k st v + spec.pSub k v := by
    unfold pThinOfState
    have hMem : v ∈ st.openSet ∩ spec.livePts k := Finset.mem_inter.mpr ⟨hvOpen, hvLive⟩
    rw [ite_eq_left_iff.mpr fun h => absurd hMem h,
        max_eq_right (sub_nonneg.mpr hB2Le),
        max_eq_right (add_nonneg (sub_nonneg.mpr hB2Le) hPSubNN),
        min_eq_right hThinLe1]
  have hPVLe : ∀ l ∈ band1CloseSet spec st v, pVirtOfState spec k st l ≤ spec.targetRate k l := by
    intro l hl
    have hSt1 : st.lineState l = 1 := (Finset.mem_filter.mp hl).2.1
    have hOpen : (st.lineState l).1 < 2 := by rw [hSt1]; decide
    have hSl := hSlack l hl
    have hR0 : 0 ≤ realHitProb (spec.A_cur k) (spec.pCell k)
        (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) :=
      (realHitProb_bounds (spec.A_cur k) (spec.pCell k) _ _ (spec.hp0 k) (spec.hpSum k).le).1
    have hEq := band1_virtual_hit_exact hR0 hSl.1 hSl.2.1 hSl.2.2
    unfold pVirtOfState
    rw [ite_eq_left_iff.mpr fun h => absurd hOpen h]
    have hPV1 := (virtualHitProb_bounds (spec.targetRate k l)
      (realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l))).2
    nlinarith
  -- Step 1: Lower bound `step3DelProb` using `indicator_or3_bonferroni`!
  have hStep3Ge :
      (∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) +
        band2DelProb spec k st v + band3DelProb spec k st v - step3OverlapErr spec k st v ≤
      step3DelProb spec k st v := by
    set S1 := band1CloseSet spec st v
    set B2 := band2KillerSet spec st v
    set B3 := band3KillerSet spec st v
    have hPt : ∀ w ∈ st.openSet, ∀ virt : L_idx → Bool,
        (if w ∈ B2 then (1 : ℝ) else 0) + (if w ∈ B3 then (1 : ℝ) else 0) +
          (∑ l ∈ S1, if w ∈ spec.linePts l ∨ virt l = true then (1 : ℝ) else 0) -
          (∑ l ∈ S1, if w ∈ B2 ∧ (w ∈ spec.linePts l ∨ virt l = true) then (1 : ℝ) else 0) -
          (∑ l ∈ S1, if w ∈ B3 ∧ (w ∈ spec.linePts l ∨ virt l = true) then (1 : ℝ) else 0) -
          (∑ l₁ ∈ S1, ∑ l₂ ∈ S1.erase l₁,
            if (w ∈ spec.linePts l₁ ∨ virt l₁ = true) ∧ (w ∈ spec.linePts l₂ ∨ virt l₂ = true) then (1 : ℝ) else 0) ≤
        if ¬ survAfterStep3 spec.linePts st w virt v then (1 : ℝ) else 0 := by
      intro w hw virt
      have hDisj23 : ¬ (w ∈ B2 ∧ w ∈ B3) := fun ⟨h2, h3⟩ => (Finset.mem_filter.mp h3).2.2.1 h2
      exact indicator_or3_bonferroni (w ∈ B2) (w ∈ B3) (¬ survAfterStep3 spec.linePts st w virt v)
        S1 (fun l => w ∈ spec.linePts l ∨ virt l = true) hDisj23
        (not_survAfterStep3_iff spec st hB2Col hvOpen hw virt)
    -- Average `hPt` over `(c, w, virt)`:
    let avg : ((Fin n × Fin n) → (L_idx → Bool) → ℝ) → ℝ := fun F =>
      ∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ w ∈ st.openSet ∩ spec.cellPts c, ∑ virt : L_idx → Bool,
          bernWeight (pVirtOfState spec k st) virt * F w virt)
    have hAvgMono : ∀ F G, (∀ w ∈ st.openSet, ∀ virt, F w virt ≤ G w virt) → avg F ≤ avg G := by
      intro F G hFG
      refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun virt _ =>
          mul_le_mul_of_nonneg_left (hFG w (Finset.mem_inter.mp hw).1 virt)
            (bernWeight_nonneg (fun l => (pVirtOfState_bounds spec k st l).1)
              (fun l => (pVirtOfState_bounds spec k st l).2) virt)) (by positivity))
        (spec.hp0 k c hc)
    have hAvgAdd : ∀ F G, avg (fun w v' => F w v' + G w v') = avg F + avg G := fun F G => by
      dsimp only [avg]
      simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    have hAvgSub : ∀ F G, avg (fun w v' => F w v' - G w v') = avg F - avg G := fun F G => by
      dsimp only [avg]
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    have hAvgSum : ∀ (t : Finset L_idx) (F : L_idx → (Fin n × Fin n) → (L_idx → Bool) → ℝ),
        avg (fun w v' => ∑ x ∈ t, F x w v') = ∑ x ∈ t, avg (F x) := by
      intro t F
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        dsimp only [avg]; simp
      | @insert x s hx ih =>
        simp only [Finset.sum_insert hx]
        rw [hAvgAdd, ih]
    have hIneq := hAvgMono _ _ hPt
    rw [hAvgSub, hAvgSub, hAvgSub, hAvgAdd, hAvgAdd,
        hAvgSum S1, hAvgSum S1, hAvgSum S1, hAvgSum S1] at hIneq
    have hPairSum : ∀ l₁ ∈ S1,
        avg (fun w v' => ∑ l₂ ∈ S1.erase l₁,
          if (w ∈ spec.linePts l₁ ∨ v' l₁ = true) ∧ (w ∈ spec.linePts l₂ ∨ v' l₂ = true) then (1 : ℝ) else 0) =
        ∑ l₂ ∈ S1.erase l₁, avg (fun w v' =>
          if (w ∈ spec.linePts l₁ ∨ v' l₁ = true) ∧ (w ∈ spec.linePts l₂ ∨ v' l₂ = true) then (1 : ℝ) else 0) :=
      fun l₁ _ => hAvgSum (S1.erase l₁) _
    rw [Finset.sum_congr rfl hPairSum] at hIneq
    have hA_B2 : avg (fun w _ => if w ∈ B2 then (1 : ℝ) else 0) = band2DelProb spec k st v :=
      cellAvg_const_indicator spec k st hNonempty B2
    have hA_B3 : avg (fun w _ => if w ∈ B3 then (1 : ℝ) else 0) = band3DelProb spec k st v :=
      cellAvg_const_indicator spec k st hNonempty B3
    have hA_B1 : (∑ l ∈ S1, avg (fun w virt => if w ∈ spec.linePts l ∨ virt l = true then (1 : ℝ) else 0)) =
        ∑ l ∈ S1, spec.targetRate k l := by
      refine Finset.sum_congr rfl fun l hl => ?_
      dsimp only [avg]; rw [cellAvg_band1_hit spec k st hNonempty l]
      have hSt1 : st.lineState l = 1 := (Finset.mem_filter.mp hl).2.1
      have hOpen : (st.lineState l).1 < 2 := by rw [hSt1]; decide
      unfold pVirtOfState; rw [ite_eq_left_iff.mpr fun h => absurd hOpen h]
      have hR0 : 0 ≤ realHitProb (spec.A_cur k) (spec.pCell k)
          (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) :=
        (realHitProb_bounds (spec.A_cur k) (spec.pCell k) _ _ (spec.hp0 k) (spec.hpSum k).le).1
      have hSl := hSlack l hl
      exact band1_virtual_hit_exact hR0 hSl.1 hSl.2.1 hSl.2.2
    have hO_B2 : (∑ l ∈ S1, avg (fun w virt => if w ∈ B2 ∧ (w ∈ spec.linePts l ∨ virt l = true) then (1 : ℝ) else 0)) ≤
        (∑ l ∈ S1, realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (B2 ∩ spec.linePts l)) +
        band2DelProb spec k st v * (∑ l ∈ S1, spec.targetRate k l) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l hl => ?_
      exact cellAvg_set_and_band1_le spec k st hNonempty B2 l (hPVLe l hl)
    have hO_B3 : (∑ l ∈ S1, avg (fun w virt => if w ∈ B3 ∧ (w ∈ spec.linePts l ∨ virt l = true) then (1 : ℝ) else 0)) ≤
        band3DelProb spec k st v * (∑ l ∈ S1, spec.targetRate k l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      have hDisj : B3 ∩ spec.linePts l = ∅ := by
        ext w; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hw3 hwL; exact (Finset.mem_filter.mp hw3).2.2.2 l hl hwL
      have hLe := cellAvg_set_and_band1_le spec k st hNonempty B3 l (hPVLe l hl)
      have hEmpty0 : realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (B3 ∩ spec.linePts l) = 0 := by
        rw [hDisj]; unfold realHitProb
        refine Finset.sum_eq_zero fun c _ => by split_ifs <;> simp
      rw [hEmpty0, zero_add] at hLe
      exact hLe
    have hO_Pair :
        (∑ l₁ ∈ S1, ∑ l₂ ∈ S1.erase l₁, avg (fun w virt =>
          if (w ∈ spec.linePts l₁ ∨ virt l₁ = true) ∧ (w ∈ spec.linePts l₂ ∨ virt l₂ = true) then (1 : ℝ) else 0)) ≤
        ∑ l₁ ∈ S1, ∑ l₂ ∈ S1.erase l₁,
          (realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
            (spec.linePts l₁ ∩ spec.linePts l₂) +
           3 * (spec.targetRate k l₁ * spec.targetRate k l₂)) := by
      refine Finset.sum_le_sum fun l₁ hl₁ => Finset.sum_le_sum fun l₂ hl₂ => ?_
      have hne : l₁ ≠ l₂ := (Finset.ne_of_mem_erase hl₂).symm
      have hl₂S : l₂ ∈ S1 := Finset.mem_of_mem_erase hl₂
      exact cellAvg_band1_pair_le spec k st hNonempty hne (hPVLe l₁ hl₁) (hPVLe l₂ hl₂S)
        (hSlack l₁ hl₁).1 (hSlack l₂ hl₂S).1
    have hAvgStep3 : avg (fun w virt => if ¬ survAfterStep3 spec.linePts st w virt v then (1 : ℝ) else 0) =
        step3DelProb spec k st v := rfl
    rw [hA_B2, hA_B3, hA_B1, hAvgStep3] at hIneq
    unfold step3OverlapErr
    have hDist : (band2DelProb spec k st v + band3DelProb spec k st v) * (∑ l ∈ S1, spec.targetRate k l) =
        band2DelProb spec k st v * (∑ l ∈ S1, spec.targetRate k l) +
        band3DelProb spec k st v * (∑ l ∈ S1, spec.targetRate k l) := by ring
    linarith
  -- Step 2: Bound `pThin * step3DelProb` using `hB2Le` and `step3DelProb_le_...`!
  have hB2NN : 0 ≤ band2DelProb spec k st v :=
    (realHitProb_bounds (spec.A_cur k) (spec.pCell k) _ _ (spec.hp0 k) (spec.hpSum k).le).1
  have hThinLe : pThinOfState spec k st v ≤ spec.hLowMax k + spec.pSub k v := by
    rw [hThinEq]; linarith
  have hStep3Le := step3DelProb_le_band1_add_band2_add_band3 spec k st v hvOpen hNonempty hB2Col hSlack
  have hStep3LeH : step3DelProb spec k st v ≤
      (∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) + spec.hLowMax k + band3DelProb spec k st v := by
    linarith
  have hProdLe : pThinOfState spec k st v * step3DelProb spec k st v ≤
      (spec.hLowMax k + spec.pSub k v) *
        ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) + spec.hLowMax k + band3DelProb spec k st v) :=
    mul_le_mul hThinLe hStep3LeH (step3DelProb_bounds spec k st v hNonempty).1 (by linarith)
  rw [hThinEq] at hProdLe ⊢
  linarith

/-! ### 4. Subset Open-Count Conditional Drift & `ruleGloBand1Slack` Elimination -/

/-- **Exact One-Step Conditional Drift Bounds for ANY Live Subset Open Count `|openSet ∩ A|`**
    directly on `markovPathSpace (fullThreeBandKernel spec)` (simultaneously covering macro-cells
    `C`, Band-1 lines `L`, Band-2 lines `L`, and cones `K`, with `band2DelProb` cancelling identically!): -/
theorem fullThreeBandKernel_oneStep_openSubset_drift_bounds {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N) (A : Finset (Fin n × Fin n))
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (hB2Col : ∀ p w v', spec.isBand2Triple p w v' → Collinear (toZ p) (toZ w) (toZ v'))
    (hALive : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A, v ∈ spec.livePts k)
    (hB2Le : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      band2DelProb spec k (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v ≤ spec.hLowMax k)
    (hPSubNN : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A, 0 ≤ spec.pSub k v)
    (hThinLe1 : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      spec.hLowMax k - band2DelProb spec k (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v + spec.pSub k v ≤ 1)
    (hSlack : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      ∀ l ∈ band1CloseSet spec (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v,
        realHitProb (spec.A_cur k) (spec.pCell k)
          (fun c => (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c) (spec.linePts l) ≤
          spec.targetRate k l ∧
        spec.targetRate k l ≤ 1 ∧
        realHitProb (spec.A_cur k) (spec.pCell k)
          (fun c => (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c) (spec.linePts l) < 1) :
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
    let ℱ := pathFiltration (FullProcessState n L_idx) N
    let drop : (Fin (N + 1) → FullProcessState n L_idx) → ℝ := fun ω' =>
      (((ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A).card : ℝ) -
      (((ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ∩ A).card : ℝ)
    (∑ v ∈ st.openSet ∩ A,
        ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) +
          spec.hLowMax k + band3DelProb spec k st v + spec.pSub k v -
          step3OverlapErr spec k st v -
          (spec.hLowMax k + spec.pSub k v) *
            ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) + spec.hLowMax k + band3DelProb spec k st v))) ≤
      μ.condExp ℱ k drop ω ∧
    μ.condExp ℱ k drop ω ≤
      ∑ v ∈ st.openSet ∩ A,
        ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) +
          spec.hLowMax k + band3DelProb spec k st v + spec.pSub k v) := by
  intro st μ ℱ drop
  -- Express `drop` on the fiber as `∑ v ∈ st.openSet ∩ A, 1_{v ∉ next.openSet}` (monotonicity of `openSet`!)
  have hDropEq : μ.condExp ℱ k drop ω =
      ∑ v ∈ st.openSet ∩ A,
        μ.condExp ℱ k (fun ω' => if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0) ω := by
    have hSumCond :
        μ.condExp ℱ k (fun ω' => ∑ v ∈ st.openSet ∩ A,
          if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0) ω =
        ∑ v ∈ st.openSet ∩ A,
          μ.condExp ℱ k (fun ω' => if v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0) ω := by
      have hFib' : μ.fiberProb ℱ k ω ≠ 0 := hFiber
      unfold FinProbSpace.condExp
      simp_rw [ite_eq_right_iff.mpr fun h => absurd h hFib']
      rw [← Finset.sum_div]
      apply congrArg (· / μ.fiberProb ℱ k ω)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
      · simp only [hH, ↓reduceIte, Finset.mul_sum]
      · simp [hH]
    rw [← hSumCond]
    have hFib' : μ.fiberProb ℱ k ω ≠ 0 := hFiber
    unfold FinProbSpace.condExp
    rw [ite_eq_right_iff.mpr fun h => absurd h hFib', ite_eq_right_iff.mpr fun h => absurd h hFib']
    apply congrArg (· / μ.fiberProb ℱ k ω)
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
    · rw [ite_eq_left_iff.mpr fun h => absurd hH h, ite_eq_left_iff.mpr fun h => absurd hH h]
      by_cases hPos : 0 < μ.prob ω'
      · apply congrArg (μ.prob ω' * ·)
        have hAtK : ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ = st :=
          agree_of_pathFiltration_eq hk.le hH ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ le_rfl
        have hValid : ValidStep (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).toProcessState
            (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).toProcessState :=
          (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω' hPos).2.1 ⟨k, hk⟩
        have hSub : (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ⊆ st.openSet := by
          rw [hAtK] at hValid
          unfold ValidStep FullProcessState.toProcessState at hValid
          dsimp only at hValid
          rw [hNotAb] at hValid
          simp only [Bool.false_eq_true, ↓reduceIte] at hValid
          rcases hValid with ⟨_, _, hEq⟩ | ⟨w, _, _, _, hS⟩
          · rw [hEq]
          · exact Finset.Subset.trans hS Finset.sdiff_subset
        have hSubA : (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ∩ A ⊆ st.openSet ∩ A :=
          Finset.inter_subset_inter_right hSub
        have hSdiff : ((st.openSet ∩ A) \ ((ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ∩ A)).card =
            (st.openSet ∩ A).card - ((ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ∩ A).card :=
          Finset.card_sdiff_of_subset hSubA
        have hFilter : (st.openSet ∩ A).filter (fun v => v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet) =
            (st.openSet ∩ A) \ ((ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ∩ A) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]; tauto
        dsimp only [drop]
        rw [hAtK, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hFilter, hSdiff,
            Nat.cast_sub (Finset.card_le_card hSubA)]
      · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω')
        simp [h0]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hH, ite_eq_right_iff.mpr fun h => absurd h hH]
  rw [hDropEq]
  constructor
  · refine Finset.sum_le_sum fun v hv => ?_
    exact fullThreeBandKernel_oneStep_siteDel_lower_exact spec hk v ω hFiber hNotAb hNonempty hB2Col
      (Finset.mem_inter.mp hv).1 (hALive v hv) (hB2Le v hv) (hPSubNN v hv) (hThinLe1 v hv) (hSlack v hv)
  · refine Finset.sum_le_sum fun v hv => ?_
    exact fullThreeBandKernel_oneStep_siteDel_upper_exact spec hk v ω hFiber hNotAb hNonempty hB2Col
      (Finset.mem_inter.mp hv).1 (hALive v hv) (hB2Le v hv) (hPSubNN v hv) (hThinLe1 v hv) (hSlack v hv)

/-- **Deterministic Elimination of `ruleGloBand1Slack` from Open-Site Tracking + `+ 0.01 * certEpsDir` Slack**:
    Whenever every active cell `c ∈ A_cur k` satisfies `(1 - ε_glo) * qRef k c ≤ |V_k(c)|` and
    every Band-1 line `l` satisfies `|V_k(c) ∩ linePts l| ≤ (1 + ε_ext) * coeff c * (qRef k c / betaTot)`
    with `∑_{c ∈ A_cur k} pCell k c * coeff c ≤ (barLambda + 0.005 * certEpsDir) / n` and
    `(1 + ε_ext) / (1 - ε_glo)` small enough to stay inside the `+ 0.01 * certEpsDir` slack in
    `band1TildeLambda`, we deterministically get:
    `realHitProb ≤ spec.targetRate k l` AND `realHitProb < 1`! -/
theorem realHitProb_band1_le_target_of_openTracking {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx) (l : L_idx)
    (qRef coeff : C → ℝ) {barLam betaTot slack ε_glo ε_ext : ℝ}
    (hn : (0 : ℝ) < (n : ℝ)) (hβ : 0 < betaTot) (_hSlackPos : 0 < slack)
    (_hεg0 : 0 ≤ ε_glo) (hεg1 : ε_glo < 1) (hεe0 : 0 ≤ ε_ext)
    (hQPos : ∀ c ∈ spec.A_cur k, 0 < qRef c)
    (hTargetEq : spec.targetRate k l = (barLam + slack) / (betaTot * (n : ℝ)))
    (hTargetLt1 : spec.targetRate k l < 1)
    (hGlo : ∀ c ∈ spec.A_cur k, (1 - ε_glo) * qRef c ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ))
    (hLineOpen : ∀ c ∈ spec.A_cur k,
      ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) ≤
        (1 + ε_ext) * coeff c * (qRef c / betaTot))
    (hGeomSum : ∑ c ∈ spec.A_cur k, spec.pCell k c * coeff c ≤ (barLam + slack / 2) / (n : ℝ))
    (hSlackAbsorb : ((1 + ε_ext) / (1 - ε_glo)) * (barLam + slack / 2) ≤ barLam + slack) :
    realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) ≤
      spec.targetRate k l ∧
    realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) < 1 := by
  have h1mPos : 0 < 1 - ε_glo := by linarith
  have hRealLe : realHitProb (spec.A_cur k) (spec.pCell k)
      (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) ≤ spec.targetRate k l := by
    unfold realHitProb
    calc ∑ c ∈ spec.A_cur k,
          (if (st.openSet ∩ spec.cellPts c).card = 0 then 0
           else spec.pCell k c *
             (((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) /
               ((st.openSet ∩ spec.cellPts c).card : ℝ)))
        ≤ ∑ c ∈ spec.A_cur k,
            spec.pCell k c * (((1 + ε_ext) / (1 - ε_glo)) * (coeff c / betaTot)) := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hLoPos : 0 < (1 - ε_glo) * qRef c := mul_pos h1mPos (hQPos c hc)
          have hVPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c).card : ℝ) :=
            lt_of_lt_of_le hLoPos (hGlo c hc)
          have hNe0 : (st.openSet ∩ spec.cellPts c).card ≠ 0 := by
            intro h0; rw [h0, Nat.cast_zero] at hVPos; exact lt_irrefl 0 hVPos
          rw [ite_eq_right_iff.mpr fun h => absurd h hNe0]
          apply mul_le_mul_of_nonneg_left _ (spec.hp0 k c hc)
          rw [div_le_iff₀ hVPos]
          have hCoeffNN : 0 ≤ (1 + ε_ext) * coeff c * (qRef c / betaTot) :=
            le_trans (Nat.cast_nonneg _) (hLineOpen c hc)
          have hC0 : 0 ≤ coeff c := by
            by_contra hNeg; push Not at hNeg
            have h1 : (1 + ε_ext) * coeff c < 0 := mul_neg_of_pos_of_neg (by linarith) hNeg
            have h2 : (1 + ε_ext) * coeff c * (qRef c / betaTot) < 0 :=
              mul_neg_of_neg_of_pos h1 (div_pos (hQPos c hc) hβ)
            linarith
          calc ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ)
              ≤ (1 + ε_ext) * coeff c * (qRef c / betaTot) := hLineOpen c hc
            _ = (((1 + ε_ext) / (1 - ε_glo)) * (coeff c / betaTot)) * ((1 - ε_glo) * qRef c) := by
                field_simp [h1mPos.ne', hβ.ne']
            _ ≤ (((1 + ε_ext) / (1 - ε_glo)) * (coeff c / betaTot)) *
                  ((st.openSet ∩ spec.cellPts c).card : ℝ) :=
                mul_le_mul_of_nonneg_left (hGlo c hc) (by positivity)
      _ = (((1 + ε_ext) / (1 - ε_glo)) / betaTot) * (∑ c ∈ spec.A_cur k, spec.pCell k c * coeff c) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
      _ ≤ (((1 + ε_ext) / (1 - ε_glo)) / betaTot) * ((barLam + slack / 2) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hGeomSum (by positivity)
      _ = (((1 + ε_ext) / (1 - ε_glo)) * (barLam + slack / 2)) / (betaTot * (n : ℝ)) := by ring
      _ ≤ (barLam + slack) / (betaTot * (n : ℝ)) :=
          div_le_div_of_nonneg_right hSlackAbsorb (mul_pos hβ hn).le
      _ = spec.targetRate k l := hTargetEq.symm
  exact ⟨hRealLe, lt_of_le_of_lt hRealLe hTargetLt1⟩

end NoThreeInLine.Closure

