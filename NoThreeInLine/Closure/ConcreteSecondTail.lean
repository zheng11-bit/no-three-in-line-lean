import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Prob.Freedman
import NoThreeInLine.Process.Params
import NoThreeInLine.Process.ThreeBandProcess
import NoThreeInLine.Closure.StoppingTimes
import NoThreeInLine.Closure.PrefixStopBridge
import NoThreeInLine.Closure.ConcreteM400Witness
import NoThreeInLine.Closure.ConcretePaperProcess
import NoThreeInLine.Closure.ConcreteStoppingRules

/-!
# Concrete Section 4.4 Bennett First-Failure Tails on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`

Proves **genuine, paper-faithful Section 4.4 first-failure concentration tails** directly on the
concrete Section 4.1–4.2 three-band Markov path space
`markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`, **WITHOUT** injecting any
unproved auxiliary `rulePlacedWeightDrift` into the stopping time `I` (per Dec 2 00:50 audit):

1. **Support-Level `StateInvariant` & Exact One-Step Weighted-Placement Expectation Collapse**
   (`fullThreeBandKernel_stateInvariant_of_prob_pos`, `fullThreeBandKernel_oneStep_placedWeight_expect`):
   proves that on every positive-probability trajectory, both Band-1 virtual coins and site-thinning
   coins collapse identically (`sum_bernWeight = 1`), giving
   `E[Δ(∑_{p ∈ S_k} w(p)) | ℱ_k] = placedWeightStepDrift spec w k (ω k)`.
2. **Paper-Stop Master Weighted-Placement Bennett Tail (`concrete_placedWeight_bennett_tail`) &
   Non-Early-Stopping Theorem (`prefixStop_or_drift_eq_of_bound`)**:
   takes an arbitrary prefix-adapted stopping rule `rPaper` (NO auxiliary drift rule inserted!) and
   a proved conditional drift bound `placedWeightStepDrift ≤ μ_step` on `k < prefixStop rPaper ω`,
   proves that adding `rulePlacedWeightDrift` NEVER stops earlier than `prefixStop rPaper` on any
   positive-probability trajectory, and proves the Bennett maximal tail directly on `prefixStop rPaper`.
3. **Actual Deterministic Conditional Drift Bounds on `k < I_paper` (Section 4.4)**:
   - **Band-2 reciprocal-height weight (`placedWeightStepDrift_band2_le_of_lineBound`)**:
     decomposes `band2SiteWeight R0 RB2 v` over canonical primitive half-plane directions
     `canonPrimDirsOfHeight r` (`|canonPrimDirsOfHeight r| ≤ 4 r`), proves the exact telescoping
     harmonic bound `∑_{r ∈ (R0, RB2]} 1/r ≤ log(RB2)`, and derives
     `placedWeightStepDrift ≤ 4 * B_line * log(RB2) / n` directly from Lemma 4.4(ii)'s Band-2 line
     bound `realHitProb(..., L_{d, v}) ≤ 2.1 u_max / (r_∞(d) * n)`!
   - **Per-cell cone open bound (`placedWeightStepDrift_cone_le_of_cellOpen`)** (both low-slope &
     high-slope cones): derives `placedWeightStepDrift ≤ 2 * κ_open` directly from `I_glo`'s
     open-site lower bound `(1/2) * qRef k c ≤ |V_k(c)|` and `I_ext`'s Riccati cone bound
     `|K ∩ V_k(c)| ≤ κ_open * qRef k c`!
   - **Global cone open bound (`placedWeightStepDrift_cone_le_of_globalOpen`)** (high-slope cones):
     using `paperRefinedCellPts_disjoint`, derives `placedWeightStepDrift ≤ W_k * A_cone` directly
     from `I_glo`'s open lower bound `qLo k c ≤ |V_k(c)|` (`pCell / qLo ≤ W_k`) and `I_ext`'s
     global cone open-set bound `|K ∩ V_k| ≤ A_cone`!
4. **Concrete Lemma 4.5(i) & Lemma 4.6 Tails Directly on the Paper's Stopping Time `I_paper`**:
   - `concretePaperSpecFull_band2_hazard_poly_tail`: `≤ exp(-1000 * log n)` on `I_paper` containing
     only `I_glo` (`ruleGloOpenLower`) and `I_ext` (`ruleExtBand2LineBound`), with ZERO extra
     drift stop (`concretePaperSpecFull_band2_driftRule_never_earlier`)!
   - `concretePaperSpecFull_cone_placed_tail_of_cellOpen` &
     `concretePaperSpecFull_cone_placed_tail_of_globalOpen`: concrete Lemma 4.6 tails on `I_paper`
     for both low-slope and high-slope cones with ZERO extra drift stop!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Geometry NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace
open NoThreeInLine.Process NoThreeInLine.Continuum

/-! ### 1. Support-Level `StateInvariant` and One-Step Weighted-Placement Collapse -/

/-- Along EVERY positive-probability trajectory `ω` of `markovPathSpace (fullThreeBandKernel spec)`,
    the initial state is `initFullState`, every step transition has strictly positive probability,
    and `StateInvariant j (ω j).toProcessState` holds for every `j ≤ N`! -/
theorem fullThreeBandKernel_stateInvariant_of_prob_pos {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω) :
    ω 0 = initFullState n L_idx ∧
    (∀ k : Fin N, ValidStep (ω k.castSucc).toProcessState (ω k.succ).toProcessState) ∧
    (∀ (j : ℕ) (hj : j ≤ N), StateInvariant j (ω ⟨j, Nat.lt_succ_of_le hj⟩).toProcessState) := by
  have hInit : ω 0 = initFullState n L_idx := by
    by_contra hne
    have h0 : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω = 0 := by
      change pathWeight (fullThreeBandKernel spec) (initFullState n L_idx) N ω = 0
      unfold pathWeight
      rw [ite_eq_right_iff.mpr fun h => absurd h hne, zero_mul]
    linarith
  have hStepPos : ∀ k : Fin N, 0 < fullThreeBandTrans spec k.1 (ω k.castSucc) (ω k.succ) := by
    intro k
    by_contra hle
    have h0 : (fullThreeBandKernel spec).trans k.1 (ω k.castSucc) (ω k.succ) = 0 :=
      le_antisymm (not_lt.mp hle) ((fullThreeBandKernel spec).nonneg k.1 _ _)
    have hProd0 : ∏ j : Fin N, (fullThreeBandKernel spec).trans j.1 (ω j.castSucc) (ω j.succ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) h0
    have hw0 : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω = 0 := by
      change pathWeight (fullThreeBandKernel spec) (initFullState n L_idx) N ω = 0
      unfold pathWeight; rw [hProd0, mul_zero]
    linarith
  have hValid : ∀ k : Fin N, ValidStep (ω k.castSucc).toProcessState (ω k.succ).toProcessState :=
    fun k => fullThreeBandTrans_validStep spec k.1 (ω k.castSucc) (ω k.succ) (hStepPos k)
  have hInv : ∀ (j : ℕ) (hj : j ≤ N), StateInvariant j (ω ⟨j, Nat.lt_succ_of_le hj⟩).toProcessState := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := rfl
      rw [h0, hInit]
      exact stateInvariant_init n
    | succ k ih =>
      intro hk
      have hkLt : k < N := Nat.lt_of_succ_le hk
      exact stateInvariant_step (ih (Nat.le_of_lt hkLt)) (hValid ⟨k, hkLt⟩)
  exact ⟨hInit, hValid, hInv⟩

/-- Exact weighted sum over currently placed points `S_k = (ω k).placed`. -/
noncomputable def placedWeightSum {n N : ℕ} {L_idx : Type*}
    (w : (Fin n × Fin n) → ℝ) (k : ℕ)
    (ω : Fin (N + 1) → FullProcessState n L_idx) : ℝ :=
  if h : k ≤ N then ∑ p ∈ (ω ⟨k, Nat.lt_succ_of_le h⟩).placed, w p else 0

/-- Exact one-step predictable placement drift from state `st` at step `k`:
    `∑ c ∈ A_cur k, pCell k c * (1 / |V_k(c)|) * ∑ p ∈ V_k(c), w p`. -/
noncomputable def placedWeightStepDrift {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (w : (Fin n × Fin n) → ℝ) (k : ℕ)
    (st : FullProcessState n L_idx) : ℝ :=
  ∑ c ∈ spec.A_cur k,
    spec.pCell k c *
      ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ p ∈ st.openSet ∩ spec.cellPts c, w p)

/-- Clipped one-step placement increment `min B (max 0 (Δ(∑_{p ∈ S_k} w p)))`:
    unconditionally lies in `[0, B]` on ALL paths and equals the exact increment on every
    positive-probability trajectory whenever `0 ≤ w p ≤ B`! -/
noncomputable def placedWeightStepInc {n N : ℕ} {L_idx : Type*}
    (w : (Fin n × Fin n) → ℝ) (B : ℝ) (j : ℕ)
    (ω : Fin (N + 1) → FullProcessState n L_idx) : ℝ :=
  if hj : j < N then
    min B (max 0 (
      (∑ p ∈ (ω ⟨j + 1, Nat.succ_lt_succ hj⟩).placed, w p) -
      (∑ p ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).placed, w p)))
  else 0

lemma placedWeightStepInc_bounds {n N : ℕ} {L_idx : Type*}
    (w : (Fin n × Fin n) → ℝ) {B : ℝ} (hB : 0 ≤ B) (j : ℕ)
    (ω : Fin (N + 1) → FullProcessState n L_idx) :
    0 ≤ placedWeightStepInc w B j ω ∧ placedWeightStepInc w B j ω ≤ B := by
  unfold placedWeightStepInc
  split_ifs
  · exact ⟨le_min hB (le_max_left _ _), min_le_left _ _⟩
  · exact ⟨le_rfl, hB⟩

/-- Exact one-step increment equality on every positive-probability trajectory whenever `0 ≤ w p ≤ B`. -/
lemma placedWeightStepInc_eq_of_valid {n N : ℕ} {L_idx : Type*}
    (w : (Fin n × Fin n) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ p, 0 ≤ w p ∧ w p ≤ B)
    {j : ℕ} (hj : j < N) (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hDisj : Disjoint (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet
      (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).placed)
    (hValid : ValidStep (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).toProcessState
      (ω ⟨j + 1, Nat.succ_lt_succ hj⟩).toProcessState) :
    placedWeightStepInc w B j ω =
      (∑ p ∈ (ω ⟨j + 1, Nat.succ_lt_succ hj⟩).placed, w p) -
      (∑ p ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).placed, w p) := by
  unfold placedWeightStepInc
  rw [dif_pos hj]
  set s0 := ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩
  set s1 := ω ⟨j + 1, Nat.succ_lt_succ hj⟩
  have hDiffBounds :
      0 ≤ (∑ p ∈ s1.placed, w p) - (∑ p ∈ s0.placed, w p) ∧
      (∑ p ∈ s1.placed, w p) - (∑ p ∈ s0.placed, w p) ≤ B := by
    unfold ValidStep at hValid
    by_cases hAb : s0.toProcessState.aborted = true
    · rw [if_pos hAb] at hValid
      have hPl : s1.placed = s0.placed := congrArg ProcessState.placed hValid
      rw [hPl, sub_self]
      exact ⟨le_rfl, hB⟩
    · rw [if_neg hAb] at hValid
      rcases hValid with ⟨_, hPl, _⟩ | ⟨p, hpOpen, _, hPl, _⟩
      · have hPl' : s1.placed = s0.placed := hPl
        rw [hPl', sub_self]
        exact ⟨le_rfl, hB⟩
      · have hpNotMem : p ∉ s0.placed := Finset.disjoint_left.mp hDisj hpOpen
        have hPl' : s1.placed = insert p s0.placed := hPl
        rw [hPl', Finset.sum_insert hpNotMem, add_sub_cancel_right]
        exact hw p
  rw [max_eq_right hDiffBounds.1, min_eq_right hDiffBounds.2]

/-- **Exact One-Step Weighted-Placement Conditional Expectation Collapse on `fullThreeBandKernel`**:
    Both Band-1 virtual coins and site-thinning coins collapse identically (`sum_bernWeight = 1`),
    yielding `E[placedWeightStepInc w B k | ℱ_k](ω) = placedWeightStepDrift spec w k (ω k)`! -/
theorem fullThreeBandKernel_oneStep_placedWeight_expect {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N)
    (w : (Fin n × Fin n) → ℝ) {B : ℝ} (hw : ∀ p, 0 ≤ w p ∧ w p ≤ B)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hDisj : Disjoint (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet
      (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).placed)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0) :
    (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
      (pathFiltration (FullProcessState n L_idx) N) k
      (placedWeightStepInc w B k) ω =
      placedWeightStepDrift spec w k (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) := by
  set μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
  set ℱ := pathFiltration (FullProcessState n L_idx) N
  set st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
  let f : FullProcessState n L_idx → ℝ := fun next =>
    min B (max 0 ((∑ p ∈ next.placed, w p) - (∑ p ∈ st.placed, w p)))
  have hCondEq : μ.condExp ℱ k (placedWeightStepInc w B k) ω =
      μ.condExp ℱ k (fun ω' => f (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) ω := by
    unfold FinProbSpace.condExp
    rw [ite_eq_right_iff.mpr fun h => absurd h hFiber, ite_eq_right_iff.mpr fun h => absurd h hFiber]
    apply congrArg (· / μ.fiberProb ℱ k ω)
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
    · have hMin : min k N = k := min_eq_left hk.le
      have hAtK : ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ = st := by
        have hAt := congrFun hH ⟨k, by rw [hMin]; omega⟩
        simpa [ℱ, pathFiltration, pathPrefix, st] using hAt
      simp only [hH, ↓reduceIte, placedWeightStepInc, dif_pos hk, hAtK, f]
    · simp [hH]
  rw [hCondEq, fullThreeBandKernel_oneStep_expect spec hk f ω hFiber hNotAb hNonempty]
  unfold placedWeightStepDrift
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1; congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpOpen : p ∈ st.openSet := (Finset.mem_inter.mp hp).1
  have hpNotMem : p ∉ st.placed := Finset.disjoint_left.mp hDisj hpOpen
  have hfConst : ∀ (virtCoins : L_idx → Bool) (thinCoins : (Fin n × Fin n) → Bool),
      f (stepFromCoins spec.linePts st p virtCoins thinCoins) = w p := by
    intro virtCoins thinCoins
    dsimp only [f]
    have hPl : (stepFromCoins spec.linePts st p virtCoins thinCoins).placed = insert p st.placed := rfl
    rw [hPl, Finset.sum_insert hpNotMem, add_sub_cancel_right,
        max_eq_right (hw p).1, min_eq_right (hw p).2]
  change (∑ virtCoins : L_idx → Bool, bernWeight (pVirtOfState spec k st) virtCoins *
      ∑ thinCoins : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thinCoins *
        f (stepFromCoins spec.linePts st p virtCoins thinCoins)) = w p
  simp_rw [hfConst]
  calc ∑ virtCoins : L_idx → Bool, bernWeight (pVirtOfState spec k st) virtCoins *
        ∑ thinCoins : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thinCoins * w p
      = ∑ virtCoins : L_idx → Bool, bernWeight (pVirtOfState spec k st) virtCoins *
          ((∑ thinCoins : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thinCoins) * w p) := by
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [← Finset.sum_mul]
    _ = (∑ virtCoins : L_idx → Bool, bernWeight (pVirtOfState spec k st) virtCoins) * w p := by
        rw [sum_bernWeight, one_mul, ← Finset.sum_mul]
    _ = w p := by rw [sum_bernWeight, one_mul]

/-! ### 2. Master Paper-Stop Bennett Tail (ZERO Auxiliary Stopping Rule!) -/

/-- Any strictly positive active-cell lower bound `qLo > 0` on `j < N` stops no later than `I_emptyActive`. -/
theorem I_glo_openLowerBound_le_I_emptyActive_lt {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (qLo : ℕ → C → ℝ)
    (hPos : ∀ j < N, ∀ c ∈ spec.A_cur j, 0 < qLo j c)
    (ω : Fin (N + 1) → FullProcessState n L_idx) :
    I_glo_openLowerBound spec qLo ω ≤ I_emptyActive spec ω := by
  unfold I_glo_openLowerBound I_emptyActive
  dsimp only
  by_cases hEmp : ∃ k : Fin N, ∃ c ∈ spec.A_cur k.1, ((ω k.castSucc).openSet ∩ spec.cellPts c).card = 0
  · rw [dif_pos hEmp]
    set k0 := (Finset.univ.filter fun k : Fin N =>
      ∃ c ∈ spec.A_cur k.1, ((ω k.castSucc).openSet ∩ spec.cellPts c).card = 0).min'
      (by rcases hEmp with ⟨k, hk⟩; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
    have hk0Mem : k0 ∈ Finset.univ.filter (fun k : Fin N =>
        ∃ c ∈ spec.A_cur k.1, ((ω k.castSucc).openSet ∩ spec.cellPts c).card = 0) :=
      Finset.min'_mem _ _
    rcases (Finset.mem_filter.mp hk0Mem).2 with ⟨c, hc, hZero⟩
    have hLt : (((ω k0.castSucc).openSet ∩ spec.cellPts c).card : ℝ) < qLo k0.1 c := by
      rw [hZero, Nat.cast_zero]
      exact hPos k0.1 k0.2 c hc
    have hBad : ((Finset.univ : Finset (Fin N)).filter fun k =>
        ∃ c ∈ spec.A_cur k.1, (((ω k.castSucc).openSet ∩ spec.cellPts c).card : ℝ) < qLo k.1 c).Nonempty :=
      ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_univ k0, c, hc, hLt⟩⟩
    rw [dif_pos hBad]
    exact Fin.le_iff_val_le_val.mp
      (Finset.min'_le _ k0 (Finset.mem_filter.mpr ⟨Finset.mem_univ k0, c, hc, hLt⟩))
  · rw [dif_neg hEmp]
    split_ifs with hBad
    · have hLtN : ((Finset.min' _ hBad).1) < N := (Finset.min' _ hBad).2
      omega
    · exact le_rfl

/-- Auxiliary drift-exceedance failure rule (NOT added to `I_paper`; used solely to prove
    `prefixStop_or_drift_eq_of_bound` showing it never stops earlier than the paper's `I_paper`). -/
def rulePlacedWeightDrift {n N : ℕ} {C L_idx ι : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (w : ι → (Fin n × Fin n) → ℝ) (μ_step : ℝ) :
    FailureRule (FullProcessState n L_idx) N :=
  fun k pref =>
    let st := pref (Fin.last k.1)
    k.1 < N ∧ ∃ r : ι, μ_step < placedWeightStepDrift spec (w r) k.1 st

/-- **Non-Early-Stopping Theorem (`prefixStop_or_drift_eq_of_bound`)**:
    Whenever `placedWeightStepDrift ≤ μ_step` is proved for all `j < prefixStop rPaper ω` on every
    positive-probability trajectory `ω`, adding `rulePlacedWeightDrift` NEVER stops earlier than
    the paper's stopping time `prefixStop rPaper`! -/
theorem prefixStop_or_drift_eq_of_bound {n N : ℕ} {C L_idx ι : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (w : ι → (Fin n × Fin n) → ℝ)
    (rPaper : FailureRule (FullProcessState n L_idx) N)
    {μ_step : ℝ}
    (hDriftOfLtI : ∀ (j : ℕ) (hj : j < N), ∀ ω,
      0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω →
      j < prefixStop rPaper ω → ∀ r : ι,
      placedWeightStepDrift spec (w r) j (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) ≤ μ_step)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω) :
    prefixStop (orFailureRule rPaper (rulePlacedWeightDrift spec w μ_step)) ω =
      prefixStop rPaper ω := by
  rw [prefixStop_orFailureRule]
  apply min_eq_left
  by_contra hLt
  push Not at hLt
  set m := prefixStop (rulePlacedWeightDrift spec w μ_step) ω
  have hPaperLe : prefixStop rPaper ω ≤ N + 1 := by
    unfold prefixStop firstFailure
    dsimp only
    split_ifs with hNe
    · have hLtN : ((Finset.univ.filter (fun k : Fin (N + 1) =>
        rPaper k (pathPrefix ω k))).min' hNe).1 < N + 1 := (Finset.min' _ hNe).2
      omega
    · exact le_rfl
  have hmN : m ≤ N := by omega
  have hEx := (firstFailure_le_iff (fun k => rulePlacedWeightDrift spec w μ_step k (pathPrefix ω k))
    ⟨m, Nat.lt_succ_of_le hmN⟩).mp le_rfl
  rcases hEx with ⟨j, hjLe, hjN, r, hGt⟩
  have hjLtPaper : j.1 < prefixStop rPaper ω := lt_of_le_of_lt hjLe hLt
  have hPt : pathPrefix ω j (Fin.last j.1) = ω ⟨j.1, lt_trans hjN (Nat.lt_succ_self N)⟩ := by
    unfold pathPrefix; congr 1
  rw [hPt] at hGt
  exact absurd (hDriftOfLtI j.1 hjN ω hPos hjLtPaper r) (not_le.mpr hGt)

/-- **Master Paper-Stop Weighted-Placement Bennett First-Failure Tail (`concrete_placedWeight_bennett_tail`)**:
    For ANY three-band specification `spec`, ANY finite family of nonnegative site weights `w_r ∈ [0, B]`,
    and ANY prefix-adapted paper stopping rule `rPaper` (with ZERO auxiliary `rulePlacedWeightDrift`
    injected!) whose continuation `j < prefixStop rPaper ω` implies `prefixStop rPaper ω ≤ I_emptyActive`
    and `placedWeightStepDrift spec (w r) j (ω j) ≤ μ_step`, proves unconditionally on
    `markovPathSpace (fullThreeBandKernel spec)`:
    ```
    ℙ(∃ r : ι, ∃ k ≤ N, k ≤ I_paper ∧ L₀ ≤ ∑_{p ∈ S_k} w_r(p)) ≤ |ι| * exp((L₀ / B) * (1 - log(L₀ / μ₀)))
    ```
    whenever `(N : ℝ) * μ_step ≤ μ₀` and `0 < μ₀ < L₀`! -/
theorem concrete_placedWeight_bennett_tail {n N : ℕ} {C L_idx ι : Type*}
    [Fintype L_idx] [Fintype ι]
    (spec : ThreeBandSpec n C L_idx)
    (w : ι → (Fin n × Fin n) → ℝ)
    (rPaper : FailureRule (FullProcessState n L_idx) N)
    {B μ_step μ₀ L₀ : ℝ} (hB : 0 < B)
    (hw : ∀ r p, 0 ≤ w r p ∧ w r p ≤ B)
    (hμStepNN : 0 ≤ μ_step) (hμ0 : 0 < μ₀)
    (hNμ : (N : ℝ) * μ_step ≤ μ₀) (hL0 : μ₀ < L₀)
    (hILeEmp : ∀ ω, prefixStop rPaper ω ≤ I_emptyActive spec ω)
    (hDriftOfLtI : ∀ (j : ℕ) (hj : j < N), ∀ ω,
      0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω →
      j < prefixStop rPaper ω → ∀ r : ι,
      placedWeightStepDrift spec (w r) j (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) ≤ μ_step) :
    let I := prefixStop rPaper
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
    μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧ L₀ ≤ placedWeightSum (w r) k ω) ≤
      (Fintype.card ι : ℝ) * Real.exp ((L₀ / B) * (1 - Real.log (L₀ / μ₀))) := by
  intro I μ
  set ℱ := pathFiltration (FullProcessState n L_idx) N
  have hIAdapt : ∀ k < N, IsMeasurable ℱ k (fun ω => decide (k < I ω)) := fun k hk => by
    intro ω₁ ω₂ hEq
    have hLe : I ω₁ ≤ k ↔ I ω₂ ≤ k :=
      decide_eq_decide.mp (prefixStop_le_isMeasurable hk.le rPaper ω₁ ω₂ hEq)
    exact decide_eq_decide.mpr (by omega)
  -- On any positive-probability path ω with `j < I ω`, state j is non-aborted, nonempty, and disjoint!
  have hGoodOfProbPos : ∀ (j : ℕ) (hj : j < N), ∀ ω, 0 < μ.prob ω → j < I ω →
      (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).aborted = false ∧
      (∀ c ∈ spec.A_cur j, ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0) ∧
      Disjoint (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet
        (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).placed := by
    intro j hj ω hPos hjI
    have hStInv := fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hPos
    have hDisj : Disjoint (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet
        (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).placed :=
      (hStInv.2.2 j hj.le).2.1
    have hNonemptyUpto : ∀ (m : ℕ) (hm : m ≤ j), ∀ c ∈ spec.A_cur m,
        ((ω ⟨m, lt_trans (lt_of_le_of_lt hm hj) (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0 := by
      intro m hm c hc h0
      have hmLt : m < N := lt_of_le_of_lt hm hj
      have hEmpLe : I_emptyActive spec ω ≤ m := by
        unfold I_emptyActive
        have hEx : ∃ k' : Fin N, ∃ c' ∈ spec.A_cur k'.1, ((ω k'.castSucc).openSet ∩ spec.cellPts c').card = 0 :=
          ⟨⟨m, hmLt⟩, c, hc, h0⟩
        rw [dif_pos hEx]
        exact Fin.le_iff_val_le_val.mp (Finset.min'_le _ (⟨m, hmLt⟩ : Fin N)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc, h0⟩))
      have hILe : I ω ≤ I_emptyActive spec ω := hILeEmp ω
      omega
    have hNotAb : ∀ (m : ℕ) (hm : m ≤ j), (ω ⟨m, lt_trans (lt_of_le_of_lt hm hj) (Nat.lt_succ_self N)⟩).aborted = false := by
      intro m
      induction m with
      | zero =>
        intro _
        have h0 : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := rfl
        rw [h0, hStInv.1]; rfl
      | succ m' ih =>
        intro hm
        have hm'Lt : m' < N := lt_of_lt_of_le (Nat.lt_of_succ_le hm) hj.le
        have hStepPos : 0 < fullThreeBandTrans spec m'
            (ω ⟨m', lt_trans hm'Lt (Nat.lt_succ_self N)⟩)
            (ω ⟨m' + 1, Nat.succ_lt_succ hm'Lt⟩) := by
          by_contra hle
          have h0 : (fullThreeBandKernel spec).trans m'
              (ω ⟨m', lt_trans hm'Lt (Nat.lt_succ_self N)⟩)
              (ω ⟨m' + 1, Nat.succ_lt_succ hm'Lt⟩) = 0 :=
            le_antisymm (not_lt.mp hle) ((fullThreeBandKernel spec).nonneg m' _ _)
          have hProd0 : ∏ i : Fin N, (fullThreeBandKernel spec).trans i.1 (ω i.castSucc) (ω i.succ) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (⟨m', hm'Lt⟩ : Fin N)) h0
          have hw0 : μ.prob ω = 0 := by
            change pathWeight (fullThreeBandKernel spec) (initFullState n L_idx) N ω = 0
            unfold pathWeight; rw [hProd0, mul_zero]
          linarith
        exact fullThreeBandTrans_not_aborted_of_active_nonempty spec m' _ _
          (ih (Nat.le_of_succ_le hm)) (hNonemptyUpto m' (Nat.le_of_succ_le hm)) hStepPos
    exact ⟨hNotAb j le_rfl, hNonemptyUpto j le_rfl, hDisj⟩
  -- Single-index Bennett tail via `bennett_nonneg_supermartingale`!
  have hSingle : ∀ r : ι,
      μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧ L₀ ≤ placedWeightSum (w r) k ω) ≤
        Real.exp ((L₀ / B) * (1 - Real.log (L₀ / μ₀))) := by
    intro r
    let Y : ℕ → (Fin (N + 1) → FullProcessState n L_idx) → ℝ := fun k ω =>
      ∑ j ∈ Finset.range k, if j < I ω then placedWeightStepInc (w r) B j ω else 0
    have hY0 : ∀ ω, Y 0 ω = 0 := fun _ => by simp [Y]
    have hYAdapt : ∀ k ≤ N, IsMeasurable ℱ k (Y k) := by
      intro k hk ω₁ ω₂ hEq
      dsimp only [Y]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjK : j < k := Finset.mem_range.mp hj
      have hjN : j < N := lt_of_lt_of_le hjK hk
      have hDec : decide (j < I ω₁) = decide (j < I ω₂) :=
        isMeasurable_mono hjK.le (hIAdapt j hjN) ω₁ ω₂ hEq
      have hLtIff : j < I ω₁ ↔ j < I ω₂ := by simpa using hDec
      have hMin : min k N = k := min_eq_left hk
      have hAtJ : ω₁ ⟨j, lt_trans hjN (Nat.lt_succ_self N)⟩ =
          ω₂ ⟨j, lt_trans hjN (Nat.lt_succ_self N)⟩ := by
        have hAt := congrFun hEq ⟨j, by rw [hMin]; omega⟩
        simpa [ℱ, pathFiltration, pathPrefix] using hAt
      have hAtJ1 : ω₁ ⟨j + 1, Nat.succ_lt_succ hjN⟩ =
          ω₂ ⟨j + 1, Nat.succ_lt_succ hjN⟩ := by
        have hAt := congrFun hEq ⟨j + 1, by rw [hMin]; omega⟩
        simpa [ℱ, pathFiltration, pathPrefix] using hAt
      by_cases hI1 : j < I ω₁
      · rw [if_pos hI1, if_pos (hLtIff.mp hI1)]
        unfold placedWeightStepInc
        rw [dif_pos hjN, dif_pos hjN, hAtJ, hAtJ1]
      · rw [if_neg hI1, if_neg (fun h => hI1 (hLtIff.mpr h))]
    have hIncEq : ∀ k < N, ∀ ω,
        Y (k + 1) ω - Y k ω = if k < I ω then placedWeightStepInc (w r) B k ω else 0 := by
      intro k _ ω
      dsimp only [Y]
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    have hInc0 : ∀ k < N, ∀ ω, 0 ≤ Y (k + 1) ω - Y k ω := fun k hk ω => by
      rw [hIncEq k hk ω]
      split_ifs
      · exact (placedWeightStepInc_bounds (w r) hB.le k ω).1
      · exact le_rfl
    have hIncB : ∀ k < N, ∀ ω, Y (k + 1) ω - Y k ω ≤ B := fun k hk ω => by
      rw [hIncEq k hk ω]
      split_ifs
      · exact (placedWeightStepInc_bounds (w r) hB.le k ω).2
      · exact hB.le
    -- Step conditional mean bound: `m k ω ≤ μ_step` for EVERY `k < N` and EVERY `ω`!
    have hMeanStep : ∀ k < N, ∀ ω,
        μ.condExp ℱ k (fun ω' => Y (k + 1) ω' - Y k ω') ω ≤ μ_step := by
      intro k hk ω
      by_cases hFib : μ.fiberProb ℱ k ω = 0
      · unfold FinProbSpace.condExp; rw [if_pos hFib]; exact hμStepNN
      · obtain ⟨ω₀, hFibEq, hProb0⟩ : ∃ ω₀, ℱ.hist k ω₀ = ℱ.hist k ω ∧ 0 < μ.prob ω₀ := by
          by_contra hAll
          push Not at hAll
          have hZero : μ.fiberProb ℱ k ω = 0 := by
            unfold FinProbSpace.fiberProb
            refine Finset.sum_eq_zero fun ω' _ => ?_
            split_ifs with hEq
            · exact le_antisymm (hAll ω' hEq) (μ.prob_nonneg ω')
            · rfl
          exact hFib hZero
        have hDecEq : decide (k < I ω₀) = decide (k < I ω) := hIAdapt k hk ω₀ ω hFibEq
        have hLtIff : k < I ω₀ ↔ k < I ω := by simpa using hDecEq
        by_cases hkI : k < I ω
        · have hMin : min k N = k := min_eq_left hk.le
          have hAtK : ω₀ ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ =
              ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ := by
            have hAt := congrFun hFibEq ⟨k, by rw [hMin]; omega⟩
            simpa [ℱ, pathFiltration, pathPrefix] using hAt
          have hGood0 := hGoodOfProbPos k hk ω₀ hProb0 (hLtIff.mpr hkI)
          rw [hAtK] at hGood0
          have hDrift0 := hDriftOfLtI k hk ω₀ hProb0 (hLtIff.mpr hkI) r
          rw [hAtK] at hDrift0
          have hCondEq : μ.condExp ℱ k (fun ω' => Y (k + 1) ω' - Y k ω') ω =
              μ.condExp ℱ k (placedWeightStepInc (w r) B k) ω := by
            unfold FinProbSpace.condExp
            rw [ite_eq_right_iff.mpr fun h => absurd h hFib, ite_eq_right_iff.mpr fun h => absurd h hFib]
            apply congrArg (· / μ.fiberProb ℱ k ω)
            refine Finset.sum_congr rfl fun ω' _ => ?_
            by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
            · have hDec' : decide (k < I ω') = decide (k < I ω) := hIAdapt k hk ω' ω hH
              have hI' : k < I ω' := by
                have : k < I ω' ↔ k < I ω := by simpa using hDec'
                exact this.mpr hkI
              simp only [hH, ↓reduceIte, hIncEq k hk ω', if_pos hI']
            · simp [hH]
          rw [hCondEq, fullThreeBandKernel_oneStep_placedWeight_expect spec hk (w r) (hw r) ω
              hFib hGood0.1 hGood0.2.2 hGood0.2.1]
          exact hDrift0
        · have hCond0 : μ.condExp ℱ k (fun ω' => Y (k + 1) ω' - Y k ω') ω = 0 := by
            unfold FinProbSpace.condExp
            rw [if_neg hFib]
            have hNum0 : (∑ ω', if ℱ.hist k ω' = ℱ.hist k ω then
                μ.prob ω' * (Y (k + 1) ω' - Y k ω') else 0) = 0 := by
              refine Finset.sum_eq_zero fun ω' _ => ?_
              by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
              · have hDec' : decide (k < I ω') = decide (k < I ω) := hIAdapt k hk ω' ω hH
                have hNotI' : ¬ (k < I ω') := by
                  have : k < I ω' ↔ k < I ω := by simpa using hDec'
                  exact fun h => hkI (this.mp h)
                simp [hH, hIncEq k hk ω', hNotI']
              · simp [hH]
            rw [hNum0, zero_div]
          rw [hCond0]; exact hμStepNN
    have hSumMeanLe : ∀ ω,
        ∑ k ∈ Finset.range N, μ.condExp ℱ k (fun ω' => Y (k + 1) ω' - Y k ω') ω ≤ μ₀ := by
      intro ω
      calc ∑ k ∈ Finset.range N, μ.condExp ℱ k (fun ω' => Y (k + 1) ω' - Y k ω') ω
          ≤ ∑ _k ∈ Finset.range N, μ_step :=
            Finset.sum_le_sum fun k hk => hMeanStep k (Finset.mem_range.mp hk) ω
        _ = (N : ℝ) * μ_step := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ μ₀ := hNμ
    have hSub : μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧ L₀ ≤ placedWeightSum (w r) k ω) ≤
        μ.probOf (fun ω => L₀ ≤ Y N ω ∧
          ∑ k ∈ Finset.range N, μ.condExp ℱ k (fun ω' => Y (k + 1) ω' - Y k ω') ω ≤ μ₀) := by
      unfold FinProbSpace.probOf
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hPos : 0 < μ.prob ω
      · by_cases hEv : ∃ k ≤ N, k ≤ I ω ∧ L₀ ≤ placedWeightSum (w r) k ω
        · obtain ⟨k, hkN, hkI, hL⟩ := hEv
          have hStInv := fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hPos
          have hYEq : Y k ω = placedWeightSum (w r) k ω := by
            have hT : ∀ j ≤ k, Y j ω = placedWeightSum (w r) j ω := by
              intro j
              induction j with
              | zero =>
                intro _
                rw [hY0 ω]
                unfold placedWeightSum
                rw [dif_pos (Nat.zero_le N)]
                have h0 : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := rfl
                rw [h0, hStInv.1]; simp [initFullState]
              | succ j' ih =>
                intro hj'
                have hj'K : j' < k := Nat.lt_of_succ_le hj'
                have hj'N : j' < N := lt_of_lt_of_le hj'K hkN
                have hj'I : j' < I ω := lt_of_lt_of_le hj'K hkI
                have hStep : Y (j' + 1) ω = Y j' ω + placedWeightStepInc (w r) B j' ω := by
                  dsimp only [Y]; rw [Finset.sum_range_succ, if_pos hj'I]
                rw [hStep, ih (Nat.le_of_succ_le hj')]
                rw [placedWeightStepInc_eq_of_valid (w r) hB.le (hw r) hj'N ω
                  (hStInv.2.2 j' hj'N.le).2.1 (hStInv.2.1 ⟨j', hj'N⟩)]
                unfold placedWeightSum
                rw [dif_pos (Nat.succ_le_of_lt hj'N), dif_pos hj'N.le]
                ring
            exact hT k le_rfl
          have hYMono : Y k ω ≤ Y N ω := by
            dsimp only [Y]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN)
              (fun j _ _ => by
                split_ifs
                · exact (placedWeightStepInc_bounds (w r) hB.le j ω).1
                · exact le_rfl)
          have hYN : L₀ ≤ Y N ω := le_trans hL (hYEq ▸ hYMono)
          have hEv' : ∃ k ≤ N, k ≤ I ω ∧ L₀ ≤ placedWeightSum (w r) k ω := ⟨k, hkN, hkI, hL⟩
          simp [hEv', hYN, hSumMeanLe ω]
        · simp [hEv]; split_ifs <;> linarith [μ.prob_nonneg ω]
      · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω)
        simp [h0]
    exact le_trans hSub (μ.bennett_nonneg_supermartingale ℱ N Y hY0 hYAdapt hB hInc0 hIncB hμ0 hL0)
  calc μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧ L₀ ≤ placedWeightSum (w r) k ω)
      ≤ ∑ r : ι, μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧ L₀ ≤ placedWeightSum (w r) k ω) :=
        μ.probOf_exists_univ_le _
    _ ≤ ∑ _r : ι, Real.exp ((L₀ / B) * (1 - Real.log (L₀ / μ₀))) :=
        Finset.sum_le_sum fun r _ => hSingle r
    _ = (Fintype.card ι : ℝ) * Real.exp ((L₀ / B) * (1 - Real.log (L₀ / μ₀))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### 3. Deterministic Band-2 Drift Bound & Concrete Lemma 4.5(i) Tail (ZERO Extra Drift Stop!) -/

/-- Canonical half-plane primitive directions of `ℓ_∞`-height `r`:
    `r_∞(d) = r`, `(d₁ > 0 ∨ (d₁ = 0 ∧ d₂ > 0))`, and `gcd(|d₁|, |d₂|) = 1`. -/
noncomputable def canonPrimDirsOfHeight (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)).filter fun d =>
    rInfVec d = r ∧ (0 < d.1 ∨ (d.1 = 0 ∧ 0 < d.2)) ∧ IsPrimitiveVec d

/-- Canonical half-plane sign normalization of a nonzero integer vector. -/
def canonDir (u : ℤ × ℤ) : ℤ × ℤ :=
  if 0 < u.1 ∨ (u.1 = 0 ∧ 0 < u.2) then u else (-u.1, -u.2)

lemma rInfVec_canonDir (u : ℤ × ℤ) : rInfVec (canonDir u) = rInfVec u := by
  unfold canonDir rInfVec
  split_ifs <;> simp

lemma isPrimitiveVec_canonDir {u : ℤ × ℤ} (hu : IsPrimitiveVec u) :
    IsPrimitiveVec (canonDir u) := by
  unfold canonDir
  unfold IsPrimitiveVec at hu ⊢
  split_ifs
  · exact hu
  · simpa using hu

lemma canonDir_halfPlane {u : ℤ × ℤ} (hu : u ≠ (0, 0)) :
    0 < (canonDir u).1 ∨ ((canonDir u).1 = 0 ∧ 0 < (canonDir u).2) := by
  unfold canonDir
  split_ifs with h
  · exact h
  · push Not at h
    rcases lt_or_eq_of_le h.1 with hNeg | hZero
    · left; dsimp only; omega
    · right
      have h2Ne : u.2 ≠ 0 := by
        intro h2
        exact hu (Prod.ext hZero h2)
      have h2Le : u.2 ≤ 0 := h.2 hZero
      dsimp only
      exact ⟨by omega, by omega⟩

lemma canonDir_mem_canonPrimDirsOfHeight {u : ℤ × ℤ} (hu : u ≠ (0, 0))
    (hPrim : IsPrimitiveVec u) :
    canonDir u ∈ canonPrimDirsOfHeight (rInfVec u) := by
  unfold canonPrimDirsOfHeight
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
    rInfVec_canonDir u, canonDir_halfPlane hu, isPrimitiveVec_canonDir hPrim⟩
  · rw [Finset.mem_Icc]
    have h1 : (canonDir u).1.natAbs ≤ rInfVec u := by
      rw [← rInfVec_canonDir u]; exact le_max_left _ _
    omega
  · rw [Finset.mem_Icc]
    have h2 : (canonDir u).2.natAbs ≤ rInfVec u := by
      rw [← rInfVec_canonDir u]; exact le_max_right _ _
    omega

/-- Exact direction-counting bound: for every `r > 0`, at most `4 * r` canonical primitive
    half-plane directions have `ℓ_∞`-height `r`. -/
theorem card_canonPrimDirsOfHeight_le {r : ℕ} (hr : 0 < r) :
    (canonPrimDirsOfHeight r).card ≤ 4 * r := by
  let S1 : Finset (ℤ × ℤ) := ({(r : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)
  let S2 : Finset (ℤ × ℤ) := Finset.Icc (0 : ℤ) ((r : ℤ) - 1) ×ˢ ({(r : ℤ)} : Finset ℤ)
  let S3 : Finset (ℤ × ℤ) := Finset.Icc (1 : ℤ) ((r : ℤ) - 1) ×ˢ ({-(r : ℤ)} : Finset ℤ)
  have hSub : canonPrimDirsOfHeight r ⊆ (S1 ∪ S2) ∪ S3 := by
    intro d hd
    have hF := Finset.mem_filter.mp hd
    have hInf : max d.1.natAbs d.2.natAbs = r := hF.2.1
    have hHalf : 0 < d.1 ∨ (d.1 = 0 ∧ 0 < d.2) := hF.2.2.1
    have hA0 : 0 ≤ d.1 := by omega
    have hALe : d.1 ≤ (r : ℤ) := by omega
    have hBLo : -(r : ℤ) ≤ d.2 := by omega
    have hBHi : d.2 ≤ (r : ℤ) := by omega
    by_cases hAEq : d.1 = (r : ℤ)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hAEq, Finset.mem_Icc.mpr ⟨hBLo, hBHi⟩⟩))
    · have hALt : d.1.natAbs < r := by omega
      have hBEqAbs : d.2.natAbs = r := by omega
      have hBOr : d.2 = (r : ℤ) ∨ d.2 = -(r : ℤ) := by omega
      rcases hBOr with hBPos | hBNeg
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hA0, by omega⟩, Finset.mem_singleton.mpr hBPos⟩))
      · have hAPos : 1 ≤ d.1 := by omega
        exact Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hAPos, by omega⟩, Finset.mem_singleton.mpr hBNeg⟩)
  have hC1 : S1.card = 2 * r + 1 := by
    dsimp only [S1]
    rw [Finset.card_product, Finset.card_singleton, one_mul, Int.card_Icc]
    have hEq : (r : ℤ) + 1 - -(r : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hEq, Int.toNat_natCast]
  have hC2 : S2.card = r := by
    dsimp only [S2]
    rw [Finset.card_product, Finset.card_singleton, mul_one, Int.card_Icc]
    have hEq : ((r : ℤ) - 1) + 1 - 0 = (r : ℤ) := by ring
    rw [hEq, Int.toNat_natCast]
  have hC3 : S3.card = r - 1 := by
    dsimp only [S3]
    rw [Finset.card_product, Finset.card_singleton, mul_one, Int.card_Icc]
    have hEq : ((r : ℤ) - 1) + 1 - 1 = ((r - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hr]; push_cast; ring
    rw [hEq, Int.toNat_natCast]
  calc (canonPrimDirsOfHeight r).card
      ≤ ((S1 ∪ S2) ∪ S3).card := Finset.card_le_card hSub
    _ ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
    _ ≤ S1.card + S2.card + S3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = (2 * r + 1) + r + (r - 1) := by rw [hC1, hC2, hC3]
    _ = 4 * r := by omega

/-- Elementary reciprocal-to-log inequality: `1 / r ≤ log r - log (r - 1)` for every `r ≥ 2`. -/
lemma inv_le_log_sub_log_pred {r : ℕ} (hr : 2 ≤ r) :
    (1 : ℝ) / (r : ℝ) ≤ Real.log (r : ℝ) - Real.log ((r - 1 : ℕ) : ℝ) := by
  have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1Pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRatioPos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) / (r : ℝ) := div_pos hr1Pos hrPos
  have hLog := Real.log_le_sub_one_of_pos hRatioPos
  rw [Real.log_div hr1Pos.ne' hrPos.ne'] at hLog
  have hCast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hSub : ((r - 1 : ℕ) : ℝ) / (r : ℝ) - 1 = -((1 : ℝ) / (r : ℝ)) := by
    rw [hCast]; field_simp [hrPos.ne']; ring
  linarith

/-- Telescoping harmonic-sum upper bound: `∑_{r ∈ (a, b]} 1 / r ≤ log b - log a` for `0 < a ≤ b`. -/
theorem harmonic_Ioc_le_log_sub {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ∑ r ∈ Finset.Ioc a b, (1 : ℝ) / (r : ℝ) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    have hIns : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hNotMem : k + 1 ∉ Finset.Ioc a k := by simp
    rw [hIns, Finset.sum_insert hNotMem]
    have hStep := inv_le_log_sub_log_pred (r := k + 1) (by omega)
    have hPred : k + 1 - 1 = k := by omega
    rw [hPred] at hStep
    linarith

/-- Unconditional harmonic tail bound: `∑_{r ∈ (a, b]} 1 / r ≤ log b` for all `a ≥ 1, b ≥ 1`. -/
theorem harmonic_Ioc_le_log {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∑ r ∈ Finset.Ioc a b, (1 : ℝ) / (r : ℝ) ≤ Real.log (b : ℝ) := by
  by_cases hab : a ≤ b
  · have h1 := harmonic_Ioc_le_log_sub ha hab
    have hLogA : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
    linarith
  · have hEmpty : Finset.Ioc a b = ∅ := by
      ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [hEmpty, Finset.sum_empty]
    exact Real.log_nonneg (by exact_mod_cast hb)

/-- Band-2 reciprocal-height site weight relative to `v`: `1 / r_∞(p - v)` when `R0 < r_∞(p - v) ≤ RB2`, else `0`
    (`sec4_process_odes.tex:193`, `D_k^{Band2}(v) = ∑_{w ∈ S_k, R0 < r_∞(v, w) ≤ RB2} r_∞(v, w)^{-1}`). -/
noncomputable def band2SiteWeight {n : ℕ} (R0 RB2 : ℕ) (v p : Fin n × Fin n) : ℝ :=
  let r := rInfVec (primVec ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ)))
  if R0 < r ∧ r ≤ RB2 then (1 : ℝ) / (r : ℝ) else 0

lemma band2SiteWeight_bounds {n : ℕ} {R0 RB2 : ℕ} (hR0 : 0 < R0) (v p : Fin n × Fin n) :
    0 ≤ band2SiteWeight R0 RB2 v p ∧ band2SiteWeight R0 RB2 v p ≤ (1 : ℝ) / (R0 : ℝ) := by
  unfold band2SiteWeight
  dsimp only
  split_ifs with h
  · have hR0Pos : (0 : ℝ) < (R0 : ℝ) := Nat.cast_pos.mpr hR0
    have hrGe : (R0 : ℝ) ≤ (rInfVec (primVec ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ))) : ℝ) := by
      exact_mod_cast h.1.le
    exact ⟨by positivity, one_div_le_one_div_of_le hR0Pos hrGe⟩
  · exact ⟨le_rfl, by positivity⟩

/-- Lattice line through `v` with primitive direction `d`. -/
def lineThroughPt {n : ℕ} (d : ℤ × ℤ) (v : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  latticeLinePts d (d.1 * (v.2 : ℤ) - d.2 * (v.1 : ℤ))

/-- Pointwise decomposition of `band2SiteWeight R0 RB2 v p` over canonical Band-2 lines through `v`. -/
lemma band2SiteWeight_le_sum_canonLines {n : ℕ} (R0 RB2 : ℕ) (v p : Fin n × Fin n) :
    band2SiteWeight R0 RB2 v p ≤
      ∑ r ∈ Finset.Ioc R0 RB2, ((1 : ℝ) / (r : ℝ)) *
        ∑ d ∈ canonPrimDirsOfHeight r, if p ∈ lineThroughPt d v then (1 : ℝ) else 0 := by
  unfold band2SiteWeight
  set Δ : ℤ × ℤ := ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ))
  set u := primVec Δ
  set r0 := rInfVec u
  dsimp only
  split_ifs with h
  · have hr0Pos : 0 < r0 := by omega
    have huNe : u ≠ (0, 0) := by
      intro h0
      have : r0 = 0 := by simp [r0, h0, rInfVec]
      omega
    have hΔNe : Δ ≠ (0, 0) := by
      intro h0
      have : u = (0, 0) := by simp [u, h0, primVec]
      exact huNe this
    have hPrimU : IsPrimitiveVec u := isPrimitiveVec_primVec hΔNe
    set d0 := canonDir u
    have hd0Mem : d0 ∈ canonPrimDirsOfHeight r0 := canonDir_mem_canonPrimDirsOfHeight huNe hPrimU
    have hpOnLine : p ∈ lineThroughPt d0 v := by
      unfold lineThroughPt latticeLinePts
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
      have hMul := mul_primVec_eq Δ
      have h1 : (gcdVec Δ : ℤ) * u.1 = (p.1 : ℤ) - (v.1 : ℤ) := congrArg Prod.fst hMul
      have h2 : (gcdVec Δ : ℤ) * u.2 = (p.2 : ℤ) - (v.2 : ℤ) := congrArg Prod.snd hMul
      have hgNe : (gcdVec Δ : ℤ) ≠ 0 := by
        exact_mod_cast (gcdVec_pos_of_ne_zero hΔNe).ne'
      have hDetU : (gcdVec Δ : ℤ) * (u.1 * ((p.2 : ℤ) - (v.2 : ℤ)) - u.2 * ((p.1 : ℤ) - (v.1 : ℤ))) = 0 := by
        calc (gcdVec Δ : ℤ) * (u.1 * ((p.2 : ℤ) - (v.2 : ℤ)) - u.2 * ((p.1 : ℤ) - (v.1 : ℤ)))
            = ((gcdVec Δ : ℤ) * u.1) * ((p.2 : ℤ) - (v.2 : ℤ)) -
              ((gcdVec Δ : ℤ) * u.2) * ((p.1 : ℤ) - (v.1 : ℤ)) := by ring
          _ = ((p.1 : ℤ) - (v.1 : ℤ)) * ((p.2 : ℤ) - (v.2 : ℤ)) -
              ((p.2 : ℤ) - (v.2 : ℤ)) * ((p.1 : ℤ) - (v.1 : ℤ)) := by rw [h1, h2]
          _ = 0 := by ring
      have hUZero : u.1 * ((p.2 : ℤ) - (v.2 : ℤ)) - u.2 * ((p.1 : ℤ) - (v.1 : ℤ)) = 0 :=
        (mul_eq_zero.mp hDetU).resolve_left hgNe
      dsimp only [d0, canonDir]
      split_ifs <;> linarith
    have hInner : (1 : ℝ) ≤ ∑ d ∈ canonPrimDirsOfHeight r0, if p ∈ lineThroughPt d v then (1 : ℝ) else 0 := by
      have hS := Finset.single_le_sum (f := fun d => if p ∈ lineThroughPt d v then (1 : ℝ) else 0)
        (fun d _ => by split_ifs <;> norm_num) hd0Mem
      simpa [hpOnLine] using hS
    have hOuter := Finset.single_le_sum (s := Finset.Ioc R0 RB2)
      (f := fun r : ℕ => ((1 : ℝ) / (r : ℝ)) *
        ∑ d ∈ canonPrimDirsOfHeight r, if p ∈ lineThroughPt d v then (1 : ℝ) else 0)
      (fun r _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun d _ => by split_ifs <;> norm_num))
      (Finset.mem_Ioc.mpr h)
    calc (1 : ℝ) / (r0 : ℝ)
        = ((1 : ℝ) / (r0 : ℝ)) * 1 := (mul_one _).symm
      _ ≤ ((1 : ℝ) / (r0 : ℝ)) * ∑ d ∈ canonPrimDirsOfHeight r0, if p ∈ lineThroughPt d v then (1 : ℝ) else 0 :=
          mul_le_mul_of_nonneg_left hInner (by positivity)
      _ ≤ _ := hOuter
  · exact Finset.sum_nonneg fun r _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun d _ => by split_ifs <;> norm_num)

/-- **Actual Deterministic Conditional Drift Bound for Lemma 4.5(i) (`placedWeightStepDrift_band2_le_of_lineBound`)**:
    From Lemma 4.4(ii)'s Band-2 line hit-probability bound `realHitProb(..., L_{d, v}) ≤ B_line / (r_∞(d) * n)`
    and nonemptiness of active cells, proves deterministically:
    `placedWeightStepDrift spec (band2SiteWeight R0 RB2 v) k st ≤ 4 * B_line * log(RB2) / n`! -/
theorem placedWeightStepDrift_band2_le_of_lineBound {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    {R0 RB2 : ℕ} (hR0 : 0 < R0) (hRB2 : 0 < RB2) (hn : 0 < n)
    {B_line : ℝ} (hBLine : 0 ≤ B_line) (v : Fin n × Fin n)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (hLineBound : ∀ r ∈ Finset.Ioc R0 RB2, ∀ d ∈ canonPrimDirsOfHeight r,
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
        (lineThroughPt d v) ≤ B_line / ((r : ℝ) * (n : ℝ))) :
    placedWeightStepDrift spec (band2SiteWeight R0 RB2 v) k st ≤
      (4 * B_line * Real.log (RB2 : ℝ)) / (n : ℝ) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Step 1: Bound the cell-weighted sum by the double sum over Band-2 lines via `realHitProb`.
  have hSwap : placedWeightStepDrift spec (band2SiteWeight R0 RB2 v) k st ≤
      ∑ r ∈ Finset.Ioc R0 RB2, ((1 : ℝ) / (r : ℝ)) *
        ∑ d ∈ canonPrimDirsOfHeight r,
          realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
            (lineThroughPt d v) := by
    unfold placedWeightStepDrift
    calc ∑ c ∈ spec.A_cur k, spec.pCell k c *
            ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ p ∈ st.openSet ∩ spec.cellPts c, band2SiteWeight R0 RB2 v p)
        ≤ ∑ c ∈ spec.A_cur k, spec.pCell k c *
            ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ p ∈ st.openSet ∩ spec.cellPts c,
                ∑ r ∈ Finset.Ioc R0 RB2, ((1 : ℝ) / (r : ℝ)) *
                  ∑ d ∈ canonPrimDirsOfHeight r, if p ∈ lineThroughPt d v then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun c hc => ?_
          apply mul_le_mul_of_nonneg_left _ (spec.hp0 k c hc)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum fun p _ => band2SiteWeight_le_sum_canonLines R0 RB2 v p
      _ = ∑ c ∈ spec.A_cur k, ∑ r ∈ Finset.Ioc R0 RB2, ((1 : ℝ) / (r : ℝ)) *
            ∑ d ∈ canonPrimDirsOfHeight r,
              (if (st.openSet ∩ spec.cellPts c).card = 0 then 0
               else spec.pCell k c *
                 (((lineThroughPt d v ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) /
                   ((st.openSet ∩ spec.cellPts c).card : ℝ))) := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have hcNe : (st.openSet ∩ spec.cellPts c).card ≠ 0 := hNonempty c hc
          rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
          have hMove :
              spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
                (((1 : ℝ) / (r : ℝ)) * ∑ d ∈ canonPrimDirsOfHeight r,
                  ∑ p ∈ st.openSet ∩ spec.cellPts c, if p ∈ lineThroughPt d v then (1 : ℝ) else 0)) =
              ((1 : ℝ) / (r : ℝ)) * ∑ d ∈ canonPrimDirsOfHeight r,
                (if (st.openSet ∩ spec.cellPts c).card = 0 then 0
                 else spec.pCell k c *
                   (((lineThroughPt d v ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) /
                     ((st.openSet ∩ spec.cellPts c).card : ℝ))) := by
            calc spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
                  (((1 : ℝ) / (r : ℝ)) * ∑ d ∈ canonPrimDirsOfHeight r,
                    ∑ p ∈ st.openSet ∩ spec.cellPts c, if p ∈ lineThroughPt d v then (1 : ℝ) else 0))
                = ((1 : ℝ) / (r : ℝ)) *
                    ((spec.pCell k c * (1 / ((st.openSet ∩ spec.cellPts c).card : ℝ))) *
                      ∑ d ∈ canonPrimDirsOfHeight r,
                        ∑ p ∈ st.openSet ∩ spec.cellPts c, if p ∈ lineThroughPt d v then (1 : ℝ) else 0) := by ring
              _ = ((1 : ℝ) / (r : ℝ)) * ∑ d ∈ canonPrimDirsOfHeight r,
                    (if (st.openSet ∩ spec.cellPts c).card = 0 then 0
                     else spec.pCell k c *
                       (((lineThroughPt d v ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) /
                         ((st.openSet ∩ spec.cellPts c).card : ℝ))) := by
                  congr 1; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun d _ => ?_
                  rw [ite_eq_right_iff.mpr fun h => absurd h hcNe]
                  have hCardEq :
                      (∑ p ∈ st.openSet ∩ spec.cellPts c, if p ∈ lineThroughPt d v then (1 : ℝ) else 0) =
                      ((lineThroughPt d v ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := by
                    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                    congr 1; congr 1; ext p
                    simp [Finset.mem_inter, Finset.mem_filter, and_comm]
                  rw [hCardEq]; ring
          exact hMove
      _ = ∑ r ∈ Finset.Ioc R0 RB2, ((1 : ℝ) / (r : ℝ)) *
            ∑ d ∈ canonPrimDirsOfHeight r,
              realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
                (lineThroughPt d v) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          rfl
  -- Step 2: Apply `hLineBound`, `card_canonPrimDirsOfHeight_le`, and `harmonic_Ioc_le_log`!
  calc placedWeightStepDrift spec (band2SiteWeight R0 RB2 v) k st
      ≤ ∑ r ∈ Finset.Ioc R0 RB2, ((1 : ℝ) / (r : ℝ)) *
          ∑ d ∈ canonPrimDirsOfHeight r,
            realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
              (lineThroughPt d v) := hSwap
    _ ≤ ∑ r ∈ Finset.Ioc R0 RB2, ((1 : ℝ) / (r : ℝ)) *
          ∑ _d ∈ canonPrimDirsOfHeight r, (B_line / ((r : ℝ) * (n : ℝ))) := by
        refine Finset.sum_le_sum fun r hr => ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun d hd => hLineBound r hr d hd
    _ ≤ ∑ r ∈ Finset.Ioc R0 RB2, ((4 * B_line) / (n : ℝ)) * ((1 : ℝ) / (r : ℝ)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrPos : 0 < r := lt_trans hR0 (Finset.mem_Ioc.mp hr).1
        have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrPos
        rw [Finset.sum_const, nsmul_eq_mul]
        have hCardR : ((canonPrimDirsOfHeight r).card : ℝ) ≤ 4 * (r : ℝ) := by
          exact_mod_cast card_canonPrimDirsOfHeight_le hrPos
        have h1 : ((1 : ℝ) / (r : ℝ)) * (((canonPrimDirsOfHeight r).card : ℝ) * (B_line / ((r : ℝ) * (n : ℝ)))) ≤
            ((1 : ℝ) / (r : ℝ)) * ((4 * (r : ℝ)) * (B_line / ((r : ℝ) * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hCardR (by positivity)) (by positivity)
        have hEq : ((1 : ℝ) / (r : ℝ)) * ((4 * (r : ℝ)) * (B_line / ((r : ℝ) * (n : ℝ)))) =
            ((4 * B_line) / (n : ℝ)) * ((1 : ℝ) / (r : ℝ)) := by
          field_simp [hrR.ne', hnPos.ne']
        linarith
    _ = ((4 * B_line) / (n : ℝ)) * ∑ r ∈ Finset.Ioc R0 RB2, (1 : ℝ) / (r : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ ((4 * B_line) / (n : ℝ)) * Real.log (RB2 : ℝ) :=
        mul_le_mul_of_nonneg_left (harmonic_Ioc_le_log hR0 hRB2) (by positivity)
    _ = (4 * B_line * Real.log (RB2 : ℝ)) / (n : ℝ) := by ring

/-- Concrete Section 4.4 `I_ext` Band-2 line hit-probability failure rule (Lemma 4.4(ii), `sec4_process_odes.tex:195`):
    triggers at step `k < N` iff some Band-2 primitive line `L_{d, v}` (`R0 < r_∞(d) ≤ RB2`) violates
    `realHitProb(..., L_{d, v}) ≤ B_line / (r_∞(d) * n)`. -/
def ruleExtBand2LineBound {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (R0 RB2 : ℕ) (B_line : ℝ) :
    FailureRule (FullProcessState n L_idx) N :=
  fun k pref =>
    let st := pref (Fin.last k.1)
    k.1 < N ∧ ∃ v : Fin n × Fin n, ∃ r ∈ Finset.Ioc R0 RB2, ∃ d ∈ canonPrimDirsOfHeight r,
      B_line / ((r : ℝ) * (n : ℝ)) <
        realHitProb (spec.A_cur k.1) (spec.pCell k.1)
          (fun c => st.openSet ∩ spec.cellPts c) (lineThroughPt d v)

/-- Concrete Section 4.4 Band-2 reciprocal-height sum `D_k^{Band2}(v)` on `FullProcessState` paths! -/
noncomputable def concreteBand2Sum {n N : ℕ} {L_idx : Type*}
    (R0 RB2 : ℕ) (v : Fin n × Fin n) (k : ℕ)
    (ω : Fin (N + 1) → FullProcessState n L_idx) : ℝ :=
  placedWeightSum (band2SiteWeight R0 RB2 v) k ω

/-- **Deterministic Drift Bound on `k < I_paper` for Band-2 Weights**:
    Whenever `rPaper` includes `ruleGloOpenLower spec concreteEmptyThresh` and
    `ruleExtBand2LineBound spec R0 RB2 B_line`, EVERY positive-probability path obeys
    `placedWeightStepDrift spec (band2SiteWeight R0 RB2 v) j (ω j) ≤ 4 * B_line * log(RB2) / n`
    for ALL `j < prefixStop rPaper ω`! -/
theorem concretePaperSpecFull_band2_drift_le_of_lt_I {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) {R0 RB2 : ℕ} (hR0 : 0 < R0) (hRB2 : 0 < RB2) (hn : 0 < n)
    {B_line : ℝ} (hBLine : 0 ≤ B_line)
    (rExtra : FailureRule (FullProcessState n L_idx) N) :
    let rPaper := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
                    (orFailureRule (ruleExtBand2LineBound spec R0 RB2 B_line) rExtra)
    ∀ (j : ℕ) (hj : j < N), ∀ ω,
      0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω →
      j < prefixStop rPaper ω → ∀ v : Fin n × Fin n,
      placedWeightStepDrift spec (band2SiteWeight R0 RB2 v) j
        (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) ≤
        (4 * B_line * Real.log (RB2 : ℝ)) / (n : ℝ) := by
  intro rPaper j hj ω _ hjI v
  have hNonempty : ∀ c ∈ spec.A_cur j,
      ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0 := by
    intro c hc h0
    have hEmpLe : I_emptyActive spec ω ≤ j := by
      unfold I_emptyActive
      have hEx : ∃ k' : Fin N, ∃ c' ∈ spec.A_cur k'.1,
          ((ω k'.castSucc).openSet ∩ spec.cellPts c').card = 0 := ⟨⟨j, hj⟩, c, hc, h0⟩
      rw [dif_pos hEx]
      exact Fin.le_iff_val_le_val.mp (Finset.min'_le _ (⟨j, hj⟩ : Fin N)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc, h0⟩))
    have hPaperLeEmp : prefixStop rPaper ω ≤ I_emptyActive spec ω := by
      dsimp only [rPaper]
      rw [prefixStop_orFailureRule, prefixStop_ruleGloOpenLower_eq,
          I_glo_openLowerBound_half_eq_I_emptyActive]
      exact min_le_left _ _
    omega
  have hLine : ∀ r ∈ Finset.Ioc R0 RB2, ∀ d ∈ canonPrimDirsOfHeight r,
      realHitProb (spec.A_cur j) (spec.pCell j)
        (fun c => (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c)
        (lineThroughPt d v) ≤ B_line / ((r : ℝ) * (n : ℝ)) := by
    intro r hr d hd
    by_contra hGt; push Not at hGt
    have hLe : prefixStop rPaper ω ≤ j := by
      dsimp only [rPaper]
      rw [prefixStop_orFailureRule, prefixStop_orFailureRule]
      refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
      have hFail : ruleExtBand2LineBound spec R0 RB2 B_line ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩
          (pathPrefix ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) := by
        refine ⟨hj, v, r, hr, d, hd, ?_⟩
        have hPt : pathPrefix ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ (Fin.last j) =
            ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ := by unfold pathPrefix; congr 1
        simpa [hPt] using hGt
      exact (firstFailure_le_iff _ ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).mpr
        ⟨⟨j, lt_trans hj (Nat.lt_succ_self N)⟩, le_rfl, hFail⟩
    omega
  exact placedWeightStepDrift_band2_le_of_lineBound spec j _ hR0 hRB2 hn hBLine v hNonempty hLine

/-- **Non-Early-Stopping Proof for Band-2 Drift Rule (`concretePaperSpecFull_band2_driftRule_never_earlier`)**:
    Adding `rulePlacedWeightDrift` with `μ_step = 4 * B_line * log(RB2) / n` NEVER stops earlier than
    the paper stopping time `I_paper` on any positive-probability trajectory! -/
theorem concretePaperSpecFull_band2_driftRule_never_earlier
    {n R0 RB2 : ℕ} (hn : 0 < n) (hR0 : 0 < R0) (hRB2 : 0 < RB2) (M_dir : ℕ)
    (C0 uMax eta1 : ℝ) {B_line : ℝ} (hBLine : 0 ≤ B_line)
    (rExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let rPaper := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
                    (orFailureRule (ruleExtBand2LineBound spec R0 RB2 B_line) rExtra)
    let μ_step := (4 * B_line * Real.log (RB2 : ℝ)) / (n : ℝ)
    prefixStop (orFailureRule rPaper (rulePlacedWeightDrift spec (band2SiteWeight R0 RB2) μ_step)) ω =
      prefixStop rPaper ω :=
  prefixStop_or_drift_eq_of_bound _ (band2SiteWeight R0 RB2) _
    (concretePaperSpecFull_band2_drift_le_of_lt_I _ hR0 hRB2 hn hBLine rExtra) ω hPos

/-- **Concrete Lemma 4.5(i) Bennett Tail Directly on Paper Stop `I_paper` (`concretePaperSpecFull_band2_hazard_tail`)**:
    ZERO auxiliary drift stop! Uses ONLY `I_glo` (`ruleGloOpenLower`) and `I_ext` (`ruleExtBand2LineBound`)
    to prove the conditional drift bound deterministically and apply Bennett on `I_paper`! -/
theorem concretePaperSpecFull_band2_hazard_tail
    {n R0 RB2 : ℕ} (hn : 0 < n) (hR0 : 0 < R0) (hRB2 : 0 < RB2) (M_dir : ℕ)
    (C0 uMax eta1 : ℝ) {B_line μ₀ L₀ : ℝ} (hBLine : 0 ≤ B_line) (hμ0 : 0 < μ₀)
    (hNμ : ((Nat.floor (certMass * (n : ℝ)) : ℕ) : ℝ) *
      ((4 * B_line * Real.log (RB2 : ℝ)) / (n : ℝ)) ≤ μ₀)
    (hL0 : μ₀ < L₀)
    (rExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ)))) :
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let rPaper := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
                    (orFailureRule (ruleExtBand2LineBound spec R0 RB2 B_line) rExtra)
    let I := prefixStop rPaper
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    μ.probOf (fun ω => ∃ v : Fin n × Fin n, ∃ k ≤ N, k ≤ I ω ∧
        L₀ ≤ concreteBand2Sum R0 RB2 v k ω) ≤
      ((n : ℝ) ^ 2) * Real.exp ((R0 : ℝ) * L₀ * (1 - Real.log (L₀ / μ₀))) := by
  intro N spec rPaper I μ
  have hBPos : (0 : ℝ) < (1 : ℝ) / (R0 : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hR0)
  have hμStepNN : 0 ≤ (4 * B_line * Real.log (RB2 : ℝ)) / (n : ℝ) := by
    have hLogNN : 0 ≤ Real.log (RB2 : ℝ) := Real.log_nonneg (by exact_mod_cast hRB2)
    positivity
  have hILeEmp : ∀ ω, prefixStop rPaper ω ≤ I_emptyActive spec ω := fun ω => by
    dsimp only [rPaper]
    rw [prefixStop_orFailureRule, prefixStop_ruleGloOpenLower_eq,
        I_glo_openLowerBound_half_eq_I_emptyActive]
    exact min_le_left _ _
  have hTail := concrete_placedWeight_bennett_tail spec (band2SiteWeight R0 RB2) rPaper
    hBPos (fun v p => band2SiteWeight_bounds hR0 v p) hμStepNN hμ0 hNμ hL0 hILeEmp
    (concretePaperSpecFull_band2_drift_le_of_lt_I spec hR0 hRB2 hn hBLine rExtra)
  have hCard : (Fintype.card (Fin n × Fin n) : ℝ) = (n : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  have hDiv : L₀ / ((1 : ℝ) / (R0 : ℝ)) = (R0 : ℝ) * L₀ := by
    have hR0Ne : (R0 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hR0).ne'
    field_simp [hR0Ne]
  rw [hCard, hDiv] at hTail
  exact hTail

/-- **Explicit Polynomial Tail `≤ exp(-1000 * log n)` for Lemma 4.5(i) Directly on Paper Stop `I_paper`**:
    Instantiates `B_line = 2.1 * uMax` (`sec4_process_odes.tex:195`), discharges `N * μ_step ≤ C₀ η₁ ln n`
    directly from `17 * uMax ≤ C0` and `log(RB2) ≤ η₁ log n` (ZERO free `μ_step`, ZERO extra drift stop!),
    and proves `ℙ(∃ v, ∃ k ≤ N, k ≤ I_paper ∧ 9 C₀ η₁ ln n ≤ D_k^{Band2}(v)) ≤ exp(-1000 * ln n)`! -/
theorem concretePaperSpecFull_band2_hazard_poly_tail
    {n R0 RB2 : ℕ} (hn1 : 1 < n) (hR0 : 0 < R0) (hRB2 : 0 < RB2) (M_dir : ℕ)
    {C0 uMax eta1 : ℝ} (hC0 : 20 ≤ C0) (huMax : 0 ≤ uMax) (hUMaxC0 : 17 * uMax ≤ C0)
    (hEta : 0 < eta1) (hR0Eta : 200 ≤ (R0 : ℝ) * eta1)
    (hRB2Log : Real.log (RB2 : ℝ) ≤ eta1 * Real.log (n : ℝ))
    (rExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ)))) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let rPaper := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
                    (orFailureRule (ruleExtBand2LineBound spec R0 RB2 ((21 / 10 : ℝ) * uMax)) rExtra)
    let I := prefixStop rPaper
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    μ.probOf (fun ω => ∃ v : Fin n × Fin n, ∃ k ≤ N, k ≤ I ω ∧
        9 * C0 * eta1 * Real.log (n : ℝ) ≤ concreteBand2Sum R0 RB2 v k ω) ≤
      Real.exp (-1000 * Real.log (n : ℝ)) := by
  intro hn N spec rPaper I μ
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnR1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos hnR1
  have hC0Pos : 0 < C0 := by linarith
  set μ₀ : ℝ := C0 * eta1 * Real.log (n : ℝ)
  set L₀ : ℝ := 9 * C0 * eta1 * Real.log (n : ℝ)
  have hμ0Pos : 0 < μ₀ := by positivity
  have hL0Gt : μ₀ < L₀ := by dsimp only [μ₀, L₀]; linarith
  have hMassLe2 : certMass ≤ 2 := by unfold certMass; norm_num
  have hMassNN : 0 ≤ certMass := by unfold certMass; norm_num
  have hNLe : (N : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (mul_nonneg hMassNN hnPos.le)
    nlinarith
  have hBLineNN : (0 : ℝ) ≤ (21 / 10 : ℝ) * uMax := by positivity
  have hLogRB2NN : 0 ≤ Real.log (RB2 : ℝ) := Real.log_nonneg (by exact_mod_cast hRB2)
  have hNμ : (N : ℝ) * ((4 * ((21 / 10 : ℝ) * uMax) * Real.log (RB2 : ℝ)) / (n : ℝ)) ≤ μ₀ := by
    calc (N : ℝ) * ((4 * ((21 / 10 : ℝ) * uMax) * Real.log (RB2 : ℝ)) / (n : ℝ))
        ≤ (2 * (n : ℝ)) * ((4 * ((21 / 10 : ℝ) * uMax) * Real.log (RB2 : ℝ)) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hNLe (by positivity)
      _ = (84 / 5 : ℝ) * uMax * Real.log (RB2 : ℝ) := by field_simp [hnPos.ne']; ring
      _ ≤ (84 / 5 : ℝ) * uMax * (eta1 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hRB2Log (by positivity)
      _ ≤ C0 * (eta1 * Real.log (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
      _ = μ₀ := by dsimp only [μ₀]; ring
  have hBase := concretePaperSpecFull_band2_hazard_tail hn hR0 hRB2 M_dir C0 uMax eta1
    hBLineNN hμ0Pos hNμ hL0Gt rExtra
  have hRatio : L₀ / μ₀ = 9 := by
    dsimp only [L₀, μ₀]
    field_simp [hμ0Pos.ne']
  have hLog9 : (2 : ℝ) ≤ Real.log 9 := by
    have hExp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hExp2 : Real.exp 2 < 9 := by
      have hSq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [hSq]
      nlinarith [Real.exp_pos 1]
    have hLogLt := Real.log_le_log (Real.exp_pos 2) hExp2.le
    rw [Real.log_exp] at hLogLt
    exact hLogLt
  have hOneSubLog : 1 - Real.log (L₀ / μ₀) ≤ -1 := by rw [hRatio]; linarith
  have hR0L0 : 36000 * Real.log (n : ℝ) ≤ (R0 : ℝ) * L₀ := by
    have hEq : (R0 : ℝ) * L₀ = 9 * ((R0 : ℝ) * eta1) * C0 * Real.log (n : ℝ) := by
      dsimp only [L₀]; ring
    rw [hEq]
    have hProd : 36000 ≤ 9 * ((R0 : ℝ) * eta1) * C0 := by nlinarith
    exact mul_le_mul_of_nonneg_right hProd hLogPos.le
  have hN2Eq : ((n : ℝ) ^ 2) = Real.exp (2 * Real.log (n : ℝ)) := by
    rw [show (2 : ℝ) * Real.log (n : ℝ) = Real.log (n : ℝ) + Real.log (n : ℝ) by ring,
        Real.exp_add, Real.exp_log hnPos]
    ring
  have hExpStep : (R0 : ℝ) * L₀ * (1 - Real.log (L₀ / μ₀)) ≤ -(36000 * Real.log (n : ℝ)) := by
    have hNN : 0 ≤ (R0 : ℝ) * L₀ := by positivity
    calc (R0 : ℝ) * L₀ * (1 - Real.log (L₀ / μ₀))
        ≤ (R0 : ℝ) * L₀ * (-1) := mul_le_mul_of_nonneg_left hOneSubLog hNN
      _ = -((R0 : ℝ) * L₀) := by ring
      _ ≤ -(36000 * Real.log (n : ℝ)) := by linarith
  calc μ.probOf (fun ω => ∃ v : Fin n × Fin n, ∃ k ≤ N, k ≤ I ω ∧
          9 * C0 * eta1 * Real.log (n : ℝ) ≤ concreteBand2Sum R0 RB2 v k ω)
      ≤ ((n : ℝ) ^ 2) * Real.exp ((R0 : ℝ) * L₀ * (1 - Real.log (L₀ / μ₀))) := hBase
    _ = Real.exp (2 * Real.log (n : ℝ) + (R0 : ℝ) * L₀ * (1 - Real.log (L₀ / μ₀))) := by
        rw [hN2Eq, ← Real.exp_add]
    _ ≤ Real.exp (-1000 * Real.log (n : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)

/-- **Deterministic Pointwise Hazard Domination (`band2Hazard_lt_HLowMax_of_D_le`)**:
    Whenever `D_k^{Band2}(v) ≤ 9 C₀ η₁ ln n` and `h_k^{Band2}(v) ≤ (2.1 u_max / n) * D_k^{Band2}(v)`,
    we strictly have `h_k^{Band2}(v) < concreteHLowMax C0 uMax eta1 n k` (`18.9 < 20`, `sec4_process_odes.tex:193`)! -/
theorem band2Hazard_lt_HLowMax_of_D_le {n : ℕ} (hn1 : 1 < n)
    {C0 uMax eta1 D hB2 : ℝ} (hC0 : 0 < C0) (huMax : 0 < uMax) (hEta : 0 < eta1)
    (hD : D ≤ 9 * C0 * eta1 * Real.log (n : ℝ))
    (hB2Le : hB2 ≤ (21 / 10 : ℝ) * uMax / (n : ℝ) * D) (k : ℕ) :
    hB2 < concreteHLowMax C0 uMax eta1 n k := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  unfold concreteHLowMax
  have h1 : (21 / 10 : ℝ) * uMax / (n : ℝ) * D ≤
      (21 / 10 : ℝ) * uMax / (n : ℝ) * (9 * C0 * eta1 * Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  have h2 : (21 / 10 : ℝ) * uMax / (n : ℝ) * (9 * C0 * eta1 * Real.log (n : ℝ)) <
      (20 * C0 * uMax * eta1 * Real.log (n : ℝ)) / (n : ℝ) := by
    have hEq : (21 / 10 : ℝ) * uMax / (n : ℝ) * (9 * C0 * eta1 * Real.log (n : ℝ)) =
        (189 / 10 : ℝ) * (C0 * uMax * eta1 * Real.log (n : ℝ)) / (n : ℝ) := by ring
    have hEq2 : (20 * C0 * uMax * eta1 * Real.log (n : ℝ)) / (n : ℝ) =
        (20 : ℝ) * (C0 * uMax * eta1 * Real.log (n : ℝ)) / (n : ℝ) := by ring
    rw [hEq, hEq2]
    apply div_lt_div_of_pos_right _ hnPos
    have hP : 0 < C0 * uMax * eta1 * Real.log (n : ℝ) := by positivity
    linarith
  linarith

/-! ### 4. Deterministic Cone Drift Bounds & Concrete Lemma 4.6 Tails (Low-Slope & High-Slope, ZERO Extra Stop!) -/

/-- Indicator weight of a deterministic subset `K ⊆ [0, n)²` (high-slope or low-slope cone). -/
noncomputable def subsetIndicatorWeight {n : ℕ} (K : Finset (Fin n × Fin n))
    (p : Fin n × Fin n) : ℝ :=
  if p ∈ K then 1 else 0

lemma placedWeightSum_subsetIndicator {n N : ℕ} {L_idx : Type*}
    (K : Finset (Fin n × Fin n)) (k : ℕ) (hk : k ≤ N)
    (ω : Fin (N + 1) → FullProcessState n L_idx) :
    placedWeightSum (subsetIndicatorWeight K) k ω =
      (((ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∩ K).card : ℝ) := by
  unfold placedWeightSum subsetIndicatorWeight
  rw [dif_pos hk, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1

/-- Exact identity: when active cells are nonempty, the conditional drift of `|S_k ∩ K|` equals `realHitProb(..., K)`. -/
theorem placedWeightStepDrift_subsetIndicator_eq_realHitProb {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (K : Finset (Fin n × Fin n)) (k : ℕ)
    (st : FullProcessState n L_idx)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0) :
    placedWeightStepDrift spec (subsetIndicatorWeight K) k st =
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) K := by
  unfold placedWeightStepDrift realHitProb subsetIndicatorWeight
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [if_neg (hNonempty c hc)]
  have hSumEq : (∑ p ∈ st.openSet ∩ spec.cellPts c, if p ∈ K then (1 : ℝ) else 0) =
      ((K ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; congr 1
    ext p
    simp [Finset.mem_inter, Finset.mem_filter, and_comm]
  rw [hSumEq]
  ring

/-- **Deterministic Per-Cell Cone Drift Bound (`placedWeightStepDrift_cone_le_of_cellOpen`)**
    (covers BOTH low-slope cones and high-slope cones from Section 4.4):
    from `I_glo`'s open lower bound `(1/2) * qRef k c ≤ |V_k(c)|` (`0 < qRef k c`) and `I_ext`'s
    per-cell Riccati cone bound `|K ∩ V_k(c)| ≤ κ_open * qRef k c`, proves deterministically
    `placedWeightStepDrift spec (subsetIndicatorWeight K) k st ≤ 2 * κ_open`! -/
theorem placedWeightStepDrift_cone_le_of_cellOpen {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (K : Finset (Fin n × Fin n)) (k : ℕ)
    (st : FullProcessState n L_idx) (qRef : ℕ → C → ℝ) {κ_open : ℝ} (hκ : 0 ≤ κ_open)
    (hQPos : ∀ c ∈ spec.A_cur k, 0 < qRef k c)
    (hGlo : ∀ c ∈ spec.A_cur k, (1 / 2 : ℝ) * qRef k c ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ))
    (hExt : ∀ c ∈ spec.A_cur k, ((K ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) ≤ κ_open * qRef k c) :
    placedWeightStepDrift spec (subsetIndicatorWeight K) k st ≤ 2 * κ_open := by
  have hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0 := by
    intro c hc h0
    have h1 := hGlo c hc
    rw [h0, Nat.cast_zero] at h1
    linarith [hQPos c hc]
  rw [placedWeightStepDrift_subsetIndicator_eq_realHitProb spec K k st hNonempty]
  unfold realHitProb
  calc ∑ c ∈ spec.A_cur k,
          (if (st.openSet ∩ spec.cellPts c).card = 0 then 0
           else spec.pCell k c *
             (((K ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) / ((st.openSet ∩ spec.cellPts c).card : ℝ)))
      ≤ ∑ c ∈ spec.A_cur k, spec.pCell k c * (2 * κ_open) := by
        refine Finset.sum_le_sum fun c hc => ?_
        rw [if_neg (hNonempty c hc)]
        apply mul_le_mul_of_nonneg_left _ (spec.hp0 k c hc)
        have hVPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c).card : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hNonempty c hc))
        rw [div_le_iff₀ hVPos]
        have h1 := hExt c hc
        have h2 := hGlo c hc
        have h3 : κ_open * qRef k c = (2 * κ_open) * ((1 / 2 : ℝ) * qRef k c) := by ring
        calc ((K ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ)
            ≤ (2 * κ_open) * ((1 / 2 : ℝ) * qRef k c) := h3 ▸ h1
          _ ≤ (2 * κ_open) * ((st.openSet ∩ spec.cellPts c).card : ℝ) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (∑ c ∈ spec.A_cur k, spec.pCell k c) * (2 * κ_open) := (Finset.sum_mul _ _ _).symm
    _ = 2 * κ_open := by rw [spec.hpSum k, one_mul]

/-- **Deterministic Global Cone Drift Bound (`placedWeightStepDrift_cone_le_of_globalOpen`)**
    (for high-slope cones `K(x, L)` with pairwise-disjoint active cells, `sec4_process_odes.tex:204`):
    from `I_glo`'s open lower bound `qLo k c ≤ |V_k(c)|` with `pCell k c / qLo k c ≤ W_k` and
    `I_ext`'s total open-cone bound `|K ∩ st.openSet| ≤ A_cone`, proves deterministically
    `placedWeightStepDrift spec (subsetIndicatorWeight K) k st ≤ W_k * A_cone`! -/
theorem placedWeightStepDrift_cone_le_of_globalOpen {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (K : Finset (Fin n × Fin n)) (k : ℕ)
    (st : FullProcessState n L_idx) (qLo : ℕ → C → ℝ) {W A_cone : ℝ}
    (hW : 0 ≤ W)
    (hDisjCells : ∀ c₁ ∈ spec.A_cur k, ∀ c₂ ∈ spec.A_cur k, c₁ ≠ c₂ →
      Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    (hQLoPos : ∀ c ∈ spec.A_cur k, 0 < qLo k c)
    (hGlo : ∀ c ∈ spec.A_cur k, qLo k c ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ))
    (hWeightBound : ∀ c ∈ spec.A_cur k, spec.pCell k c / qLo k c ≤ W)
    (hConeOpen : ((K ∩ st.openSet).card : ℝ) ≤ A_cone) :
    placedWeightStepDrift spec (subsetIndicatorWeight K) k st ≤ W * A_cone := by
  have hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0 := by
    intro c hc h0
    have h1 := hGlo c hc
    rw [h0, Nat.cast_zero] at h1
    linarith [hQLoPos c hc]
  rw [placedWeightStepDrift_subsetIndicator_eq_realHitProb spec K k st hNonempty]
  unfold realHitProb
  have hSumCard :
      (∑ c ∈ spec.A_cur k, (K ∩ (st.openSet ∩ spec.cellPts c)).card) ≤ (K ∩ st.openSet).card := by
    have hDisj : (spec.A_cur k : Set C).PairwiseDisjoint
        (fun c => K ∩ (st.openSet ∩ spec.cellPts c)) := by
      intro c₁ hc₁ c₂ hc₂ hne
      exact (hDisjCells c₁ hc₁ c₂ hc₂ hne).mono
        (fun p hp => (Finset.mem_inter.mp (Finset.mem_inter.mp hp).2).2)
        (fun p hp => (Finset.mem_inter.mp (Finset.mem_inter.mp hp).2).2)
    rw [← Finset.card_biUnion hDisj]
    refine Finset.card_le_card fun p hp => ?_
    rcases Finset.mem_biUnion.mp hp with ⟨c, _, hpc⟩
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hpc).1, (Finset.mem_inter.mp (Finset.mem_inter.mp hpc).2).1⟩
  have hSumCardR :
      (∑ c ∈ spec.A_cur k, ((K ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ)) ≤ ((K ∩ st.openSet).card : ℝ) := by
    exact_mod_cast hSumCard
  calc ∑ c ∈ spec.A_cur k,
          (if (st.openSet ∩ spec.cellPts c).card = 0 then 0
           else spec.pCell k c *
             (((K ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) / ((st.openSet ∩ spec.cellPts c).card : ℝ)))
      ≤ ∑ c ∈ spec.A_cur k, W * ((K ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := by
        refine Finset.sum_le_sum fun c hc => ?_
        rw [if_neg (hNonempty c hc)]
        have hVPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c).card : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hNonempty c hc))
        have hRatio : spec.pCell k c / ((st.openSet ∩ spec.cellPts c).card : ℝ) ≤ W :=
          le_trans (div_le_div_of_nonneg_left (spec.hp0 k c hc) (hQLoPos c hc) (hGlo c hc))
            (hWeightBound c hc)
        have hEq : spec.pCell k c *
            (((K ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) / ((st.openSet ∩ spec.cellPts c).card : ℝ)) =
            (spec.pCell k c / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ((K ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := by ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_right hRatio (Nat.cast_nonneg _)
    _ = W * ∑ c ∈ spec.A_cur k, ((K ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ W * ((K ∩ st.openSet).card : ℝ) := mul_le_mul_of_nonneg_left hSumCardR hW
    _ ≤ W * A_cone := mul_le_mul_of_nonneg_left hConeOpen hW

/-- Concrete Section 4.4 `I_ext` per-cell Riccati cone-open failure rule (Lemma 4.4(iv)):
    triggers iff some cone `K r` and active cell `c ∈ A_cur k` violate `|K r ∩ V_k(c)| ≤ κ_open * qRef k c`. -/
def ruleExtConeCellOpen {n N : ℕ} {C L_idx ι : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (K : ι → Finset (Fin n × Fin n))
    (qRef : ℕ → C → ℝ) (κ_open : ℝ) :
    FailureRule (FullProcessState n L_idx) N :=
  fun k pref =>
    let st := pref (Fin.last k.1)
    k.1 < N ∧ ∃ r : ι, ∃ c ∈ spec.A_cur k.1,
      κ_open * qRef k.1 c < ((K r ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ)

/-- Concrete Section 4.4 `I_ext` global cone-open failure rule (high-slope cones):
    triggers iff some cone `K r` violates `|K r ∩ st.openSet| ≤ A_cone`. -/
def ruleExtConeTotalOpen {n N : ℕ} {L_idx ι : Type*} [Fintype L_idx]
    (K : ι → Finset (Fin n × Fin n)) (A_cone : ℝ) :
    FailureRule (FullProcessState n L_idx) N :=
  fun k pref =>
    let st := pref (Fin.last k.1)
    k.1 < N ∧ ∃ r : ι, A_cone < ((K r ∩ st.openSet).card : ℝ)

/-- **Concrete Lemma 4.6 Cone-Placed Tail on Paper Stop `I_paper` (Per-Cell Riccati Form — Low-Slope & High-Slope)**:
    Uses ONLY `I_glo`'s time-dependent open lower envelope `concreteQTrackLower = (1/2) * concreteQRef`
    and `I_ext`'s per-cell Riccati cone bound `ruleExtConeCellOpen` — ZERO extra `rulePlacedWeightDrift`! -/
theorem concretePaperSpecFull_cone_placed_tail_of_cellOpen
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    {ι : Type*} [Fintype ι] (K : ι → Finset (Fin n × Fin n))
    (rExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {κ_open μ₀ K₀ : ℝ} (hκ : 0 ≤ κ_open) (hμ0 : 0 < μ₀)
    (hQRefPos : ∀ j < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
        0 < concreteQRef hn R0 M_dir RB2 C0 uMax eta1 j c)
    (hNμ : ((Nat.floor (certMass * (n : ℝ)) : ℕ) : ℝ) * (2 * κ_open) ≤ μ₀) (hK0 : μ₀ < K₀) :
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let qRef := concreteQRef hn R0 M_dir RB2 C0 uMax eta1
    let rPaper := orFailureRule (ruleGloOpenLower spec (concreteQTrackLower hn R0 M_dir RB2 C0 uMax eta1))
                    (orFailureRule (ruleExtConeCellOpen spec K qRef κ_open) rExtra)
    let I := prefixStop rPaper
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    μ.probOf (fun ω => ∃ r : ι, ∃ k : Fin (N + 1), k.1 ≤ I ω ∧
        K₀ ≤ (((ω k).placed ∩ K r).card : ℝ)) ≤
      (Fintype.card ι : ℝ) * Real.exp (K₀ * (1 - Real.log (K₀ / μ₀))) := by
  intro N spec qRef rPaper I μ
  have hQTrackPos : ∀ j < N, ∀ c ∈ spec.A_cur j,
      0 < concreteQTrackLower hn R0 M_dir RB2 C0 uMax eta1 j c := fun j hj c hc => by
    unfold concreteQTrackLower concreteQTrackLowerGen
    exact mul_pos (by norm_num) (hQRefPos j hj c hc)
  have hILeEmp : ∀ ω, prefixStop rPaper ω ≤ I_emptyActive spec ω := fun ω => by
    dsimp only [rPaper]
    rw [prefixStop_orFailureRule, prefixStop_ruleGloOpenLower_eq]
    exact le_trans (min_le_left _ _) (I_glo_openLowerBound_le_I_emptyActive_lt spec _ hQTrackPos ω)
  have hDrift : ∀ (j : ℕ) (hj : j < N), ∀ ω, 0 < μ.prob ω → j < prefixStop rPaper ω → ∀ r : ι,
      placedWeightStepDrift spec (subsetIndicatorWeight (K r)) j
        (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) ≤ 2 * κ_open := by
    intro j hj ω _ hjI r
    have hGlo : ∀ c ∈ spec.A_cur j,
        (1 / 2 : ℝ) * qRef j c ≤
          (((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card : ℝ) := by
      intro c hc
      by_contra hLt; push Not at hLt
      have hLe : prefixStop rPaper ω ≤ j := by
        dsimp only [rPaper]
        rw [prefixStop_orFailureRule]
        refine le_trans (min_le_left _ _) ?_
        have hFail : ruleGloOpenLower spec (concreteQTrackLower hn R0 M_dir RB2 C0 uMax eta1)
            ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ (pathPrefix ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) := by
          refine ⟨hj, c, hc, ?_⟩
          have hPt : pathPrefix ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ (Fin.last j) =
              ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ := by unfold pathPrefix; congr 1
          simpa [hPt, concreteQTrackLower, concreteQTrackLowerGen, qRef, concreteQRef] using hLt
        exact (firstFailure_le_iff _ ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).mpr
          ⟨⟨j, lt_trans hj (Nat.lt_succ_self N)⟩, le_rfl, hFail⟩
      omega
    have hExt : ∀ c ∈ spec.A_cur j,
        ((K r ∩ ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c)).card : ℝ) ≤
          κ_open * qRef j c := by
      intro c hc
      by_contra hGt; push Not at hGt
      have hLe : prefixStop rPaper ω ≤ j := by
        dsimp only [rPaper]
        rw [prefixStop_orFailureRule, prefixStop_orFailureRule]
        refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
        have hFail : ruleExtConeCellOpen spec K qRef κ_open
            ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ (pathPrefix ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) := by
          refine ⟨hj, r, c, hc, ?_⟩
          have hPt : pathPrefix ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ (Fin.last j) =
              ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ := by unfold pathPrefix; congr 1
          simpa [hPt] using hGt
        exact (firstFailure_le_iff _ ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).mpr
          ⟨⟨j, lt_trans hj (Nat.lt_succ_self N)⟩, le_rfl, hFail⟩
      omega
    exact placedWeightStepDrift_cone_le_of_cellOpen spec (K r) j _ qRef hκ (hQRefPos j hj) hGlo hExt
  have hTail := concrete_placedWeight_bennett_tail spec
    (fun r => subsetIndicatorWeight (K r)) rPaper zero_lt_one
    (fun r p => by unfold subsetIndicatorWeight; split_ifs <;> norm_num)
    (by positivity) hμ0 hNμ hK0 hILeEmp hDrift
  rw [div_one] at hTail
  refine le_trans (μ.probOf_mono ?_) hTail
  intro ω ⟨r, k, hkI, hCard⟩
  refine ⟨r, k.1, Nat.le_of_lt_succ k.2, hkI, ?_⟩
  rw [placedWeightSum_subsetIndicator (K r) k.1 (Nat.le_of_lt_succ k.2) ω]
  exact hCard

/-- **Concrete Lemma 4.6 Cone-Placed Tail on Paper Stop `I_paper` (Global Open-Cone Form — High-Slope Cones)**:
    Uses ONLY `I_glo`'s time-dependent open lower envelope `concreteQTrackLower` (with `pCell / qLo ≤ W`),
    `paperRefinedCellPts_disjoint`, and `I_ext`'s global cone open bound `ruleExtConeTotalOpen` —
    ZERO extra `rulePlacedWeightDrift`! -/
theorem concretePaperSpecFull_cone_placed_tail_of_globalOpen
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    {ι : Type*} [Fintype ι] (K : ι → Finset (Fin n × Fin n))
    (rExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {W A_cone μ₀ K₀ : ℝ} (hW : 0 ≤ W) (hA : 0 ≤ A_cone) (hμ0 : 0 < μ₀)
    (hQRefPos : ∀ j < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
        0 < concreteQRef hn R0 M_dir RB2 C0 uMax eta1 j c)
    (hWeightBound : ∀ j < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell j c /
          concreteQTrackLower hn R0 M_dir RB2 C0 uMax eta1 j c ≤ W)
    (hNμ : ((Nat.floor (certMass * (n : ℝ)) : ℕ) : ℝ) * (W * A_cone) ≤ μ₀) (hK0 : μ₀ < K₀) :
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let rPaper := orFailureRule (ruleGloOpenLower spec (concreteQTrackLower hn R0 M_dir RB2 C0 uMax eta1))
                    (orFailureRule (ruleExtConeTotalOpen K A_cone) rExtra)
    let I := prefixStop rPaper
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    μ.probOf (fun ω => ∃ r : ι, ∃ k : Fin (N + 1), k.1 ≤ I ω ∧
        K₀ ≤ (((ω k).placed ∩ K r).card : ℝ)) ≤
      (Fintype.card ι : ℝ) * Real.exp (K₀ * (1 - Real.log (K₀ / μ₀))) := by
  intro N spec rPaper I μ
  have hQTrackPos : ∀ j < N, ∀ c ∈ spec.A_cur j,
      0 < concreteQTrackLower hn R0 M_dir RB2 C0 uMax eta1 j c := fun j hj c hc => by
    unfold concreteQTrackLower concreteQTrackLowerGen
    exact mul_pos (by norm_num) (hQRefPos j hj c hc)
  have hILeEmp : ∀ ω, prefixStop rPaper ω ≤ I_emptyActive spec ω := fun ω => by
    dsimp only [rPaper]
    rw [prefixStop_orFailureRule, prefixStop_ruleGloOpenLower_eq]
    exact le_trans (min_le_left _ _) (I_glo_openLowerBound_le_I_emptyActive_lt spec _ hQTrackPos ω)
  have hDrift : ∀ (j : ℕ) (hj : j < N), ∀ ω, 0 < μ.prob ω → j < prefixStop rPaper ω → ∀ r : ι,
      placedWeightStepDrift spec (subsetIndicatorWeight (K r)) j
        (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) ≤ W * A_cone := by
    intro j hj ω _ hjI r
    have hDisjCells : ∀ c₁ ∈ spec.A_cur j, ∀ c₂ ∈ spec.A_cur j, c₁ ≠ c₂ →
        Disjoint (spec.cellPts c₁) (spec.cellPts c₂) := fun c₁ _ c₂ _ hne =>
      paperRefinedCellPts_disjoint hn R0 M_dir hne
    have hGlo : ∀ c ∈ spec.A_cur j,
        concreteQTrackLower hn R0 M_dir RB2 C0 uMax eta1 j c ≤
          (((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card : ℝ) := by
      intro c hc
      by_contra hLt; push Not at hLt
      have hLe : prefixStop rPaper ω ≤ j := by
        dsimp only [rPaper]
        rw [prefixStop_orFailureRule]
        refine le_trans (min_le_left _ _) ?_
        have hFail : ruleGloOpenLower spec (concreteQTrackLower hn R0 M_dir RB2 C0 uMax eta1)
            ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ (pathPrefix ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) := by
          refine ⟨hj, c, hc, ?_⟩
          have hPt : pathPrefix ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ (Fin.last j) =
              ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ := by unfold pathPrefix; congr 1
          simpa [hPt] using hLt
        exact (firstFailure_le_iff _ ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).mpr
          ⟨⟨j, lt_trans hj (Nat.lt_succ_self N)⟩, le_rfl, hFail⟩
      omega
    have hCone : ((K r ∩ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet).card : ℝ) ≤ A_cone := by
      by_contra hGt; push Not at hGt
      have hLe : prefixStop rPaper ω ≤ j := by
        dsimp only [rPaper]
        rw [prefixStop_orFailureRule, prefixStop_orFailureRule]
        refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
        have hFail : ruleExtConeTotalOpen K A_cone
            ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ (pathPrefix ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) := by
          refine ⟨hj, r, ?_⟩
          have hPt : pathPrefix ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ (Fin.last j) =
              ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ := by unfold pathPrefix; congr 1
          simpa [hPt] using hGt
        exact (firstFailure_le_iff _ ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).mpr
          ⟨⟨j, lt_trans hj (Nat.lt_succ_self N)⟩, le_rfl, hFail⟩
      omega
    exact placedWeightStepDrift_cone_le_of_globalOpen spec (K r) j _
      (concreteQTrackLower hn R0 M_dir RB2 C0 uMax eta1) hW hDisjCells (hQTrackPos j hj)
      hGlo (hWeightBound j hj) hCone
  have hTail := concrete_placedWeight_bennett_tail spec
    (fun r => subsetIndicatorWeight (K r)) rPaper zero_lt_one
    (fun r p => by unfold subsetIndicatorWeight; split_ifs <;> norm_num)
    (mul_nonneg hW hA) hμ0 hNμ hK0 hILeEmp hDrift
  rw [div_one] at hTail
  refine le_trans (μ.probOf_mono ?_) hTail
  intro ω ⟨r, k, hkI, hCard⟩
  refine ⟨r, k.1, Nat.le_of_lt_succ k.2, hkI, ?_⟩
  rw [placedWeightSum_subsetIndicator (K r) k.1 (Nat.le_of_lt_succ k.2) ω]
  exact hCard

end NoThreeInLine.Closure
