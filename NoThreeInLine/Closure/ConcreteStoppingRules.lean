import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Prob.Freedman
import NoThreeInLine.Prob.PoissonRejection
import NoThreeInLine.Process.ThreeBandProcess
import NoThreeInLine.Closure.StoppingTimes
import NoThreeInLine.Closure.Boundedness
import NoThreeInLine.Closure.PrefixStopBridge
import NoThreeInLine.Closure.ConcreteM400Witness
import NoThreeInLine.Closure.ConcretePaperProcess


/-!
# Concrete One-Step Markov Calculus, Stopped Freedman Supermartingale Bridge, and Section 4–8 Stopping Rules

Connects the self-contained three-band Markov kernel (`fullThreeBandKernel (concretePaperSpec ...)`)
directly to the canonical path filtration (`PrefixStopBridge`), exact one-step conditional drift
identities (Definition 4.1(2)–(4)), and the stopped-process Freedman concentration bound (Theorem 8.2):

1. **Exact Bernoulli Marginals (`sum_bernWeight_ite_true`, `sum_bernWeight_ite_false`)**;
2. **Exact One-Step `fullThreeBandKernel` Expectation Collapse (`fullThreeBandKernel_oneStep_expect`)**:
   combines `markovPathSpace_condExp_oneStep` with `fullThreeBandTrans` whenever `st.aborted = false`
   and all active cells are nonempty;
3. **Exact One-Step Band-1 Equalization Drift (`fullThreeBandKernel_oneStep_lineBump_prob`,
   `fullThreeBandKernel_oneStep_lineBump_eq_target`)**: proves directly on `markovPathSpace` that
   the conditional probability of advancing Band-1 line `l` (`σ_k(l) < 2`) is
   `h_real + (1 - h_real) * p_virt`, and equals `spec.targetRate k l` identically whenever
   `h_real ≤ spec.targetRate k l ≤ 1` and `h_real < 1`;
4. **Exact One-Step Sequential Site-Survival Factorization (`fullThreeBandKernel_oneStep_siteSurv_prob`)**:
   proves directly on `markovPathSpace` that the conditional survival probability of any open site
   `v ∈ st.openSet` factors as `(1 - pThinOfState spec k st v)` times its Step (1)–(3) survival probability;
5. **Stopped-Process Freedman Supermartingale Bridge (`stoppedIncrements`,
   `stopped_freedman_firstFailure_bound`)**: turns ANY pre-stopping drift (`E[ΔZ_k | ℱ_k] ≤ 0` on
   `{k < I}`) and pre-stopping jump cap (`ΔZ_k ≤ M_step` on `{k < I}`) with `ℱ_k`-measurable `{k < I}`
   into a global Freedman supermartingale tail `ℙ(∃ r, ∃ k ≤ N, k ≤ I ∧ lam ≤ Z r k) ≤ |ι| exp(-R_F)`;
6. **Concrete Prefix-Adapted `I_glo` Covering `I_emptyActive` (`ruleGloOpenLower`, `ruleGloBand1Slack`)**:
   proves `prefixStop (ruleGloOpenLower spec q_lo) = I_glo_openLowerBound spec q_lo` and wires the
   concrete four-tail abort bound directly on `fullThreeBandKernel (concretePaperSpec ...)`.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace
open NoThreeInLine.Process

/-! ### 1. Exact Single-Coordinate Marginals of `bernWeight` -/

/-- Exact marginal probability of `ω i₀ = true` under independent `Bernoulli(p)` product weight. -/
theorem sum_bernWeight_ite_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (i₀ : ι) :
    (∑ ω : ι → Bool, bernWeight p ω * (if ω i₀ = true then (1 : ℝ) else 0)) = p i₀ := by
  have hTerm : ∀ ω : ι → Bool,
      bernWeight p ω * (if ω i₀ = true then (1 : ℝ) else 0) =
        ∏ i : ι, (if ω i then p i else 1 - p i) *
          (if i = i₀ then (if ω i = true then (1 : ℝ) else 0) else 1) := by
    intro ω
    unfold bernWeight
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq' Finset.univ i₀]
    simp
  simp_rw [hTerm]
  rw [sum_boolFun_prod (fun i b =>
      (if b then p i else 1 - p i) *
        (if i = i₀ then (if b = true then (1 : ℝ) else 0) else 1))]
  have hFac : ∀ i : ι,
      ((if (true : Bool) then p i else 1 - p i) *
          (if i = i₀ then (if (true : Bool) = true then (1 : ℝ) else 0) else 1) +
       (if (false : Bool) then p i else 1 - p i) *
          (if i = i₀ then (if (false : Bool) = true then (1 : ℝ) else 0) else 1)) =
      if i = i₀ then p i else 1 := by
    intro i
    by_cases hi : i = i₀ <;> simp [hi]
  rw [Finset.prod_congr rfl fun i _ => hFac i, Finset.prod_ite_eq' Finset.univ i₀]
  simp

/-- Exact marginal probability of `ω i₀ = false` under independent `Bernoulli(p)` product weight. -/
theorem sum_bernWeight_ite_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (i₀ : ι) :
    (∑ ω : ι → Bool, bernWeight p ω * (if ω i₀ = false then (1 : ℝ) else 0)) = 1 - p i₀ := by
  have hSum : (∑ ω : ι → Bool, bernWeight p ω * (if ω i₀ = true then (1 : ℝ) else 0)) +
      (∑ ω : ι → Bool, bernWeight p ω * (if ω i₀ = false then (1 : ℝ) else 0)) = 1 := by
    rw [← Finset.sum_add_distrib]
    trans (∑ ω : ι → Bool, bernWeight p ω)
    · refine Finset.sum_congr rfl fun ω _ => ?_
      cases ω i₀ <;> simp
    · exact sum_bernWeight p
  rw [sum_bernWeight_ite_true p i₀] at hSum
  linarith

/-! ### 2. Exact One-Step Conditional Expectation Collapse on `fullThreeBandKernel` -/

/-- Exact collapse of `∑ next, fullThreeBandTrans spec k st next * f next` on any non-aborted state
    whose active cells are all nonempty! -/
theorem sum_fullThreeBandTrans_mul {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (hNotAb : st.aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (f : FullProcessState n L_idx → ℝ) :
    (∑ next : FullProcessState n L_idx, fullThreeBandTrans spec k st next * f next) =
      ∑ c ∈ spec.A_cur k,
        spec.pCell k c *
          ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
            ∑ w ∈ st.openSet ∩ spec.cellPts c,
              ∑ virtCoins : L_idx → Bool,
                bernWeight (pVirtOfState spec k st) virtCoins *
                  ∑ thinCoins : (Fin n × Fin n) → Bool,
                    bernWeight (pThinOfState spec k st) thinCoins *
                      f (stepFromCoins spec.linePts st w virtCoins thinCoins)) := by
  unfold fullThreeBandTrans
  rw [hNotAb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hNe0 : (st.openSet ∩ spec.cellPts c).card ≠ 0 := hNonempty c hc
  simp only [hNe0, ↓reduceIte]
  have hMove1 : ∀ next : FullProcessState n L_idx,
      spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ w ∈ st.openSet ∩ spec.cellPts c,
          ∑ virtCoins : L_idx → Bool,
            bernWeight (pVirtOfState spec k st) virtCoins *
              ∑ thinCoins : (Fin n × Fin n) → Bool,
                bernWeight (pThinOfState spec k st) thinCoins *
                  (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then (1 : ℝ) else 0)) * f next =
      spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ w ∈ st.openSet ∩ spec.cellPts c,
          ∑ virtCoins : L_idx → Bool,
            bernWeight (pVirtOfState spec k st) virtCoins *
              ∑ thinCoins : (Fin n × Fin n) → Bool,
                bernWeight (pThinOfState spec k st) thinCoins *
                  (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then f next else 0)) := by
    intro next
    rw [mul_assoc, mul_assoc]
    congr 1; congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_assoc]
    congr 1
    split_ifs <;> ring
  simp_rw [hMove1]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1; congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_ite_eq' Finset.univ (stepFromCoins spec.linePts st w v t)]
  simp

/-- **Exact One-Step Conditional Expectation on `markovPathSpace (fullThreeBandKernel spec)`**:
    Combines `PrefixStopBridge.markovPathSpace_condExp_oneStep` and `sum_fullThreeBandTrans_mul`! -/
theorem fullThreeBandKernel_oneStep_expect {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N)
    (f : FullProcessState n L_idx → ℝ)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0) :
    (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
        (pathFiltration (FullProcessState n L_idx) N) k
        (fun ω' => f (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) ω =
      let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
      ∑ c ∈ spec.A_cur k,
        spec.pCell k c *
          ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
            ∑ w ∈ st.openSet ∩ spec.cellPts c,
              ∑ virtCoins : L_idx → Bool,
                bernWeight (pVirtOfState spec k st) virtCoins *
                  ∑ thinCoins : (Fin n × Fin n) → Bool,
                    bernWeight (pThinOfState spec k st) thinCoins *
                      f (stepFromCoins spec.linePts st w virtCoins thinCoins)) := by
  rw [markovPathSpace_condExp_oneStep (fullThreeBandKernel spec) (initFullState n L_idx) hk f ω hFiber]
  exact sum_fullThreeBandTrans_mul spec k _ hNotAb hNonempty f

/-! ### 3. Exact One-Step Band-1 Line-Promotion Probability & Exact Equalization -/

private lemma bumpLineState_ne_self {s : Fin 3} (hs : s.1 < 2) : bumpLineState s ≠ s := by
  unfold bumpLineState
  rw [dif_pos hs]
  intro h
  have := congrArg Fin.val h
  dsimp only at this
  omega

/-- **Exact One-Step Band-1 Line-Bump Conditional Probability (`fullThreeBandKernel_oneStep_lineBump_prob`)**:
    For ANY open Band-1 line `l : L_idx` (`(st.lineState l).1 < 2`), the exact conditional
    probability under `fullThreeBandKernel spec` that `lineState l` advances at step `k + 1` is
    `h_real + (1 - h_real) * pVirtOfState spec k st l`! -/
theorem fullThreeBandKernel_oneStep_lineBump_prob {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N) (l : L_idx)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (hlOpen : ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).lineState l).1 < 2) :
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    let h_real := realHitProb (spec.A_cur k) (spec.pCell k)
      (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l)
    (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
        (pathFiltration (FullProcessState n L_idx) N) k
        (fun ω' => if (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState l = bumpLineState (st.lineState l)
          then (1 : ℝ) else 0) ω =
      h_real + (1 - h_real) * pVirtOfState spec k st l := by
  intro st h_real
  have hStep := fullThreeBandKernel_oneStep_expect spec hk
    (fun τ => if τ.lineState l = bumpLineState (st.lineState l) then (1 : ℝ) else 0)
    ω hFiber hNotAb hNonempty
  rw [hStep]
  dsimp only
  -- Evaluate the inner coin sums for each `w`!
  have hPerW : ∀ w : Fin n × Fin n,
      (∑ virtCoins : L_idx → Bool,
        bernWeight (pVirtOfState spec k st) virtCoins *
          ∑ thinCoins : (Fin n × Fin n) → Bool,
            bernWeight (pThinOfState spec k st) thinCoins *
              (if (stepFromCoins spec.linePts st w virtCoins thinCoins).lineState l =
                  bumpLineState (st.lineState l) then (1 : ℝ) else 0)) =
      if w ∈ spec.linePts l then (1 : ℝ) else pVirtOfState spec k st l := by
    intro w
    have hThinIndep : ∀ virtCoins : L_idx → Bool,
        (∑ thinCoins : (Fin n × Fin n) → Bool,
          bernWeight (pThinOfState spec k st) thinCoins *
            (if (stepFromCoins spec.linePts st w virtCoins thinCoins).lineState l =
                bumpLineState (st.lineState l) then (1 : ℝ) else 0)) =
        if (w ∈ spec.linePts l ∨ virtCoins l = true) then (1 : ℝ) else 0 := by
      intro virtCoins
      have hLineIff : ∀ thinCoins : (Fin n × Fin n) → Bool,
          ((stepFromCoins spec.linePts st w virtCoins thinCoins).lineState l =
              bumpLineState (st.lineState l)) ↔
            (w ∈ spec.linePts l ∨ virtCoins l = true) := by
        intro thinCoins
        unfold stepFromCoins
        dsimp only
        by_cases hw : w ∈ spec.linePts l
        · simp [hw]
        · by_cases hv : virtCoins l = true
          · have hOpen' : ¬ 1 < (st.lineState l).1 := by
              exact Nat.not_lt_of_ge (Nat.le_of_lt_succ (show (st.lineState l).1 < 2 from hlOpen))
            simp [hw, hv, hOpen']
          · have hNe := (bumpLineState_ne_self hlOpen).symm
            simpa [hw, hv] using hNe
      simp_rw [hLineIff]
      rw [← Finset.sum_mul, sum_bernWeight, one_mul]
    simp_rw [hThinIndep]
    by_cases hw : w ∈ spec.linePts l
    · simp only [hw, true_or, ↓reduceIte, mul_one, sum_bernWeight]
    · simp only [hw, false_or, ↓reduceIte]
      exact sum_bernWeight_ite_true (pVirtOfState spec k st) l
  have hRewriteW : ∀ c ∈ spec.A_cur k,
      spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ w ∈ st.openSet ∩ spec.cellPts c,
          ∑ virtCoins : L_idx → Bool,
            bernWeight (pVirtOfState spec k st) virtCoins *
              ∑ thinCoins : (Fin n × Fin n) → Bool,
                bernWeight (pThinOfState spec k st) thinCoins *
                  (if (stepFromCoins spec.linePts st w virtCoins thinCoins).lineState l =
                      bumpLineState (st.lineState l) then (1 : ℝ) else 0)) =
      spec.pCell k c * (((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) /
          ((st.openSet ∩ spec.cellPts c).card : ℝ)) +
      (spec.pCell k c - spec.pCell k c * (((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) /
          ((st.openSet ∩ spec.cellPts c).card : ℝ))) * pVirtOfState spec k st l := by
    intro c hc
    have hNe0 : (st.openSet ∩ spec.cellPts c).card ≠ 0 := hNonempty c hc
    have hPos : ((st.openSet ∩ spec.cellPts c).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNe0
    have hSumW : (∑ w ∈ st.openSet ∩ spec.cellPts c,
        if w ∈ spec.linePts l then (1 : ℝ) else pVirtOfState spec k st l) =
        ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) +
        (((st.openSet ∩ spec.cellPts c).card : ℝ) -
          ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ)) * pVirtOfState spec k st l := by
      have hSplit : ∀ w : Fin n × Fin n,
          (if w ∈ spec.linePts l then (1 : ℝ) else pVirtOfState spec k st l) =
            (if w ∈ spec.linePts l then (1 : ℝ) else 0) +
            (if w ∉ spec.linePts l then (1 : ℝ) else 0) * pVirtOfState spec k st l := by
        intro w; by_cases hw : w ∈ spec.linePts l <;> simp [hw]
      simp_rw [hSplit]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have hIn : (∑ w ∈ st.openSet ∩ spec.cellPts c, if w ∈ spec.linePts l then (1 : ℝ) else 0) =
          ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) := by
        rw [Finset.sum_boole]
        have hFilter : (st.openSet ∩ spec.cellPts c).filter (fun w => w ∈ spec.linePts l) =
            spec.linePts l ∩ (st.openSet ∩ spec.cellPts c) := by
          ext w
          simp [and_comm]
        rw [hFilter]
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
    simp_rw [hPerW]
    rw [hSumW]
    field_simp [hPos] <;> ring
  rw [Finset.sum_congr rfl hRewriteW, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      spec.hpSum k]
  have hRealEq : (∑ c ∈ spec.A_cur k,
      spec.pCell k c * (((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) /
        ((st.openSet ∩ spec.cellPts c).card : ℝ))) = h_real := by
    unfold h_real realHitProb
    refine Finset.sum_congr rfl fun c hc => ?_
    have hCard : (st.openSet ∩ spec.cellPts c).card ≠ 0 := hNonempty c hc
    dsimp only
    rw [if_neg hCard]
  rw [hRealEq]

/-- **Exact Equalization on `markovPathSpace (fullThreeBandKernel spec)` (Definition 4.1(3), Eq. (4.13))**:
    Whenever `h_real ≤ spec.targetRate k l ≤ 1` and `h_real < 1`, the exact one-step conditional
    promotion probability of Band-1 line `l` equals `spec.targetRate k l` identically! -/
theorem fullThreeBandKernel_oneStep_lineBump_eq_target {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N) (l : L_idx)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (hlOpen : ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).lineState l).1 < 2)
    (hLeTarget : realHitProb (spec.A_cur k) (spec.pCell k)
      (fun c => (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c) (spec.linePts l) ≤
        spec.targetRate k l)
    (hTarget1 : spec.targetRate k l ≤ 1)
    (hLt1 : realHitProb (spec.A_cur k) (spec.pCell k)
      (fun c => (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c) (spec.linePts l) < 1) :
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
        (pathFiltration (FullProcessState n L_idx) N) k
        (fun ω' => if (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState l = bumpLineState (st.lineState l)
          then (1 : ℝ) else 0) ω =
      spec.targetRate k l := by
  intro st
  rw [fullThreeBandKernel_oneStep_lineBump_prob spec hk l ω hFiber hNotAb hNonempty hlOpen]
  unfold pVirtOfState
  rw [if_pos hlOpen]
  have hReal0 : 0 ≤ realHitProb (spec.A_cur k) (spec.pCell k)
      (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) :=
    (realHitProb_bounds (spec.A_cur k) (spec.pCell k) _ _ (spec.hp0 k) (spec.hpSum k).le).1
  exact band1_virtual_hit_exact hReal0 hLeTarget hTarget1 hLt1

/-! ### 4. Exact One-Step Sequential Site-Survival Factorization (Definition 4.1(4)) -/

/-- Step (1)–(3) pre-thinning survival predicate for site `v` given `(w, virtCoins)`. -/
def survAfterStep3 {n : ℕ} {L_idx : Type*} [Fintype L_idx]
    (linePts : L_idx → Finset (Fin n × Fin n))
    (st : FullProcessState n L_idx) (w : Fin n × Fin n)
    (virtCoins : L_idx → Bool) (v : Fin n × Fin n) : Prop :=
  let realClosedPts := (Finset.univ : Finset L_idx).biUnion fun l =>
    if w ∈ linePts l ∧ st.lineState l = 1 then linePts l else ∅
  let lineAfterReal : L_idx → Fin 3 := fun l =>
    if w ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l
  let virtFired : L_idx → Prop := fun l =>
    (st.lineState l).1 < 2 ∧ w ∉ linePts l ∧ virtCoins l = true
  let nextLine : L_idx → Fin 3 := fun l =>
    if virtFired l then bumpLineState (lineAfterReal l) else lineAfterReal l
  let virtClosedPts := (Finset.univ : Finset L_idx).biUnion fun l =>
    if virtFired l ∧ nextLine l = 2 then linePts l else ∅
  v ∈ st.openSet \ (geometricBlocked st.placed w ∪ realClosedPts ∪ virtClosedPts)

/-- **Exact One-Step Sequential Site-Survival Factorization (`fullThreeBandKernel_oneStep_siteSurv_prob`)**:
    On `markovPathSpace (fullThreeBandKernel spec)`, the conditional probability that site `v`
    is open at step `k + 1` equals `(1 - pThinOfState spec k st v)` times its conditional Step (1)–(3)
    survival probability! -/
theorem fullThreeBandKernel_oneStep_siteSurv_prob {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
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
        (fun ω' => if v ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet then (1 : ℝ) else 0) ω =
      (1 - pThinOfState spec k st v) *
        ∑ c ∈ spec.A_cur k,
          spec.pCell k c *
            ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
              ∑ w ∈ st.openSet ∩ spec.cellPts c,
                ∑ virtCoins : L_idx → Bool,
                  bernWeight (pVirtOfState spec k st) virtCoins *
                    (if survAfterStep3 spec.linePts st w virtCoins v then (1 : ℝ) else 0)) := by
  intro st
  have hStep := fullThreeBandKernel_oneStep_expect spec hk
    (fun τ => if v ∈ τ.openSet then (1 : ℝ) else 0)
    ω hFiber hNotAb hNonempty
  rw [hStep]
  dsimp only
  have hInnerThin : ∀ (w : Fin n × Fin n) (virtCoins : L_idx → Bool),
      (∑ thinCoins : (Fin n × Fin n) → Bool,
        bernWeight (pThinOfState spec k st) thinCoins *
          (if v ∈ (stepFromCoins spec.linePts st w virtCoins thinCoins).openSet then (1 : ℝ) else 0)) =
      (if survAfterStep3 spec.linePts st w virtCoins v then (1 : ℝ) else 0) *
        (1 - pThinOfState spec k st v) := by
    intro w virtCoins
    have hMem : ∀ thinCoins : (Fin n × Fin n) → Bool,
        (v ∈ (stepFromCoins spec.linePts st w virtCoins thinCoins).openSet) ↔
          (survAfterStep3 spec.linePts st w virtCoins v ∧ thinCoins v = false) := by
      intro thinCoins
      unfold stepFromCoins survAfterStep3
      dsimp only
      exact Finset.mem_filter
    simp_rw [hMem]
    by_cases hS3 : survAfterStep3 spec.linePts st w virtCoins v
    · simp only [hS3, true_and, ↓reduceIte, one_mul]
      exact sum_bernWeight_ite_false (pThinOfState spec k st) v
    · simp [hS3]
  let p := 1 - pThinOfState spec k st v
  let localSum := fun w : Fin n × Fin n =>
    ∑ t : L_idx → Bool, bernWeight (pVirtOfState spec k st) t *
      (if survAfterStep3 spec.linePts st w t v then (1 : ℝ) else 0)
  have hPoint : ∀ (w : Fin n × Fin n) (virtCoins : L_idx → Bool),
      (∑ thinCoins : (Fin n × Fin n) → Bool,
        bernWeight (pThinOfState spec k st) thinCoins *
          (if v ∈ (stepFromCoins spec.linePts st w virtCoins thinCoins).openSet then (1 : ℝ) else 0)) =
        (if survAfterStep3 spec.linePts st w virtCoins v then (1 : ℝ) else 0) * p := by
    intro w t
    rw [hInnerThin]
  have hSum : ∀ w : Fin n × Fin n,
      (∑ t : L_idx → Bool, bernWeight (pVirtOfState spec k st) t *
        ∑ thinCoins : (Fin n × Fin n) → Bool,
          bernWeight (pThinOfState spec k st) thinCoins *
            (if v ∈ (stepFromCoins spec.linePts st w t thinCoins).openSet then (1 : ℝ) else 0)) =
      localSum w * p := by
    intro w
    dsimp only [localSum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hPoint]
    ring
  change (∑ c ∈ spec.A_cur k,
      spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ w ∈ st.openSet ∩ spec.cellPts c,
          ∑ t : L_idx → Bool, bernWeight (pVirtOfState spec k st) t *
            ∑ thinCoins : (Fin n × Fin n) → Bool,
              bernWeight (pThinOfState spec k st) thinCoins *
                (if v ∈ (stepFromCoins spec.linePts st w t thinCoins).openSet then (1 : ℝ) else 0))) =
    p * ∑ c ∈ spec.A_cur k,
      spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ w ∈ st.openSet ∩ spec.cellPts c, localSum w)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hW : (∑ w ∈ st.openSet ∩ spec.cellPts c,
        ∑ t : L_idx → Bool, bernWeight (pVirtOfState spec k st) t *
          ∑ thinCoins : (Fin n × Fin n) → Bool,
            bernWeight (pThinOfState spec k st) thinCoins *
              (if v ∈ (stepFromCoins spec.linePts st w t thinCoins).openSet then (1 : ℝ) else 0)) =
       (∑ w ∈ st.openSet ∩ spec.cellPts c, localSum w) * p := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => hSum w
  rw [hW]
  ring


/-! ### 5. Stopped-Process Freedman Supermartingale Bridge (Removing Global-After-Stop Circularity) -/

/-- Stopped cumulative increment process `X^I_k = ∑_{j < k} 1_{j < I} (X_{j+1} - X_j)`. -/
noncomputable def stoppedIncrements {Ω : Type*} (X : ℕ → Ω → ℝ) (I : Ω → ℕ)
    (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, if j < I ω then X (j + 1) ω - X j ω else 0

lemma stoppedIncrements_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (I : Ω → ℕ) (ω : Ω) :
    stoppedIncrements X I 0 ω = 0 := by
  simp [stoppedIncrements]

lemma stoppedIncrements_step {Ω : Type*} (X : ℕ → Ω → ℝ) (I : Ω → ℕ) (j : ℕ) (ω : Ω) :
    stoppedIncrements X I (j + 1) ω - stoppedIncrements X I j ω =
      if j < I ω then X (j + 1) ω - X j ω else 0 := by
  unfold stoppedIncrements
  rw [Finset.sum_range_succ]
  ring

/-- Before stopping (`k ≤ I ω`), `stoppedIncrements X I k ω` equals `X k ω - X 0 ω` identically! -/
lemma stoppedIncrements_eq_sub_of_le {Ω : Type*} (X : ℕ → Ω → ℝ) (I : Ω → ℕ)
    {k : ℕ} {ω : Ω} (hkI : k ≤ I ω) :
    stoppedIncrements X I k ω = X k ω - X 0 ω := by
  induction k with
  | zero => simp [stoppedIncrements]
  | succ m ih =>
    have hm : m < I ω := Nat.lt_of_succ_le hkI
    have hStep := stoppedIncrements_step X I m ω
    rw [if_pos hm] at hStep
    have hPrev := ih (Nat.le_of_lt hm)
    linarith

lemma stoppedIncrements_isMeasurable {Ω : Type*} [Fintype Ω] (ℱ : FinFiltration Ω) {N : ℕ}
    (X : ℕ → Ω → ℝ) (I : Ω → ℕ)
    (hXAdapt : ∀ k ≤ N, IsMeasurable ℱ k (X k))
    (hIAdapt : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (j < I ω))) :
    ∀ k ≤ N, IsMeasurable ℱ k (stoppedIncrements X I k) := by
  intro k hk ω₁ ω₂ hEq
  unfold stoppedIncrements
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjLt : j < k := Finset.mem_range.mp hj
  have hjN : j < N := lt_of_lt_of_le hjLt hk
  have hj1k : j + 1 ≤ k := hjLt
  have hI : decide (j < I ω₁) = decide (j < I ω₂) :=
    isMeasurable_mono (Nat.le_of_lt hjLt) (hIAdapt j hjN) ω₁ ω₂ hEq
  have hIff : j < I ω₁ ↔ j < I ω₂ := decide_eq_decide.mp hI
  have hX1 : X (j + 1) ω₁ = X (j + 1) ω₂ :=
    isMeasurable_mono hj1k (hXAdapt (j + 1) (le_trans hj1k hk)) ω₁ ω₂ hEq
  have hX0 : X j ω₁ = X j ω₂ :=
    isMeasurable_mono (Nat.le_of_lt hjLt) (hXAdapt j (le_of_lt hjN)) ω₁ ω₂ hEq
  by_cases h1 : j < I ω₁
  · have h2 : j < I ω₂ := hIff.mp h1
    rw [if_pos h1, if_pos h2, hX1, hX0]
  · have h2 : ¬ (j < I ω₂) := fun h => h1 (hIff.mpr h)
    rw [if_neg h1, if_neg h2]

/-- **Stopped-Process Freedman Family Bound (`stopped_freedman_firstFailure_bound`)**:
    Given ANY finite family `Z : ι → ℕ → Ω → ℝ` (`Z r 0 = 0`, `ℱ_k`-adapted) and ANY adapted
    stopping time `I` (`{j < I} ∈ ℱ_j`), if the supermartingale drift `E[ΔZ_r | ℱ_j] ≤ 0`,
    one-step jump cap `ΔZ_r ≤ M_step`, and cumulative predictable quadratic variation `≤ V_max`
    hold ONLY ON THE GOOD EVENT `{j < I}`, then:
    ```
      ℙ(∃ r : ι, ∃ k ≤ N, k ≤ I ∧ lam ≤ Z r k) ≤ |ι| * exp(-R_F)!
    ```
    Eliminates all post-stopping circularity in Sections 4–8! -/
theorem stopped_freedman_firstFailure_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (N : ℕ)
    (I : Ω → ℕ)
    (hIAdapt : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (j < I ω)))
    (Z : ι → ℕ → Ω → ℝ)
    {M_step V_max lam R_F : ℝ}
    (hZ0 : ∀ r : ι, ∀ ω, Z r 0 ω = 0)
    (hAdapt : ∀ r : ι, ∀ k ≤ N, IsMeasurable ℱ k (Z r k))
    (hMpos : 0 < M_step) (hVpos : 0 < V_max) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (V_max + M_step * lam / 3)) ≤ lam ^ 2)
    (hSuperGood : ∀ r : ι, ∀ j < N, ∀ ω, j < I ω →
      μ.condExp ℱ j (fun ω' => Z r (j + 1) ω' - Z r j ω') ω ≤ 0)
    (hCapGood : ∀ r : ι, ∀ j < N, ∀ ω, j < I ω →
      Z r (j + 1) ω - Z r j ω ≤ M_step)
    (hQuadGood : ∀ r : ι, ∀ k ≤ N, ∀ ω, k ≤ I ω →
      (∑ j ∈ Finset.range k,
        if j < I ω then μ.condExp ℱ j (fun ω' => (Z r (j + 1) ω' - Z r j ω') ^ 2) ω else 0) ≤ V_max) :
    μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧ lam ≤ Z r k ω) ≤
      (Fintype.card ι : ℝ) * Real.exp (-R_F) := by
  let Zs : ι → ℕ → Ω → ℝ := fun r k ω => stoppedIncrements (Z r) I k ω
  have hIndMeas : ∀ j < N, IsMeasurable ℱ j (fun ω => if j < I ω then (1 : ℝ) else 0) := by
    intro j hj ω₁ ω₂ hEq
    have hDec := hIAdapt j hj ω₁ ω₂ hEq
    have hIff : j < I ω₁ ↔ j < I ω₂ := decide_eq_decide.mp hDec
    change (if j < I ω₁ then (1 : ℝ) else 0) = (if j < I ω₂ then (1 : ℝ) else 0)
    by_cases h1 : j < I ω₁
    · rw [if_pos h1, if_pos (hIff.mp h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hIff.mpr h2))]
  have hSuperAll : ∀ r : ι, ∀ j < N, ∀ ω,
      μ.condExp ℱ j (fun ω' => Zs r (j + 1) ω' - Zs r j ω') ω ≤ 0 := by
    intro r j hj ω
    have hEqFn : (fun ω' => Zs r (j + 1) ω' - Zs r j ω') =
        (fun ω' => (if j < I ω' then (1 : ℝ) else 0) * (Z r (j + 1) ω' - Z r j ω')) := by
      funext ω'
      dsimp only [Zs]
      rw [stoppedIncrements_step]
      split_ifs <;> ring
    rw [hEqFn, μ.condExp_mul_of_measurable ℱ j (hIndMeas j hj)]
    by_cases hG : j < I ω
    · rw [if_pos hG, one_mul]
      exact hSuperGood r j hj ω hG
    · rw [if_neg hG, zero_mul]
  have hCapAll : ∀ r : ι, ∀ j < N, ∀ ω, Zs r (j + 1) ω - Zs r j ω ≤ M_step := by
    intro r j hj ω
    dsimp only [Zs]
    rw [stoppedIncrements_step]
    by_cases hG : j < I ω
    · rw [if_pos hG]; exact hCapGood r j hj ω hG
    · rw [if_neg hG]; exact hMpos.le
  have hQuadEq : ∀ r : ι, ∀ k ≤ N, ∀ ω,
      quadVar μ ℱ (Zs r) k ω =
        ∑ j ∈ Finset.range k,
          if j < I ω then μ.condExp ℱ j (fun ω' => (Z r (j + 1) ω' - Z r j ω') ^ 2) ω else 0 := by
    intro r k hk ω
    unfold quadVar
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
    have hSq : (fun ω' => (Zs r (j + 1) ω' - Zs r j ω') ^ 2) =
        (fun ω' => (if j < I ω' then (1 : ℝ) else 0) * (Z r (j + 1) ω' - Z r j ω') ^ 2) := by
      funext ω'
      dsimp only [Zs]
      rw [stoppedIncrements_step]
      split_ifs <;> ring
    rw [hSq, μ.condExp_mul_of_measurable ℱ j (hIndMeas j hjN)]
    split_ifs <;> ring
  have hFreed := thm_boundedness_freedman_family μ ℱ N Zs
    (fun r ω => stoppedIncrements_zero (Z r) I ω)
    (fun r => stoppedIncrements_isMeasurable ℱ (Z r) I (hAdapt r) hIAdapt)
    hMpos hVpos hLamPos hRatio hSuperAll hCapAll
  refine le_trans (μ.probOf_mono ?_) hFreed
  rintro ω ⟨r, k, hkN, hkI, hLam⟩
  refine ⟨r, k, hkN, ?_, ?_⟩
  · dsimp only [Zs]
    rw [stoppedIncrements_eq_sub_of_le (Z r) I hkI, hZ0 r ω, sub_zero]
    exact hLam
  · rw [hQuadEq r k hkN ω]
    exact hQuadGood r k hkN ω hkI

/-! ### 6. Concrete Prefix-Adapted Global Stopping Rules on `concretePaperSpec` -/

/-- Prefix-adapted failure rule matching `I_glo_openLowerBound` verbatim: fires at step `k < N`
    whenever some active refined cell `c ∈ spec.A_cur k` drops below `q_lo k c`. -/
def ruleGloOpenLower {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (q_lo : ℕ → C → ℝ) :
    FailureRule (FullProcessState n L_idx) N :=
  fun k pref =>
    k.1 < N ∧
      ∃ c ∈ spec.A_cur k.1, (((pref (Fin.last k.1)).openSet ∩ spec.cellPts c).card : ℝ) < q_lo k.1 c

/-- Exact identity `prefixStop (ruleGloOpenLower spec q_lo) = I_glo_openLowerBound spec q_lo`! -/
theorem prefixStop_ruleGloOpenLower_eq {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (q_lo : ℕ → C → ℝ)
    (ω : Fin (N + 1) → FullProcessState n L_idx) :
    prefixStop (ruleGloOpenLower spec q_lo) ω = I_glo_openLowerBound spec q_lo ω := by
  have hLe : ∀ m : ℕ, prefixStop (ruleGloOpenLower spec q_lo) ω ≤ m ↔
      I_glo_openLowerBound spec q_lo ω ≤ m := by
    intro m
    by_cases hm : m ≤ N
    · let mf : Fin (N + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
      have hL : prefixStop (ruleGloOpenLower spec q_lo) ω ≤ mf.1 ↔
          ∃ j ≤ mf, ruleGloOpenLower spec q_lo j (pathPrefix ω j) :=
        firstFailure_le_iff _ mf
      have hR : I_glo_openLowerBound spec q_lo ω ≤ m ↔
          ∃ k : Fin N, k.1 ≤ m ∧
            ∃ c ∈ spec.A_cur k.1, (((ω k.castSucc).openSet ∩ spec.cellPts c).card : ℝ) < q_lo k.1 c := by
        unfold I_glo_openLowerBound
        dsimp only
        set bad := (Finset.univ : Finset (Fin N)).filter fun k =>
          ∃ c ∈ spec.A_cur k.1, (((ω k.castSucc).openSet ∩ spec.cellPts c).card : ℝ) < q_lo k.1 c
        by_cases hB : bad.Nonempty
        · rw [dif_pos hB]
          constructor
          · intro hMin
            exact ⟨bad.min' hB, hMin, (Finset.mem_filter.mp (bad.min'_mem hB)).2⟩
          · rintro ⟨k, hkm, hkBad⟩
            have hkMem : k ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkBad⟩
            exact le_trans (Fin.le_iff_val_le_val.mp (bad.min'_le k hkMem)) hkm
        · rw [dif_neg hB]
          constructor
          · intro hLe'; omega
          · rintro ⟨k, _, hkBad⟩
            exact (hB ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkBad⟩⟩).elim
      rw [show m = mf.1 from rfl, hL, hR]
      constructor
      · rintro ⟨j, hjm, hjN, c, hc, hLt⟩
        refine ⟨⟨j.1, hjN⟩, Fin.le_iff_val_le_val.mp hjm, c, hc, ?_⟩
        simpa [pathPrefix] using hLt
      · rintro ⟨k, hkm, c, hc, hLt⟩
        refine ⟨k.castSucc, Fin.le_iff_val_le_val.mpr hkm, k.2, c, hc, ?_⟩
        have hPref : pathPrefix ω k.castSucc (Fin.last k.castSucc.1) = ω k.castSucc := by
          unfold pathPrefix
          congr 1
        rw [hPref]
        exact hLt
    · have h1 : prefixStop (ruleGloOpenLower spec q_lo) ω ≤ N + 1 := by
        unfold prefixStop firstFailure
        dsimp only
        split_ifs with h
        · exact Nat.le_of_lt ((Finset.min' _ h).2)
        · exact le_rfl
      have h2 : I_glo_openLowerBound spec q_lo ω ≤ N + 1 := by
        unfold I_glo_openLowerBound
        dsimp only
        split_ifs with h
        · exact Nat.le_succ_of_le (Nat.le_of_lt ((Finset.min' _ h).2))
        · exact le_rfl
      have hm1 : N + 1 ≤ m := by omega
      exact ⟨fun _ => le_trans h2 hm1, fun _ => le_trans h1 hm1⟩
  exact le_antisymm ((hLe _).mpr le_rfl) ((hLe _).mp le_rfl)

/-- Prefix-adapted Band-1 equalizer slack rule: fires at `k < N` whenever any open Band-1 line
    `l` (`(st.lineState l).1 < 2`) violates `h_real ≤ spec.targetRate k l` or `h_real = 1`!
    Before this rule triggers, `fullThreeBandKernel_oneStep_lineBump_eq_target` guarantees exact
    one-step equalization `ℙ(bump(l) | ℱ_k) = spec.targetRate k l` for EVERY open Band-1 line! -/
def ruleGloBand1Slack {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) :
    FailureRule (FullProcessState n L_idx) N :=
  fun k pref =>
    let st := pref (Fin.last k.1)
    k.1 < N ∧
      ∃ l : L_idx, (st.lineState l).1 < 2 ∧
        (spec.targetRate k.1 l <
            realHitProb (spec.A_cur k.1) (spec.pCell k.1)
              (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) ∨
         1 ≤ realHitProb (spec.A_cur k.1) (spec.pCell k.1)
              (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l))

/-- Union of two prefix-adapted `FailureRule`s produces the exact minimum of their stopping times. -/
def orFailureRule {S : Type*} {N : ℕ} (r₁ r₂ : FailureRule S N) : FailureRule S N :=
  fun k pref => r₁ k pref ∨ r₂ k pref

theorem prefixStop_orFailureRule {S : Type*} {N : ℕ} (r₁ r₂ : FailureRule S N)
    (ω : Fin (N + 1) → S) :
    prefixStop (orFailureRule r₁ r₂) ω = min (prefixStop r₁ ω) (prefixStop r₂ ω) := by
  have hLe : ∀ m : ℕ, prefixStop (orFailureRule r₁ r₂) ω ≤ m ↔
      min (prefixStop r₁ ω) (prefixStop r₂ ω) ≤ m := by
    intro m
    by_cases hm : m ≤ N
    · let mf : Fin (N + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
      rw [show m = mf.1 from rfl, min_le_iff]
      unfold prefixStop
      rw [firstFailure_le_iff, firstFailure_le_iff, firstFailure_le_iff]
      constructor
      · rintro ⟨j, hjm, h1 | h2⟩
        · left; exact ⟨j, hjm, h1⟩
        · right; exact ⟨j, hjm, h2⟩
      · rintro (⟨j, hjm, h1⟩ | ⟨j, hjm, h2⟩)
        · exact ⟨j, hjm, Or.inl h1⟩
        · exact ⟨j, hjm, Or.inr h2⟩
    · have hB : ∀ r : FailureRule S N, prefixStop r ω ≤ N + 1 := by
        intro r; unfold prefixStop firstFailure; dsimp only
        split_ifs with h
        · exact Nat.le_of_lt (Finset.min' _ h).2
        · exact le_rfl
      have hm1 : N + 1 ≤ m := by omega
      exact ⟨fun _ => le_trans (min_le_left _ _) (le_trans (hB r₁) hm1),
             fun _ => le_trans (hB _) hm1⟩
  exact le_antisymm ((hLe _).mpr le_rfl) ((hLe _).mp le_rfl)

/-- **Concrete Section 4.1–4.2 Four-Tail Abort Inequality on `concretePaperSpec`**:
    For ANY prefix-adapted failure rules `(rExt, rGloExtra, rCon, rStk)` on the concrete Section 4.1–4.2
    refined process `concretePaperSpec`, combining the `< 1/2` empty-cell detector (`concreteEmptyThresh`,
    proved identically equal to `I_emptyActive`) with `ruleGloBand1Slack` and `rGloExtra` (which carries
    the actual Section 4.3 time-dependent tracking bounds `q(t_k, C)`) yields a strictly adapted global
    stopping time `I` (`{k < I} ∈ ℱ_k`) whose four first-failure probabilities unconditionally bound the
    `N`-step abort probability of `fullThreeBandKernel (concretePaperSpec ...)` with ZERO `hNoAbort`
    and ZERO `hGloCoversEmpty`! -/
theorem concretePaperSpec_prob_abort_le_four_tails
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (hLowMax : ℕ → ℝ) (pSub : ℕ → (Fin n × Fin n) → ℝ)
    (rExt rGloExtra rCon rStk :
      FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ)))) :
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpec hn R0 M_dir RB2 hLowMax pSub
    let rGlo := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
                  (orFailureRule (ruleGloBand1Slack spec) rGloExtra)
    let I_ext := prefixStop rExt
    let I_glo := prefixStop rGlo
    let I_con := prefixStop rCon
    let I_stk := prefixStop rStk
    let I := globalStop I_ext I_glo I_con I_stk
    let μ := markovPathSpace (fullThreeBandKernel spec)
      (initFullState n (PaperBand1LineIdx n R0)) N
    μ.probOf (fun ω => (ω (Fin.last N)).aborted = true) ≤
      μ.probOf (fun ω => I_ext ω ≤ N ∧ I_ext ω = I ω) +
      μ.probOf (fun ω => I_glo ω ≤ N ∧ I_glo ω = I ω) +
      μ.probOf (fun ω => I_con ω ≤ N ∧ I_con ω = I ω) +
      μ.probOf (fun ω => I_stk ω ≤ N ∧ I_stk ω = I ω) := by
  intro N spec rGlo I_ext I_glo I_con I_stk I μ
  have hAbLeEmpty := prob_abort_le_prob_I_emptyActive (N := N) spec
  have hEmptyLeI : μ.probOf (fun ω => I_emptyActive spec ω ≤ N) ≤
      μ.probOf (fun ω => I ω ≤ N) := by
    apply μ.probOf_mono
    intro ω hE
    have hGloLeOpen : I_glo ω ≤ I_glo_openLowerBound spec concreteEmptyThresh ω := by
      dsimp only [I_glo, rGlo]
      rw [prefixStop_orFailureRule, prefixStop_ruleGloOpenLower_eq]
      exact min_le_left _ _
    have hOpenEqEmp : I_glo_openLowerBound spec concreteEmptyThresh ω = I_emptyActive spec ω :=
      concretePaperSpec_emptyThresh_eq_empty hn R0 M_dir RB2 hLowMax pSub ω
    exact le_trans (globalStop_le_glo I_ext I_glo I_con I_stk ω)
      (le_trans hGloLeOpen (hOpenEqEmp ▸ hE))
  have hUnion := prob_globalStop_le_union μ I_ext I_glo I_con I_stk N
  exact le_trans hAbLeEmpty (le_trans hEmptyLeI hUnion)

end NoThreeInLine.Closure
