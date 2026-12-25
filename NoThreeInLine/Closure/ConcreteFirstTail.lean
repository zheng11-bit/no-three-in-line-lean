import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Prob.Freedman
import NoThreeInLine.Prob.PoissonRejection
import NoThreeInLine.Process.ThreeBandProcess
import NoThreeInLine.Closure.StoppingTimes
import NoThreeInLine.Closure.PrefixStopBridge
import NoThreeInLine.Closure.ConcreteM400Witness
import NoThreeInLine.Closure.ConcretePaperProcess
import NoThreeInLine.Closure.ConcreteStoppingRules

/-!
# First Substantive Concrete First-Failure Tail on `markovPathSpace (fullThreeBandKernel (concretePaperSpec ...))`

Proves the **first genuine, assumption-free substantive concentration tail directly on the concrete
Section 4.1 three-band Markov path space** `markovPathSpace (fullThreeBandKernel (concretePaperSpec ...))`,
with **ZERO `sorry`, ZERO `native_decide`, ZERO `hNoAbort`, and ZERO external tail hypotheses**:

1. **Pairwise Disjointness of Parallel Section 4.1 Band-1 Lines (`paperBand1Line_disjoint_of_same_dir`)**
   and concrete Section 4.1 parallel intercept blocks `paperBand1Block n R0 M_dir d b`;
2. **Exact All-`θ ∈ ℝ` Poisson Chernoff MGF Domination (`fullThreeBandKernel_oneStep_parallelBlock_mgf_le`)**:
   For ANY pairwise-disjoint Band-1 line block `S` and EVERY `θ ∈ ℝ` (BOTH upper `θ > 0` AND lower `θ < 0`),
   before the prefix-adapted stopping time `I` (covering active-cell nonemptiness, Band-1 equalizer slack,
   and `targetRate ≤ 1`), the exact conditional MGF of the one-step Band-1 promotion count `ΔB_S` satisfies:
   ```
   E[exp(θ · ΔB_S) | ℱ_k] ≤ exp((exp θ - 1) · ∑_{l ∈ S, σ_k(l) < 2} spec.targetRate k l)
   ```
   proved cleanly via `bernWeight` product factorization, pairwise disjointness of parallel lines,
   and exact Band-1 equalization (`band1_virtual_hit_exact`);
3. **Ville / Chernoff Exponential Supermartingale Maximal Inequality (`exp_chernoff_supermartingale_max`)**
   and elementary lower-tail calculus `exp(-u) - 1 + u ≤ u^2 / 2` (`exp_neg_sub_one_add_le_half_sq`);
4. **Two-Sided Concrete Band-1 Parallel-Block First-Failure Tail (`concretePaperSpec_band1_blocks_twoSided_tail`)**:
   On `markovPathSpace (fullThreeBandKernel (concretePaperSpec hn R0 M_dir RB2 hLowMax pSub))`,
   proves that the probability that ANY parallel Band-1 intercept block `(d, b)` deviates by `≥ a`
   above OR below its exact predictable compensator `B_pred ≤ V` at or before `I` is at most
   `2 * |ι| * exp(-a^2 / (2 * (V + a / 3)))`!

## Exact Remaining Gaps Toward Zero-Parameter `ConcretePaperProcessTailObligations`
- **Band-1 / `I_glo` remaining link**: connect `B_act - B_pred` (proved here) + open-site survival drift
  (`fullThreeBandKernel_oneStep_siteSurv_prob`) to the continuum ODE trajectory (`Band1ODE.lean`) and
  show `h_real ≤ concreteTargetRate ≤ 1` (Section 4.3–4.4, Lemma 4.5, Proposition 4.6).
- **`I_con` (Band-2 & Band-3 density / Kim–Vu frozen coupling, Section 5 & 7)**: instantiate
  `FrozenCoupling.lean` on the concrete `fullThreeBandKernel` step law.
- **`I_stk` (Band-2/3 cross-deletion & subchain stacking, Section 6 & 8)**: bind `Boundedness.lean`'s
  `upper_barrier_freedman_full_decomp` to the concrete `stopped_freedman_firstFailure_bound` on `concretePaperSpec`.
- **`I_ext` (Band-3 rare extension / collinearity cap, Section 3 & 6)**: bind `TwoStepKernel.lean` &
  `ConeAndFourCycle.lean` to concrete lattice counts on `concretePaperSpec`.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace
open NoThreeInLine.Process NoThreeInLine.Continuum

/-! ### 1. Pairwise Disjointness of Parallel Section 4.1 Band-1 Lines & Intercept Blocks -/

/-- Distinct Section 4.1 Band-1 lines sharing the same direction `d` are pairwise disjoint in `Fin n × Fin n`! -/
theorem paperBand1Line_disjoint_of_same_dir {n R0 : ℕ}
    {l₁ l₂ : PaperBand1LineIdx n R0} (hDir : l₁.dir = l₂.dir) (hne : l₁ ≠ l₂) :
    Disjoint (latticeLinePts (n := n) l₁.dir l₁.toLatticeIntercept)
      (latticeLinePts (n := n) l₂.dir l₂.toLatticeIntercept) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 := (paperBand1Line_mem_iff l₁ p).mp hp1
  have h2 := (paperBand1Line_mem_iff l₂ p).mp hp2
  have hInt : l₁.paperIntercept = l₂.paperIntercept := by
    rw [← h1, ← h2, hDir]
  apply hne
  apply Subtype.ext
  exact Prod.ext hDir hInt

/-- Concrete Section 4.1 parallel Band-1 intercept block `B_{d, b}`: all canonical Band-1 lattice lines
    in direction `d : PaperBand1DirIdx R0` whose intercept lies in band `b` (`⌊M_dir * ξ / n⌋ = b`). -/
noncomputable def paperBand1Block (n R0 M_dir : ℕ) (d : PaperBand1DirIdx R0) (b : ℤ) :
    Finset (PaperBand1LineIdx n R0) :=
  Finset.univ.filter fun l => l.dir = d.1 ∧ Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ) = b

theorem paperBand1Block_pairwise_disjoint (n R0 M_dir : ℕ) (d : PaperBand1DirIdx R0) (b : ℤ) :
    ∀ l₁ ∈ paperBand1Block n R0 M_dir d b, ∀ l₂ ∈ paperBand1Block n R0 M_dir d b, l₁ ≠ l₂ →
      Disjoint (latticeLinePts (n := n) l₁.dir l₁.toLatticeIntercept)
        (latticeLinePts (n := n) l₂.dir l₂.toLatticeIntercept) := by
  intro l₁ h1 l₂ h2 hne
  have hd1 : l₁.dir = d.1 := (Finset.mem_filter.mp h1).2.1
  have hd2 : l₂.dir = d.1 := (Finset.mem_filter.mp h2).2.1
  exact paperBand1Line_disjoint_of_same_dir (hd1.trans hd2.symm) hne

/-! ### 2. Exact Product Factorization of `bernWeight` Over Arbitrary Subsets -/

/-- Exact product expectation over any subset `S : Finset ι` under independent `Bernoulli(p)` weights:
    `∑ ω, bernWeight p ω * ∏ i ∈ S, f i (ω i) = ∏ i ∈ S, (p i * f i true + (1 - p i) * f i false)`. -/
theorem sum_bernWeight_prod_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (S : Finset ι) (f : ι → Bool → ℝ) :
    (∑ ω : ι → Bool, bernWeight p ω * ∏ i ∈ S, f i (ω i)) =
      ∏ i ∈ S, (p i * f i true + (1 - p i) * f i false) := by
  have hTerm : ∀ ω : ι → Bool,
      bernWeight p ω * ∏ i ∈ S, f i (ω i) =
        ∏ i : ι, (if ω i then p i else 1 - p i) * (if i ∈ S then f i (ω i) else 1) := by
    intro ω
    unfold bernWeight
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_mem Finset.univ S (fun i => f i (ω i)), Finset.univ_inter]
  simp_rw [hTerm]
  rw [sum_boolFun_prod (fun i b =>
      (if b then p i else 1 - p i) * (if i ∈ S then f i b else 1))]
  have hFac : ∀ i : ι,
      ((if (true : Bool) then p i else 1 - p i) * (if i ∈ S then f i true else 1) +
       (if (false : Bool) then p i else 1 - p i) * (if i ∈ S then f i false else 1)) =
      if i ∈ S then (p i * f i true + (1 - p i) * f i false) else 1 := by
    intro i
    by_cases hi : i ∈ S <;> simp [hi]
  rw [Finset.prod_congr rfl fun i _ => hFac i, Finset.prod_ite_mem Finset.univ S, Finset.univ_inter]

/-! ### 3. Concrete Band-1 Line-Promotion Process & Exact All-`θ` Poisson Chernoff MGF Bound -/

/-- Exact Band-1 total line-state sum `B_act S k ω = ∑ l ∈ S, ((ω k).lineState l).1` at step `k ≤ N`. -/
noncomputable def band1BlockCount {n N : ℕ} {L_idx : Type*} [Fintype L_idx]
    (S : Finset L_idx) (k : ℕ) (ω : Fin (N + 1) → FullProcessState n L_idx) : ℝ :=
  if h : k ≤ N then ∑ l ∈ S, (((ω ⟨k, Nat.lt_succ_of_le h⟩).lineState l).1 : ℝ) else 0

/-- Exact one-step Band-1 line-promotion increment `ΔB_S(st, next)` on block `S`. -/
noncomputable def blockLineJump {n : ℕ} {L_idx : Type*} [Fintype L_idx]
    (S : Finset L_idx) (st next : FullProcessState n L_idx) : ℝ :=
  ∑ l ∈ S, if (st.lineState l).1 < 2 ∧ next.lineState l = bumpLineState (st.lineState l)
    then (1 : ℝ) else 0

/-- Exact one-step predictable Band-1 target-rate sum on open lines of block `S`:
    `Q_S(spec, k, st) = ∑_{l ∈ S, σ_k(l) < 2} spec.targetRate k l`. -/
noncomputable def blockOpenTargetSum {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (S : Finset L_idx) (k : ℕ)
    (st : FullProcessState n L_idx) : ℝ :=
  ∑ l ∈ S, if (st.lineState l).1 < 2 then spec.targetRate k l else 0

/-- Exact cumulative predictable Band-1 target-rate compensator `B_pred(S, k, ω)`. -/
noncomputable def band1BlockPred {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (S : Finset L_idx) (k : ℕ)
    (ω : Fin (N + 1) → FullProcessState n L_idx) : ℝ :=
  ∑ j ∈ Finset.range k,
    if hj : j < N then blockOpenTargetSum spec S j (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) else 0

/-- Prefix-adapted rule enforcing `spec.targetRate k l ≤ 1` on open Band-1 lines (so equalization is exact). -/
def ruleGloTargetLeOne {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) : FailureRule (FullProcessState n L_idx) N :=
  fun k pref =>
    let st := pref (Fin.last k.1)
    k.1 < N ∧ ∃ l : L_idx, (st.lineState l).1 < 2 ∧ 1 < spec.targetRate k.1 l

private lemma bumpLineState_val {s : Fin 3} (hs : s.1 < 2) :
    (bumpLineState s).1 = s.1 + 1 := by
  unfold bumpLineState
  rw [dif_pos hs]

private lemma stepFromCoins_lineState_jump {n : ℕ} {L_idx : Type*} [Fintype L_idx]
    (linePts : L_idx → Finset (Fin n × Fin n))
    (st : FullProcessState n L_idx) (w : Fin n × Fin n)
    (virtCoins : L_idx → Bool) (thinCoins : (Fin n × Fin n) → Bool) (l : L_idx) :
    let next := stepFromCoins linePts st w virtCoins thinCoins
    ((next.lineState l).1 : ℝ) - ((st.lineState l).1 : ℝ) =
      if (st.lineState l).1 < 2 ∧ next.lineState l = bumpLineState (st.lineState l)
        then (1 : ℝ) else 0 := by
  intro next
  have hNextDef : next.lineState l =
      if (st.lineState l).1 < 2 ∧ w ∉ linePts l ∧ virtCoins l = true then
        bumpLineState (if w ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l)
      else (if w ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l) := rfl
  by_cases hOpen : (st.lineState l).1 < 2
  · by_cases hw : w ∈ linePts l
    · have hEq : next.lineState l = bumpLineState (st.lineState l) := by
        rw [hNextDef]; simp [hw]
      rw [if_pos ⟨hOpen, hEq⟩, hEq, bumpLineState_val hOpen]
      push_cast; ring
    · by_cases hv : virtCoins l = true
      · have hOpen' : ¬ 1 < (st.lineState l).1 := Nat.not_lt_of_ge (Nat.le_of_lt_succ hOpen)
        have hEq : next.lineState l = bumpLineState (st.lineState l) := by
          rw [hNextDef]; simp [hOpen', hw, hv]
        rw [if_pos ⟨hOpen, hEq⟩, hEq, bumpLineState_val hOpen]
        push_cast; ring
      · have hEq : next.lineState l = st.lineState l := by
          rw [hNextDef]; simp [hw, hv]
        have hNe : bumpLineState (st.lineState l) ≠ st.lineState l := by
          intro h
          have hv' := congrArg Fin.val h
          rw [bumpLineState_val hOpen] at hv'; omega
        rw [hEq, if_neg (fun h => hNe h.2.symm)]
        ring
  · have hEq : next.lineState l = st.lineState l := by
      rw [hNextDef, if_neg (fun h => hOpen h.1)]
      by_cases hw : w ∈ linePts l
      · rw [if_pos hw]; unfold bumpLineState; rw [dif_neg hOpen]
        apply Fin.ext
        change (2 : ℕ) = (st.lineState l).1
        have hv : (st.lineState l).1 < 3 := (st.lineState l).2
        omega
      · rw [if_neg hw]
    rw [hEq, if_neg (fun h => hOpen h.1)]
    ring

private lemma stepFromCoins_blockLineJump_eq_sub {n : ℕ} {L_idx : Type*} [Fintype L_idx]
    (linePts : L_idx → Finset (Fin n × Fin n))
    (S : Finset L_idx) (st : FullProcessState n L_idx) (w : Fin n × Fin n)
    (virtCoins : L_idx → Bool) (thinCoins : (Fin n × Fin n) → Bool) :
    let next := stepFromCoins linePts st w virtCoins thinCoins
    (∑ l ∈ S, ((next.lineState l).1 : ℝ)) - (∑ l ∈ S, ((st.lineState l).1 : ℝ)) =
      blockLineJump S st next := by
  intro next
  rw [← Finset.sum_sub_distrib]
  unfold blockLineJump
  exact Finset.sum_congr rfl fun l _ => stepFromCoins_lineState_jump linePts st w virtCoins thinCoins l

private lemma div_one_add_mul_le (p lam : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hPos : 0 < 1 + p * lam) :
    lam / (1 + p * lam) ≤ lam := by
  rw [div_le_iff₀ hPos]
  have : 0 ≤ p * (lam * lam) := mul_nonneg hp0 (mul_self_nonneg lam)
  nlinarith

/-- **EXACT ALL-`θ ∈ ℝ` POISSON CHERNOFF ONE-STEP MGF BOUND (`fullThreeBandKernel_oneStep_parallelBlock_mgf_le`)**:
    For ANY pairwise-disjoint Band-1 line block `S` and EVERY real parameter `θ ∈ ℝ` (both upper `θ > 0`
    and lower `θ < 0`!), the exact conditional exponential moment of the one-step promotion count
    `ΔB_S` under `fullThreeBandKernel spec` is dominated by the Poisson MGF `exp((exp θ - 1) * Q_S)`! -/
theorem fullThreeBandKernel_oneStep_parallelBlock_mgf_le
    {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N)
    (S : Finset L_idx)
    (hDisj : ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₁ ≠ l₂ → Disjoint (spec.linePts l₁) (spec.linePts l₂))
    (θ : ℝ)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (hSlack : ∀ l ∈ S, ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).lineState l).1 < 2 →
      realHitProb (spec.A_cur k) (spec.pCell k)
        (fun c => (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c)
        (spec.linePts l) ≤ spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k)
        (fun c => (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c)
        (spec.linePts l) < 1) :
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
        (pathFiltration (FullProcessState n L_idx) N) k
        (fun ω' => Real.exp (θ * ((∑ l ∈ S, ((ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState l).1 : ℝ) -
                                  (∑ l ∈ S, ((st.lineState l).1 : ℝ))))) ω ≤
      Real.exp ((Real.exp θ - 1) * blockOpenTargetSum spec S k st) := by
  intro st
  rw [fullThreeBandKernel_oneStep_expect spec hk
    (fun s => Real.exp (θ * ((∑ l ∈ S, ((s.lineState l).1 : ℝ)) -
                             (∑ l ∈ S, ((st.lineState l).1 : ℝ)))))
    ω hFiber hNotAb hNonempty]
  dsimp only
  set S_open : Finset L_idx := S.filter fun l => (st.lineState l).1 < 2
  set lam : ℝ := Real.exp θ - 1
  set pV : L_idx → ℝ := pVirtOfState spec k st
  have hPVBd : ∀ l, 0 ≤ pV l ∧ pV l ≤ 1 := fun l => pVirtOfState_bounds spec k st l
  have hFacPos : ∀ l, 0 < 1 + pV l * lam := by
    intro l
    have hEq : 1 + pV l * lam = (1 - pV l) * 1 + pV l * Real.exp θ := by dsimp only [lam]; ring
    rw [hEq]
    have hExpPos : 0 < Real.exp θ := Real.exp_pos θ
    have h0 := (hPVBd l).1
    have h1 := (hPVBd l).2
    by_cases hp0 : pV l = 0
    · rw [hp0]; norm_num
    · have hpPos : 0 < pV l := lt_of_le_of_ne h0 (Ne.symm hp0)
      nlinarith
  set P : ℝ := ∏ l ∈ S_open, (1 + pV l * lam)
  have hPPos : 0 < P := Finset.prod_pos fun l _ => hFacPos l
  -- Step 1: Evaluate the inner (virtCoins, thinCoins) expectation for each fixed chosen site `w`!
  have hPerW : ∀ w : Fin n × Fin n,
      (∑ virtCoins : L_idx → Bool, bernWeight pV virtCoins *
        ∑ thinCoins : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thinCoins *
          Real.exp (θ * ((∑ l ∈ S, (((stepFromCoins spec.linePts st w virtCoins thinCoins).lineState l).1 : ℝ)) -
                         (∑ l ∈ S, ((st.lineState l).1 : ℝ))))) =
      P * (1 + ∑ l ∈ S_open, (if w ∈ spec.linePts l then (1 : ℝ) else 0) *
        ((1 - pV l) * lam / (1 + pV l * lam))) := by
    intro w
    have hThin : ∀ virtCoins : L_idx → Bool,
        (∑ thinCoins : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thinCoins *
          Real.exp (θ * ((∑ l ∈ S, (((stepFromCoins spec.linePts st w virtCoins thinCoins).lineState l).1 : ℝ)) -
                         (∑ l ∈ S, ((st.lineState l).1 : ℝ))))) =
        ∏ l ∈ S_open, (if w ∈ spec.linePts l ∨ virtCoins l = true then Real.exp θ else 1) := by
      intro virtCoins
      have hConst : ∀ thinCoins : (Fin n × Fin n) → Bool,
          Real.exp (θ * ((∑ l ∈ S, (((stepFromCoins spec.linePts st w virtCoins thinCoins).lineState l).1 : ℝ)) -
                         (∑ l ∈ S, ((st.lineState l).1 : ℝ)))) =
          ∏ l ∈ S_open, (if w ∈ spec.linePts l ∨ virtCoins l = true then Real.exp θ else 1) := by
        intro thinCoins
        rw [stepFromCoins_blockLineJump_eq_sub]
        unfold blockLineJump
        have hSumOpen : (∑ l ∈ S,
            if (st.lineState l).1 < 2 ∧
              (stepFromCoins spec.linePts st w virtCoins thinCoins).lineState l = bumpLineState (st.lineState l)
            then (1 : ℝ) else 0) =
            ∑ l ∈ S_open, if w ∈ spec.linePts l ∨ virtCoins l = true then (1 : ℝ) else 0 := by
          dsimp only [S_open]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hOpen : (st.lineState l).1 < 2
          · simp only [hOpen, true_and, ↓reduceIte]
            have hIff : ((stepFromCoins spec.linePts st w virtCoins thinCoins).lineState l =
                bumpLineState (st.lineState l)) ↔ (w ∈ spec.linePts l ∨ virtCoins l = true) := by
              unfold stepFromCoins; dsimp only
              by_cases hw : w ∈ spec.linePts l
              · simp [hw]
              · by_cases hv : virtCoins l = true
                · have hOpen' : ¬ 1 < (st.lineState l).1 :=
                    Nat.not_lt_of_ge (Nat.le_of_lt_succ hOpen)
                  simp [hw, hv, hOpen']
                · have hNe : bumpLineState (st.lineState l) ≠ st.lineState l := by
                    intro h; have hv' := congrArg Fin.val h; rw [bumpLineState_val hOpen] at hv'; omega
                  simpa [hw, hv] using hNe.symm
            simp only [hIff]
          · simp [hOpen]
        rw [hSumOpen, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun l _ => ?_
        by_cases hHit : w ∈ spec.linePts l ∨ virtCoins l = true <;> simp [hHit]
      simp_rw [hConst]
      rw [← Finset.sum_mul, sum_bernWeight, one_mul]
    simp_rw [hThin]
    rw [sum_bernWeight_prod_subset pV S_open
      (fun l b => if w ∈ spec.linePts l ∨ b = true then Real.exp θ else 1)]
    have hProdSimp : (∏ l ∈ S_open,
        (pV l * (if w ∈ spec.linePts l ∨ (true : Bool) = true then Real.exp θ else 1) +
         (1 - pV l) * (if w ∈ spec.linePts l ∨ (false : Bool) = true then Real.exp θ else 1))) =
        ∏ l ∈ S_open, (if w ∈ spec.linePts l then Real.exp θ else 1 + pV l * lam) := by
      refine Finset.prod_congr rfl fun l _ => ?_
      by_cases hw : w ∈ spec.linePts l <;> dsimp only [lam] <;> simp [hw] <;> ring
    rw [hProdSimp]
    -- Use pairwise disjointness of `S_open` to collapse the product!
    by_cases hEx : ∃ l0 ∈ S_open, w ∈ spec.linePts l0
    · rcases hEx with ⟨l0, hl0, hw0⟩
      have hUniq : ∀ l ∈ S_open, w ∈ spec.linePts l ↔ l = l0 := by
        intro l hl
        constructor
        · intro hwl
          by_contra hne
          exact Finset.disjoint_left.mp
            (hDisj l (Finset.mem_filter.mp hl).1 l0 (Finset.mem_filter.mp hl0).1 hne) hwl hw0
        · rintro rfl; exact hw0
      have hSum1 : (∑ l ∈ S_open, (if w ∈ spec.linePts l then (1 : ℝ) else 0) *
            ((1 - pV l) * lam / (1 + pV l * lam))) = (1 - pV l0) * lam / (1 + pV l0 * lam) := by
        rw [Finset.sum_eq_single l0]
        · simp [hw0]
        · intro l hl hne
          have hNot : w ∉ spec.linePts l := fun hw' => hne ((hUniq l hl).mp hw')
          simp [hNot]
        · intro hNot; exact absurd hl0 hNot
      rw [hSum1]
      have hProdSplit : (∏ l ∈ S_open, (if w ∈ spec.linePts l then Real.exp θ else 1 + pV l * lam)) =
          Real.exp θ * ∏ l ∈ S_open.erase l0, (1 + pV l * lam) := by
        rw [← Finset.mul_prod_erase S_open _ hl0, if_pos hw0]
        congr 1
        refine Finset.prod_congr rfl fun l hl => ?_
        have hne : l ≠ l0 := (Finset.mem_erase.mp hl).1
        have hlS : l ∈ S_open := (Finset.mem_erase.mp hl).2
        have hNot : w ∉ spec.linePts l := fun hw' => hne ((hUniq l hlS).mp hw')
        rw [if_neg hNot]
      have hPSplit : P = (1 + pV l0 * lam) * ∏ l ∈ S_open.erase l0, (1 + pV l * lam) :=
        (Finset.mul_prod_erase S_open _ hl0).symm
      rw [hProdSplit, hPSplit]
      have hDen : 1 + pV l0 * lam ≠ 0 := (hFacPos l0).ne'
      have hId : (1 + pV l0 * lam) * (1 + (1 - pV l0) * lam / (1 + pV l0 * lam)) = Real.exp θ := by
        field_simp [hDen]
        dsimp only [lam]; ring
      calc Real.exp θ * ∏ l ∈ S_open.erase l0, (1 + pV l * lam)
          = ((1 + pV l0 * lam) * (1 + (1 - pV l0) * lam / (1 + pV l0 * lam))) *
              ∏ l ∈ S_open.erase l0, (1 + pV l * lam) := by rw [hId]
        _ = (1 + pV l0 * lam) * (∏ l ∈ S_open.erase l0, (1 + pV l * lam)) *
              (1 + (1 - pV l0) * lam / (1 + pV l0 * lam)) := by ring
    · push Not at hEx
      have hProdP : (∏ l ∈ S_open, (if w ∈ spec.linePts l then Real.exp θ else 1 + pV l * lam)) = P :=
        Finset.prod_congr rfl fun l hl => if_neg (hEx l hl)
      have hSum0 : (∑ l ∈ S_open, (if w ∈ spec.linePts l then (1 : ℝ) else 0) *
            ((1 - pV l) * lam / (1 + pV l * lam))) = 0 :=
        Finset.sum_eq_zero fun l hl => by simp [hEx l hl]
      rw [hProdP, hSum0, add_zero, mul_one]
  have hStep1 :
      (∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ w ∈ st.openSet ∩ spec.cellPts c,
          ∑ virtCoins : L_idx → Bool, bernWeight (pVirtOfState spec k st) virtCoins *
            ∑ thinCoins : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thinCoins *
              Real.exp (θ * ((∑ l ∈ S, (((stepFromCoins spec.linePts st w virtCoins thinCoins).lineState l).1 : ℝ)) -
                (∑ l ∈ S, ((st.lineState l).1 : ℝ)))))) =
      ∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ w ∈ st.openSet ∩ spec.cellPts c,
          P * (1 + ∑ l ∈ S_open, (if w ∈ spec.linePts l then (1 : ℝ) else 0) *
            ((1 - pV l) * lam / (1 + pV l * lam)))) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1; congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    exact hPerW w
  rw [hStep1]
  -- Step 2: Average over `c ∈ spec.A_cur k` and `w ∈ st.openSet ∩ spec.cellPts c`!
  have hAvg : (∑ c ∈ spec.A_cur k, spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ w ∈ st.openSet ∩ spec.cellPts c,
          P * (1 + ∑ l ∈ S_open, (if w ∈ spec.linePts l then (1 : ℝ) else 0) *
            ((1 - pV l) * lam / (1 + pV l * lam))))) =
      P * (1 + ∑ l ∈ S_open,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) *
          ((1 - pV l) * lam / (1 + pV l * lam))) := by
    have hPerC : ∀ c ∈ spec.A_cur k,
        spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c,
            P * (1 + ∑ l ∈ S_open, (if w ∈ spec.linePts l then (1 : ℝ) else 0) *
              ((1 - pV l) * lam / (1 + pV l * lam)))) =
        P * (spec.pCell k c + ∑ l ∈ S_open,
          (spec.pCell k c * (((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) /
            ((st.openSet ∩ spec.cellPts c).card : ℝ))) *
          ((1 - pV l) * lam / (1 + pV l * lam))) := by
      intro c hc
      have hNe0 : (st.openSet ∩ spec.cellPts c).card ≠ 0 := hNonempty c hc
      have hCardNe : ((st.openSet ∩ spec.cellPts c).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNe0
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_comm]
      have hSwap : (∑ l ∈ S_open, ∑ w ∈ st.openSet ∩ spec.cellPts c,
            (if w ∈ spec.linePts l then (1 : ℝ) else 0) * ((1 - pV l) * lam / (1 + pV l * lam))) =
          ∑ l ∈ S_open, ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) *
            ((1 - pV l) * lam / (1 + pV l * lam)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        have hFilt : (st.openSet ∩ spec.cellPts c).filter (fun w => w ∈ spec.linePts l) =
            spec.linePts l ∩ (st.openSet ∩ spec.cellPts c) := by
          ext w; simp [and_comm]
        rw [← Finset.sum_mul, Finset.sum_boole, hFilt]
      rw [hSwap]
      have hDist : spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          (P * (((st.openSet ∩ spec.cellPts c).card : ℝ) +
            ∑ l ∈ S_open, ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) *
              ((1 - pV l) * lam / (1 + pV l * lam))))) =
          P * (spec.pCell k c * (((st.openSet ∩ spec.cellPts c).card : ℝ) /
              ((st.openSet ∩ spec.cellPts c).card : ℝ)) +
            ∑ l ∈ S_open,
              (spec.pCell k c * (((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) /
                ((st.openSet ∩ spec.cellPts c).card : ℝ))) *
              ((1 - pV l) * lam / (1 + pV l * lam))) := by
        set aC : ℝ := ((st.openSet ∩ spec.cellPts c).card : ℝ)
        calc spec.pCell k c * ((1 / aC) * (P * (aC +
              ∑ l ∈ S_open, ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) *
                ((1 - pV l) * lam / (1 + pV l * lam)))))
            = P * (spec.pCell k c * (1 / aC) * aC +
                (spec.pCell k c * (1 / aC)) *
                  ∑ l ∈ S_open, ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) *
                    ((1 - pV l) * lam / (1 + pV l * lam))) := by ring
          _ = P * (spec.pCell k c * (aC / aC) +
                ∑ l ∈ S_open,
                  (spec.pCell k c * (((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) / aC)) *
                    ((1 - pV l) * lam / (1 + pV l * lam))) := by
              congr 1; rw [Finset.mul_sum]; congr 1
              · ring
              · refine Finset.sum_congr rfl fun l _ => by ring
      rw [hDist, div_self hCardNe, mul_one]
    rw [Finset.sum_congr rfl hPerC, ← Finset.mul_sum, Finset.sum_add_distrib, spec.hpSum k, Finset.sum_comm]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    unfold realHitProb
    refine Finset.sum_congr rfl fun c hc => ?_
    exact (ite_eq_right_iff.mpr fun h0 => absurd h0 (hNonempty c hc)).symm
  rw [hAvg]
  -- Step 3: Apply `div_one_add_mul_le` and `1 + x ≤ exp x` + exact Band-1 equalization!
  have hPLe : P ≤ Real.exp (∑ l ∈ S_open, pV l * lam) := by
    rw [Real.exp_sum]
    change ∏ l ∈ S_open, (1 + pV l * lam) ≤ ∏ l ∈ S_open, Real.exp (pV l * lam)
    induction S_open using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (by linarith [Real.add_one_le_exp (pV a * lam)]) ih
        (Finset.prod_nonneg fun l _ => (hFacPos l).le) (Real.exp_pos _).le
  have hSumLe : 1 + ∑ l ∈ S_open,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) *
          ((1 - pV l) * lam / (1 + pV l * lam)) ≤
      Real.exp (∑ l ∈ S_open,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) *
          (1 - pV l) * lam) := by
    have hTermLe : ∑ l ∈ S_open,
          realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) *
            ((1 - pV l) * lam / (1 + pV l * lam)) ≤
        ∑ l ∈ S_open,
          realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) *
            (1 - pV l) * lam := by
      refine Finset.sum_le_sum fun l _ => ?_
      have hReal0 : 0 ≤ realHitProb (spec.A_cur k) (spec.pCell k)
          (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) :=
        (realHitProb_bounds (spec.A_cur k) (spec.pCell k) _ _ (spec.hp0 k) (spec.hpSum k).le).1
      have hOneSub : 0 ≤ 1 - pV l := by linarith [(hPVBd l).2]
      have hDiv := div_one_add_mul_le (pV l) lam (hPVBd l).1 (hPVBd l).2 (hFacPos l)
      have hMul : (1 - pV l) * (lam / (1 + pV l * lam)) ≤ (1 - pV l) * lam :=
        mul_le_mul_of_nonneg_left hDiv hOneSub
      have hEq1 : (1 - pV l) * lam / (1 + pV l * lam) = (1 - pV l) * (lam / (1 + pV l * lam)) := by ring
      rw [hEq1, mul_assoc]
      exact mul_le_mul_of_nonneg_left hMul hReal0
    linarith [Real.add_one_le_exp (∑ l ∈ S_open,
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) *
        (1 - pV l) * lam)]
  have hBracketNN : 0 ≤ 1 + ∑ l ∈ S_open,
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) *
        ((1 - pV l) * lam / (1 + pV l * lam)) := by
    have hLhsNN : 0 ≤ P * (1 + ∑ l ∈ S_open,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) *
          ((1 - pV l) * lam / (1 + pV l * lam))) := by
      rw [← hAvg]
      refine Finset.sum_nonneg fun c hc => mul_nonneg (spec.hp0 k c hc) ?_
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => ?_)
      rw [← hPerW w]
      refine Finset.sum_nonneg fun v _ => mul_nonneg
        (bernWeight_nonneg (fun l => (hPVBd l).1) (fun l => (hPVBd l).2) v) ?_
      refine Finset.sum_nonneg fun t _ => mul_nonneg
        (bernWeight_nonneg (fun u => (pThinOfState_bounds spec k st u).1)
          (fun u => (pThinOfState_bounds spec k st u).2) t) (Real.exp_pos _).le
    nlinarith
  have hExpEq : (∑ l ∈ S_open, pV l * lam) +
      (∑ l ∈ S_open,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) *
          (1 - pV l) * lam) =
      lam * blockOpenTargetSum spec S k st := by
    rw [← Finset.sum_add_distrib]
    unfold blockOpenTargetSum
    rw [← Finset.sum_filter (s := S) (p := fun l => (st.lineState l).1 < 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlS : l ∈ S := (Finset.mem_filter.mp hl).1
    have hlOpen : (st.lineState l).1 < 2 := (Finset.mem_filter.mp hl).2
    have hSl := hSlack l hlS hlOpen
    have hReal0 : 0 ≤ realHitProb (spec.A_cur k) (spec.pCell k)
        (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) :=
      (realHitProb_bounds (spec.A_cur k) (spec.pCell k) _ _ (spec.hp0 k) (spec.hpSum k).le).1
    have hEqTarget : realHitProb (spec.A_cur k) (spec.pCell k)
        (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) +
      (1 - realHitProb (spec.A_cur k) (spec.pCell k)
        (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l)) * pV l = spec.targetRate k l := by
      dsimp only [pV]; unfold pVirtOfState; rw [if_pos hlOpen]
      exact band1_virtual_hit_exact hReal0 hSl.1 hSl.2.1 hSl.2.2
    calc pV l * lam + realHitProb (spec.A_cur k) (spec.pCell k)
          (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) * (1 - pV l) * lam
        = lam * (realHitProb (spec.A_cur k) (spec.pCell k)
            (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) +
          (1 - realHitProb (spec.A_cur k) (spec.pCell k)
            (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l)) * pV l) := by ring
      _ = lam * spec.targetRate k l := by rw [hEqTarget]
  calc P * (1 + ∑ l ∈ S_open,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) *
          ((1 - pV l) * lam / (1 + pV l * lam)))
      ≤ Real.exp (∑ l ∈ S_open, pV l * lam) *
        Real.exp (∑ l ∈ S_open,
          realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) *
            (1 - pV l) * lam) :=
        mul_le_mul hPLe hSumLe hBracketNN (Real.exp_pos _).le
    _ = Real.exp ((∑ l ∈ S_open, pV l * lam) +
          ∑ l ∈ S_open,
            realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) *
              (1 - pV l) * lam) := (Real.exp_add _ _).symm
    _ = Real.exp (lam * blockOpenTargetSum spec S k st) := by rw [hExpEq]

/-! ### 4. Ville / Chernoff Exponential Supermartingale Maximal Inequality (Both Tails) -/

/-- Elementary lower-tail quadratic bound: `exp (-u) - 1 + u ≤ u ^ 2 / 2` for all `u ≥ 0`. -/
lemma exp_neg_sub_one_add_le_half_sq {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) - 1 + u ≤ u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hCont : ContinuousOn g (Set.Ici 0) :=
    (((continuous_const.sub continuous_id).add ((continuous_pow 2).div_const 2)).sub
      (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hg0 : g 0 = 0 := by simp [g]
  have hDeriv : ∀ x : ℝ, 0 < x → HasDerivAt g (x - 1 + Real.exp (-x)) x := by
    intro x _
    have h1 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
      ((hasDerivAt_pow 2 x).div_const 2)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_id x).neg.exp
    have hSub : HasDerivAt g (0 - 1 + (2 : ℕ) * x ^ (2 - 1) / 2 - Real.exp (-x) * (-1)) x := by
      have hEqFn : g = ((fun _ : ℝ => (1 : ℝ)) - id + (fun t : ℝ => t ^ 2 / 2)) -
          (fun t : ℝ => Real.exp (-t)) := by
        ext t; simp [g]
      rw [hEqFn]
      exact h1.sub h2
    convert hSub using 1
    norm_num
    ring
  have hNonneg : ∀ x : ℝ, 0 < x → 0 ≤ x - 1 + Real.exp (-x) := by
    intro x _
    linarith [Real.add_one_le_exp (-x)]
  have hgPos : 0 ≤ g u :=
    nonneg_of_hasDerivAt_nonneg_Ici hCont hDeriv hNonneg hg0 hu
  dsimp only [g] at hgPos
  linarith

/-- **General Stopped Exponential Chernoff Supermartingale Maximal Inequality (`exp_chernoff_supermartingale_max`)**:
    Given adapted process `X : ℕ → Ω → ℝ` (`X 0 = 0`), adapted nonnegative increments `W : ℕ → Ω → ℝ`,
    adapted stopping time `I`, and parameter `θ ∈ ℝ`, `psi ≥ 0` such that on `{j < I}`,
    `E[exp(θ (X_{j+1} - X_j)) | ℱ_j] ≤ exp(psi * W_j)`, then for EVERY `a > 0, V > 0, c : ℝ` with
    `∀ k ≤ N, ∀ ω, k ≤ I ω → E_hit k ω → c ≤ θ * X k ω - psi * ∑_{j<k} W j ω`:
    `ℙ(∃ k ≤ N, k ≤ I ω ∧ E_hit k ω) ≤ exp(-c)`! -/
theorem exp_chernoff_supermartingale_max {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (N : ℕ)
    (I : Ω → ℕ) (hIAdapt : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (j < I ω)))
    (X : ℕ → Ω → ℝ) (W : ℕ → Ω → ℝ)
    (hX0 : ∀ ω, X 0 ω = 0)
    (hXAdapt : ∀ k ≤ N, IsMeasurable ℱ k (X k))
    (hWAdapt : ∀ j < N, IsMeasurable ℱ j (W j))
    (E_hit : ℕ → Ω → Prop)
    (hEAdapt : ∀ k ≤ N, IsMeasurable ℱ k (fun ω => decide (E_hit k ω)))
    (θ psi c : ℝ)
    (hMGF : ∀ j < N, ∀ ω, j < I ω →
      μ.condExp ℱ j (fun ω' => Real.exp (θ * (X (j + 1) ω' - X j ω'))) ω ≤
        Real.exp (psi * W j ω))
    (hHitBd : ∀ k ≤ N, ∀ ω, k ≤ I ω → E_hit k ω →
      c ≤ θ * X k ω - psi * ∑ j ∈ Finset.range k, W j ω) :
    μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧ E_hit k ω) ≤ Real.exp (-c) := by
  let stopped : ℕ → Ω → Prop := fun j ω => ∃ i ≤ j, i ≤ I ω ∧ E_hit i ω
  have hStopAdapt : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (stopped j ω)) := by
    intro j hj ω₁ ω₂ hEq
    apply decide_eq_decide.mpr
    have hIff : ∀ i ≤ j, (i ≤ I ω₁ ∧ E_hit i ω₁) ↔ (i ≤ I ω₂ ∧ E_hit i ω₂) := by
      intro i hij
      have hE : E_hit i ω₁ ↔ E_hit i ω₂ :=
        decide_eq_decide.mp (isMeasurable_mono hij (hEAdapt i (le_trans hij hj.le)) ω₁ ω₂ hEq)
      have hILe : i ≤ I ω₁ ↔ i ≤ I ω₂ := by
        have hLt : ∀ m < i, m < I ω₁ ↔ m < I ω₂ := fun m hm =>
          decide_eq_decide.mp (isMeasurable_mono (le_trans hm.le hij)
            (hIAdapt m (lt_of_lt_of_le hm (le_trans hij hj.le))) ω₁ ω₂ hEq)
        constructor <;> intro h <;> by_contra hNot <;> push Not at hNot
        · exact lt_irrefl (I ω₂) ((hLt (I ω₂) hNot).mp (by omega))
        · exact lt_irrefl (I ω₁) ((hLt (I ω₁) hNot).mpr (by omega))
      exact ⟨fun ⟨a, b⟩ => ⟨hILe.mp a, hE.mp b⟩, fun ⟨a, b⟩ => ⟨hILe.mpr a, hE.mpr b⟩⟩
    exact ⟨fun ⟨i, hij, hi⟩ => ⟨i, hij, (hIff i hij).mp hi⟩,
           fun ⟨i, hij, hi⟩ => ⟨i, hij, (hIff i hij).mpr hi⟩⟩
  let act : ℕ → Ω → Prop := fun j ω => j < I ω ∧ ¬ stopped j ω
  have hActAdapt : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (act j ω)) := by
    intro j hj ω₁ ω₂ hEq
    apply decide_eq_decide.mpr
    have h1 := decide_eq_decide.mp (hIAdapt j hj ω₁ ω₂ hEq)
    have h2 := decide_eq_decide.mp (hStopAdapt j hj ω₁ ω₂ hEq)
    exact ⟨fun ⟨a, b⟩ => ⟨h1.mp a, fun h => b (h2.mpr h)⟩,
           fun ⟨a, b⟩ => ⟨h1.mpr a, fun h => b (h2.mp h)⟩⟩
  let dY : ℕ → Ω → ℝ := fun j ω => if act j ω then X (j + 1) ω - X j ω else 0
  let dW : ℕ → Ω → ℝ := fun j ω => if act j ω then W j ω else 0
  let Y : ℕ → Ω → ℝ := fun k ω => ∑ j ∈ Finset.range k, dY j ω
  let Ws : ℕ → Ω → ℝ := fun k ω => ∑ j ∈ Finset.range k, dW j ω
  let M : ℕ → Ω → ℝ := fun k ω => Real.exp (θ * Y k ω - psi * Ws k ω)
  have hMAdapt : ∀ k ≤ N, IsMeasurable ℱ k (M k) := by
    intro k hk ω₁ ω₂ hEq
    have hYEq : Y k ω₁ = Y k ω₂ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjLt : j < k := Finset.mem_range.mp hj
      have hjN : j < N := lt_of_lt_of_le hjLt hk
      have hA : act j ω₁ ↔ act j ω₂ :=
        decide_eq_decide.mp (isMeasurable_mono hjLt.le (hActAdapt j hjN) ω₁ ω₂ hEq)
      have hX1 := isMeasurable_mono hjLt (hXAdapt (j + 1) (le_trans hjLt hk)) ω₁ ω₂ hEq
      have hX0 := isMeasurable_mono hjLt.le (hXAdapt j (le_of_lt hjN)) ω₁ ω₂ hEq
      dsimp only [dY]
      by_cases h1 : act j ω₁
      · rw [if_pos h1, if_pos (hA.mp h1), hX1, hX0]
      · rw [if_neg h1, if_neg (mt hA.mpr h1)]
    have hWEq : Ws k ω₁ = Ws k ω₂ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjLt : j < k := Finset.mem_range.mp hj
      have hjN : j < N := lt_of_lt_of_le hjLt hk
      have hA : act j ω₁ ↔ act j ω₂ :=
        decide_eq_decide.mp (isMeasurable_mono hjLt.le (hActAdapt j hjN) ω₁ ω₂ hEq)
      have hWj := isMeasurable_mono hjLt.le (hWAdapt j hjN) ω₁ ω₂ hEq
      dsimp only [dW]
      by_cases h1 : act j ω₁
      · rw [if_pos h1, if_pos (hA.mp h1), hWj]
      · rw [if_neg h1, if_neg (mt hA.mpr h1)]
    dsimp only [M]; rw [hYEq, hWEq]
  have hStep : ∀ j < N, μ.expect (M (j + 1)) ≤ μ.expect (M j) := by
    intro j hj
    have hMk1 : ∀ ω, M (j + 1) ω = (M j ω * Real.exp (-psi * dW j ω)) * Real.exp (θ * dY j ω) := by
      intro ω
      dsimp only [M, Y, Ws]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hMeasPre : IsMeasurable ℱ j (fun ω => M j ω * Real.exp (-psi * dW j ω)) := by
      intro ω₁ ω₂ hEq
      have h1 := hMAdapt j hj.le ω₁ ω₂ hEq
      have hA : act j ω₁ ↔ act j ω₂ := decide_eq_decide.mp (hActAdapt j hj ω₁ ω₂ hEq)
      have hWj := hWAdapt j hj ω₁ ω₂ hEq
      have hdW : dW j ω₁ = dW j ω₂ := by
        dsimp only [dW]
        by_cases ha : act j ω₁
        · rw [if_pos ha, if_pos (hA.mp ha), hWj]
        · rw [if_neg ha, if_neg (mt hA.mpr ha)]
      dsimp only
      rw [h1, hdW]
    have hExpEq : μ.expect (M (j + 1)) =
        μ.expect (fun ω => (M j ω * Real.exp (-psi * dW j ω)) *
          μ.condExp ℱ j (fun ω' => Real.exp (θ * dY j ω')) ω) := by
      rw [show M (j + 1) = _ from funext hMk1]
      exact (μ.expect_mul_condExp ℱ j hMeasPre _).symm
    rw [hExpEq]
    apply μ.expect_mono
    intro ω
    have hPreNN : 0 ≤ M j ω * Real.exp (-psi * dW j ω) := by dsimp only [M]; positivity
    have hCondLe : μ.condExp ℱ j (fun ω' => Real.exp (θ * dY j ω')) ω ≤ Real.exp (psi * dW j ω) := by
      by_cases ha : act j ω
      · have hFibEq : μ.condExp ℱ j (fun ω' => Real.exp (θ * dY j ω')) ω =
            μ.condExp ℱ j (fun ω' => Real.exp (θ * (X (j + 1) ω' - X j ω'))) ω := by
          unfold FinProbSpace.condExp
          by_cases hf : μ.fiberProb ℱ j ω = 0
          · simp [hf]
          · rw [if_neg hf, if_neg hf]
            congr 1
            refine Finset.sum_congr rfl fun ω' _ => ?_
            by_cases hH : ℱ.hist j ω' = ℱ.hist j ω
            · have ha' : act j ω' := (decide_eq_decide.mp (hActAdapt j hj ω' ω hH)).mpr ha
              simp only [hH, ↓reduceIte, dY, if_pos ha']
            · simp [hH]
        rw [hFibEq]
        dsimp only [dW]; rw [if_pos ha]
        exact hMGF j hj ω ha.1
      · have hFib1 : μ.condExp ℱ j (fun ω' => Real.exp (θ * dY j ω')) ω ≤ 1 := by
          unfold FinProbSpace.condExp
          by_cases hf : μ.fiberProb ℱ j ω = 0
          · simp [hf]
          · rw [if_neg hf]
            have hSum : (∑ ω', if ℱ.hist j ω' = ℱ.hist j ω then μ.prob ω' * Real.exp (θ * dY j ω') else 0) =
                μ.fiberProb ℱ j ω := by
              unfold FinProbSpace.fiberProb
              refine Finset.sum_congr rfl fun ω' _ => ?_
              by_cases hH : ℱ.hist j ω' = ℱ.hist j ω
              · have ha' : ¬ act j ω' := mt (decide_eq_decide.mp (hActAdapt j hj ω' ω hH)).mp ha
                simp only [hH, ↓reduceIte, dY, if_neg ha', mul_zero, Real.exp_zero, mul_one]
              · simp [hH]
            rw [hSum, div_self hf]
        dsimp only [dW]; rw [if_neg ha, mul_zero, Real.exp_zero]
        exact hFib1
    calc (M j ω * Real.exp (-psi * dW j ω)) * μ.condExp ℱ j (fun ω' => Real.exp (θ * dY j ω')) ω
        ≤ (M j ω * Real.exp (-psi * dW j ω)) * Real.exp (psi * dW j ω) :=
          mul_le_mul_of_nonneg_left hCondLe hPreNN
      _ = M j ω := by rw [mul_assoc, ← Real.exp_add]; simp
  have hMN : μ.expect (M N) ≤ 1 := by
    have hInd : ∀ k ≤ N, μ.expect (M k) ≤ 1 := by
      intro k hk
      induction k with
      | zero =>
        have hM0 : M 0 = fun _ => 1 := by ext ω; simp [M, Y, Ws]
        rw [hM0, μ.expect_const]
      | succ k ih => exact le_trans (hStep k hk) (ih (Nat.le_of_succ_le hk))
    exact hInd N le_rfl
  have hImp : ∀ ω, (∃ k ≤ N, k ≤ I ω ∧ E_hit k ω) → Real.exp c ≤ M N ω := by
    intro ω ⟨k, hkN, hkI, hEk⟩
    have hEx : ∃ i, i ≤ N ∧ i ≤ I ω ∧ E_hit i ω := ⟨k, hkN, hkI, hEk⟩
    let kStar := Nat.find hEx
    have hkSpec := Nat.find_spec hEx
    have hNotStop : ∀ j < kStar, ¬ stopped j ω := by
      intro j hj ⟨i, hij, hiI, hiE⟩
      exact Nat.find_min hEx (lt_of_le_of_lt hij hj) ⟨le_trans (le_trans hij hj.le) hkSpec.1, hiI, hiE⟩
    have hIsStop : ∀ j, kStar ≤ j → stopped j ω := fun j hj => ⟨kStar, hj, hkSpec.2.1, hkSpec.2.2⟩
    have hYN : Y N ω = X kStar ω := by
      have hSp : Y N ω = Y kStar ω + ∑ j ∈ Finset.Ico kStar N, dY j ω := by
        dsimp only [Y]; rw [← Finset.sum_range_add_sum_Ico _ hkSpec.1]
      have hTail : ∑ j ∈ Finset.Ico kStar N, dY j ω = 0 :=
        Finset.sum_eq_zero fun j hj => by
          dsimp only [dY]; rw [if_neg (fun h => h.2 (hIsStop j (Finset.mem_Ico.mp hj).1))]
      have hHead : Y kStar ω = X kStar ω - X 0 ω := by
        have hEq : Y kStar ω = ∑ j ∈ Finset.range kStar, (X (j + 1) ω - X j ω) :=
          Finset.sum_congr rfl fun j hj => by
            have hjLt := Finset.mem_range.mp hj
            dsimp only [dY]; rw [if_pos ⟨lt_of_lt_of_le hjLt hkSpec.2.1, hNotStop j hjLt⟩]
        rw [hEq, Finset.sum_range_sub (fun j => X j ω) kStar]
      rw [hSp, hTail, add_zero, hHead, hX0 ω, sub_zero]
    have hWN : Ws N ω = ∑ j ∈ Finset.range kStar, W j ω := by
      have hSp : Ws N ω = Ws kStar ω + ∑ j ∈ Finset.Ico kStar N, dW j ω := by
        dsimp only [Ws]; rw [← Finset.sum_range_add_sum_Ico _ hkSpec.1]
      have hTail : ∑ j ∈ Finset.Ico kStar N, dW j ω = 0 :=
        Finset.sum_eq_zero fun j hj => by
          dsimp only [dW]; rw [if_neg (fun h => h.2 (hIsStop j (Finset.mem_Ico.mp hj).1))]
      have hHead : Ws kStar ω = ∑ j ∈ Finset.range kStar, W j ω :=
        Finset.sum_congr rfl fun j hj => by
          have hjLt := Finset.mem_range.mp hj
          dsimp only [dW]; rw [if_pos ⟨lt_of_lt_of_le hjLt hkSpec.2.1, hNotStop j hjLt⟩]
      rw [hSp, hTail, add_zero, hHead]
    dsimp only [M]
    rw [hYN, hWN]
    exact Real.exp_le_exp.mpr (hHitBd kStar hkSpec.1 ω hkSpec.2.1 hkSpec.2.2)
  calc μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧ E_hit k ω)
      ≤ μ.probOf (fun ω => Real.exp c ≤ M N ω) := μ.probOf_mono hImp
    _ ≤ μ.expect (M N) / Real.exp c := μ.markov_ineq (fun _ => (Real.exp_pos _).le) (Real.exp_pos c)
    _ ≤ 1 / Real.exp c := div_le_div_of_nonneg_right hMN (Real.exp_pos c).le
    _ = Real.exp (-c) := by rw [one_div, Real.exp_neg]

/-! ### 5. Substantive Two-Sided Concrete Band-1 Parallel-Block First-Failure Tail -/

private lemma fiber_pos_init_and_not_aborted {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hLtEmp : k < I_emptyActive spec ω) :
    (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false ∧
      ∀ c ∈ spec.A_cur k,
        ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0 := by
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
  let ℱ := pathFiltration (FullProcessState n L_idx) N
  -- Extract a positive-weight trajectory ω₀ in the same ℱ_k-fiber!
  have hExPos : ∃ ω₀ : Fin (N + 1) → FullProcessState n L_idx,
      ℱ.hist k ω₀ = ℱ.hist k ω ∧ 0 < μ.prob ω₀ := by
    by_contra hNone; push Not at hNone
    apply hFiber
    unfold FinProbSpace.fiberProb
    refine Finset.sum_eq_zero fun ω₀ _ => ?_
    by_cases hH : ℱ.hist k ω₀ = ℱ.hist k ω
    · have h0 : μ.prob ω₀ = 0 := le_antisymm (hNone ω₀ hH) (μ.prob_nonneg ω₀)
      dsimp only [μ, ℱ] at hH h0 ⊢
      simp [hH, h0]
    · dsimp only [ℱ] at hH
      simp [hH]
  rcases hExPos with ⟨ω₀, hHist, hPos₀⟩
  have hAgree : ∀ (j : ℕ) (hjk : j ≤ k), ω₀ ⟨j, lt_trans (lt_of_le_of_lt hjk hk) (Nat.lt_succ_self N)⟩ =
      ω ⟨j, lt_trans (lt_of_le_of_lt hjk hk) (Nat.lt_succ_self N)⟩ := by
    intro j hjk
    have hMin : min k N = k := min_eq_left hk.le
    have hAt := congrFun hHist ⟨j, by rw [hMin]; omega⟩
    simpa [ℱ, pathFiltration, pathPrefix] using hAt
  have hInit₀ : ω₀ 0 = initFullState n L_idx := by
    by_contra hne
    have h0 : μ.prob ω₀ = 0 := by
      change pathWeight (fullThreeBandKernel spec) (initFullState n L_idx) N ω₀ = 0
      unfold pathWeight; rw [ite_eq_right_iff.mpr fun h => absurd h hne, zero_mul]
    linarith
  have hStepPos₀ : ∀ j : Fin N, 0 < fullThreeBandTrans spec j.1 (ω₀ j.castSucc) (ω₀ j.succ) := by
    intro j
    by_contra hle
    have h0 : (fullThreeBandKernel spec).trans j.1 (ω₀ j.castSucc) (ω₀ j.succ) = 0 :=
      le_antisymm (not_lt.mp hle) ((fullThreeBandKernel spec).nonneg j.1 _ _)
    have hProd0 : ∏ i : Fin N, (fullThreeBandKernel spec).trans i.1 (ω₀ i.castSucc) (ω₀ i.succ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) h0
    have hw0 : μ.prob ω₀ = 0 := by
      change pathWeight (fullThreeBandKernel spec) (initFullState n L_idx) N ω₀ = 0
      unfold pathWeight; rw [hProd0, mul_zero]
    linarith
  have hNonempAll : ∀ (j : ℕ) (hjk : j ≤ k), ∀ c ∈ spec.A_cur j,
      ((ω ⟨j, lt_trans (lt_of_le_of_lt hjk hk) (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c).card ≠ 0 := by
    intro j hjk c hc hEq0
    have hjN : j < N := lt_of_le_of_lt hjk hk
    have hBadMem : (⟨j, hjN⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)).filter fun k' =>
        ∃ c' ∈ spec.A_cur k'.1, ((ω k'.castSucc).openSet ∩ spec.cellPts c').card = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc, hEq0⟩
    have hLe : I_emptyActive spec ω ≤ j := by
      unfold I_emptyActive
      have hEx : ∃ k' : Fin N, ∃ c' ∈ spec.A_cur k'.1, ((ω k'.castSucc).openSet ∩ spec.cellPts c').card = 0 :=
        ⟨⟨j, hjN⟩, c, hc, hEq0⟩
      rw [dif_pos hEx]
      exact Fin.le_iff_val_le_val.mp (Finset.min'_le _ _ hBadMem)
    omega
  have hNotAbInd : ∀ (j : ℕ) (hjk : j ≤ k),
      (ω₀ ⟨j, lt_trans (lt_of_le_of_lt hjk hk) (Nat.lt_succ_self N)⟩).aborted = false := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := rfl
      rw [h0, hInit₀]; rfl
    | succ m ih =>
      intro hm
      have hmLt : m < k := Nat.lt_of_succ_le hm
      have hmN : m < N := lt_trans hmLt hk
      let mf : Fin N := ⟨m, hmN⟩
      have hNonempM : ∀ c ∈ spec.A_cur m, ((ω₀ mf.castSucc).openSet ∩ spec.cellPts c).card ≠ 0 := by
        intro c hc
        have hEq := hAgree m hmLt.le
        simpa [mf, hEq] using hNonempAll m hmLt.le c hc
      exact fullThreeBandTrans_not_aborted_of_active_nonempty spec m _ _
        (ih hmLt.le) hNonempM (hStepPos₀ mf)
  refine ⟨?_, hNonempAll k le_rfl⟩
  rw [← hAgree k le_rfl]
  exact hNotAbInd k le_rfl

/-- **SUBSTANTIVE CONCRETE BAND-1 PARALLEL-BLOCK TWO-SIDED FIRST-FAILURE TAIL**:
    Directly on the concrete three-band Markov path space `markovPathSpace (fullThreeBandKernel spec)`
    with ZERO external `hNoAbort` or `hStepPos` hypotheses!
    Given ANY finite family `S : ι → Finset L_idx` of pairwise-disjoint Band-1 line blocks and ANY
    prefix-adapted stopping time `I = prefixStop rule` bounded by `I_gloOpen`, `I_band1Slack`, and
    `I_targetLeOne`, for ALL `a > 0, V > 0`:
    ```
    ℙ(∃ r : ι, ∃ k ≤ N, k ≤ I ∧ |B_act(S_r, k) - B_pred(S_r, k)| ≥ a ∧ B_pred(S_r, k) ≤ V)
      ≤ 2 * |ι| * exp(-a^2 / (2 * (V + a / 3)))!
    ``` -/
theorem concrete_band1_blocks_twoSided_tail {n N : ℕ} {C L_idx ι : Type*}
    [Fintype L_idx] [Fintype ι]
    (spec : ThreeBandSpec n C L_idx)
    (q_lo : ℕ → C → ℝ)
    (hQLoPos : ∀ k c, c ∈ spec.A_cur k → 0 < q_lo k c)
    (rExtra : FailureRule (FullProcessState n L_idx) N)
    (S : ι → Finset L_idx)
    (hDisj : ∀ r : ι, ∀ l₁ ∈ S r, ∀ l₂ ∈ S r, l₁ ≠ l₂ →
      Disjoint (spec.linePts l₁) (spec.linePts l₂))
    {a V : ℝ} (ha : 0 < a) (hV : 0 < V) :
    let rGlo := orFailureRule (ruleGloOpenLower spec q_lo)
                  (orFailureRule (ruleGloBand1Slack spec)
                    (orFailureRule (ruleGloTargetLeOne spec) rExtra))
    let I := prefixStop rGlo
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
    μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
        a ≤ |band1BlockCount (S r) k ω - band1BlockPred spec (S r) k ω| ∧
        band1BlockPred spec (S r) k ω ≤ V) ≤
      2 * (Fintype.card ι : ℝ) * Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) := by
  intro rGlo I μ
  let ℱ := pathFiltration (FullProcessState n L_idx) N
  have hIAdapt : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (j < I ω)) := by
    intro j hj ω₁ ω₂ hEq
    have hLe : I ω₁ ≤ j ↔ I ω₂ ≤ j :=
      decide_eq_decide.mp (prefixStop_le_isMeasurable hj.le rGlo ω₁ ω₂ hEq)
    exact decide_eq_decide.mpr (by omega)
  have hILeEmp : ∀ ω, I ω ≤ I_emptyActive spec ω := fun ω => by
    have h1 : I ω ≤ I_glo_openLowerBound spec q_lo ω := by
      dsimp only [I, rGlo]
      rw [prefixStop_orFailureRule, prefixStop_ruleGloOpenLower_eq]
      exact min_le_left _ _
    exact le_trans h1 (I_glo_openLowerBound_le_I_emptyActive spec q_lo hQLoPos ω)
  have hSlackOfLtI : ∀ (j : ℕ) (hj : j < N), ∀ ω, j < I ω →
      ∀ l : L_idx, ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).lineState l).1 < 2 →
        realHitProb (spec.A_cur j) (spec.pCell j)
          (fun c => (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c)
          (spec.linePts l) ≤ spec.targetRate j l ∧
        spec.targetRate j l ≤ 1 ∧
        realHitProb (spec.A_cur j) (spec.pCell j)
          (fun c => (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c)
          (spec.linePts l) < 1 := by
    intro j hj ω hjI l hlOpen
    have hNotBad : ¬ rGlo ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩
        (pathPrefix ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) := by
      intro hBad
      have hLe : I ω ≤ j := (firstFailure_le_iff _ ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).mpr
        ⟨⟨j, lt_trans hj (Nat.lt_succ_self N)⟩, le_rfl, hBad⟩
      omega
    have hEqPt : pathPrefix ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ (Fin.last j) =
        ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ := by unfold pathPrefix; congr 1
    have hNotSlack : ¬ (spec.targetRate j l <
        realHitProb (spec.A_cur j) (spec.pCell j)
          (fun c => (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c) (spec.linePts l) ∨
        1 ≤ realHitProb (spec.A_cur j) (spec.pCell j)
          (fun c => (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c) (spec.linePts l)) := by
      intro hBad
      apply hNotBad
      right; left
      refine ⟨hj, l, ?_, ?_⟩
      · simpa [hEqPt] using hlOpen
      · simpa [hEqPt] using hBad
    have hNotGt1 : ¬ (1 < spec.targetRate j l) := by
      intro hBad
      apply hNotBad
      right; right; left
      refine ⟨hj, l, ?_, ?_⟩
      · simpa [hEqPt] using hlOpen
      · exact hBad
    push Not at hNotSlack hNotGt1
    exact ⟨hNotSlack.1, hNotGt1, hNotSlack.2⟩
  -- Define shifted counting process starting at 0 (zero-aligned on initFullState where lineState = 0)!
  have hSingleBlock : ∀ r : ι,
      μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧
          a ≤ |band1BlockCount (S r) k ω - band1BlockPred spec (S r) k ω| ∧
          band1BlockPred spec (S r) k ω ≤ V) ≤
        2 * Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) := by
    intro r
    let X : ℕ → (Fin (N + 1) → FullProcessState n L_idx) → ℝ :=
      fun k ω => band1BlockCount (S r) k ω - band1BlockCount (S r) 0 ω
    let W : ℕ → (Fin (N + 1) → FullProcessState n L_idx) → ℝ :=
      fun j ω => if hj : j < N then blockOpenTargetSum spec (S r) j (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) else 0
    have hX0 : ∀ ω, X 0 ω = 0 := fun ω => sub_self _
    have hXAdapt : ∀ k ≤ N, IsMeasurable ℱ k (X k) := by
      intro k hk ω₁ ω₂ hEq
      have hMin : min k N = k := min_eq_left hk
      have hAtK : ω₁ ⟨k, Nat.lt_succ_of_le hk⟩ = ω₂ ⟨k, Nat.lt_succ_of_le hk⟩ := by
        have hAt := congrFun hEq ⟨k, by rw [hMin]; omega⟩
        simpa [ℱ, pathFiltration, pathPrefix] using hAt
      have hAt0 : ω₁ ⟨0, Nat.zero_lt_succ N⟩ = ω₂ ⟨0, Nat.zero_lt_succ N⟩ := by
        have hAt := congrFun hEq ⟨0, by omega⟩
        simpa [ℱ, pathFiltration, pathPrefix] using hAt
      dsimp only [X, band1BlockCount]
      rw [dif_pos hk, dif_pos hk, dif_pos (Nat.zero_le N), dif_pos (Nat.zero_le N), hAtK, hAt0]
    have hWAdapt : ∀ j < N, IsMeasurable ℱ j (W j) := by
      intro j hj ω₁ ω₂ hEq
      have hMin : min j N = j := min_eq_left hj.le
      have hAtJ : ω₁ ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ = ω₂ ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ := by
        have hAt := congrFun hEq ⟨j, by rw [hMin]; omega⟩
        simpa [ℱ, pathFiltration, pathPrefix] using hAt
      dsimp only [W]; rw [dif_pos hj, dif_pos hj, hAtJ]
    have hPredEq : ∀ k ≤ N, ∀ ω, band1BlockPred spec (S r) k ω = ∑ j ∈ Finset.range k, W j ω :=
      fun _ _ _ => rfl
    have hPredAdapt : ∀ k ≤ N, IsMeasurable ℱ k (fun ω => band1BlockPred spec (S r) k ω) := by
      intro k hk ω₁ ω₂ hEq
      dsimp only
      rw [hPredEq k hk, hPredEq k hk]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjLt := Finset.mem_range.mp hj
      exact isMeasurable_mono hjLt.le (hWAdapt j (lt_of_lt_of_le hjLt hk)) ω₁ ω₂ hEq
    have hMGFAll : ∀ θ : ℝ, ∀ j < N, ∀ ω, j < I ω →
        μ.condExp ℱ j (fun ω' => Real.exp (θ * (X (j + 1) ω' - X j ω'))) ω ≤
          Real.exp ((Real.exp θ - 1) * W j ω) := by
      intro θ j hj ω hjI
      by_cases hFib : μ.fiberProb ℱ j ω = 0
      · unfold FinProbSpace.condExp; rw [if_pos hFib]; exact (Real.exp_pos _).le
      · have hNA := fiber_pos_init_and_not_aborted spec hj ω hFib (lt_of_lt_of_le hjI (hILeEmp ω))
        have hSl : ∀ l ∈ S r, ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).lineState l).1 < 2 →
            realHitProb (spec.A_cur j) (spec.pCell j)
              (fun c => (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c)
              (spec.linePts l) ≤ spec.targetRate j l ∧
            spec.targetRate j l ≤ 1 ∧
            realHitProb (spec.A_cur j) (spec.pCell j)
              (fun c => (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c)
              (spec.linePts l) < 1 :=
          fun l _ hlO => hSlackOfLtI j hj ω hjI l hlO
        have hCondEq : μ.condExp ℱ j (fun ω' => Real.exp (θ * (X (j + 1) ω' - X j ω'))) ω =
            μ.condExp ℱ j (fun ω' => Real.exp (θ *
              ((∑ l ∈ S r, ((ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l).1 : ℝ) -
               (∑ l ∈ S r, ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).lineState l).1 : ℝ)))) ω := by
          unfold FinProbSpace.condExp
          rw [ite_eq_right_iff.mpr fun h => absurd h hFib, ite_eq_right_iff.mpr fun h => absurd h hFib]
          apply congrArg (· / μ.fiberProb ℱ j ω)
          refine Finset.sum_congr rfl fun ω' _ => ?_
          by_cases hH : ℱ.hist j ω' = ℱ.hist j ω
          · have hMin : min j N = j := min_eq_left hj.le
            have hAtJ : ω' ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ = ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩ := by
              have hAt := congrFun hH ⟨j, by rw [hMin]; omega⟩
              simpa [ℱ, pathFiltration, pathPrefix] using hAt
            rw [ite_eq_left_iff.mpr fun h => absurd hH h, ite_eq_left_iff.mpr fun h => absurd hH h]
            apply congrArg (μ.prob ω' * ·)
            apply congrArg Real.exp
            apply congrArg (θ * ·)
            dsimp only [X, band1BlockCount]
            simp only [Nat.succ_le_of_lt hj, hj.le, Nat.zero_le, ↓reduceDIte, hAtJ]
            ring
          · rw [ite_eq_right_iff.mpr fun h => absurd h hH, ite_eq_right_iff.mpr fun h => absurd h hH]
        rw [hCondEq]
        dsimp only [W]; rw [dif_pos hj]
        exact fullThreeBandKernel_oneStep_parallelBlock_mgf_le spec hj (S r) (hDisj r) θ ω
          hFib hNA.1 hNA.2 hSl
    -- Note: on all positive-probability paths ω, band1BlockCount (S r) 0 ω = 0 so X k ω = band1BlockCount (S r) k ω!
    have hInit0OnSupport : ∀ ω, 0 < μ.prob ω → band1BlockCount (S r) 0 ω = 0 := by
      intro ω hPos
      have hInit : ω 0 = initFullState n L_idx := by
        by_contra hne
        have h0 : μ.prob ω = 0 := by
          change pathWeight (fullThreeBandKernel spec) (initFullState n L_idx) N ω = 0
          unfold pathWeight; rw [ite_eq_right_iff.mpr fun h => absurd h hne, zero_mul]
        linarith
      unfold band1BlockCount
      rw [dif_pos (Nat.zero_le N)]
      have h0 : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := rfl
      rw [h0, hInit]
      simp [initFullState]
    -- Split `|B_act - B_pred| ≥ a` into Upper (`X - B_pred ≥ a`) and Lower (`B_pred - X ≥ a`) on support!
    have hSplit : μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧
          a ≤ |band1BlockCount (S r) k ω - band1BlockPred spec (S r) k ω| ∧
          band1BlockPred spec (S r) k ω ≤ V) ≤
        μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧
          a ≤ X k ω - band1BlockPred spec (S r) k ω ∧ band1BlockPred spec (S r) k ω ≤ V) +
        μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧
          a ≤ band1BlockPred spec (S r) k ω - X k ω ∧ band1BlockPred spec (S r) k ω ≤ V) := by
      have hSub : μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧
            a ≤ |band1BlockCount (S r) k ω - band1BlockPred spec (S r) k ω| ∧
            band1BlockPred spec (S r) k ω ≤ V) ≤
          μ.probOf (fun ω =>
            (∃ k ≤ N, k ≤ I ω ∧ a ≤ X k ω - band1BlockPred spec (S r) k ω ∧
              band1BlockPred spec (S r) k ω ≤ V) ∨
            (∃ k ≤ N, k ≤ I ω ∧ a ≤ band1BlockPred spec (S r) k ω - X k ω ∧
              band1BlockPred spec (S r) k ω ≤ V)) := by
        unfold FinProbSpace.probOf
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases hPos : 0 < μ.prob ω
        · have hXEq : ∀ k, X k ω = band1BlockCount (S r) k ω := fun k => by
            dsimp only [X]; rw [hInit0OnSupport ω hPos, sub_zero]
          by_cases hL : ∃ k ≤ N, k ≤ I ω ∧
              a ≤ |band1BlockCount (S r) k ω - band1BlockPred spec (S r) k ω| ∧
              band1BlockPred spec (S r) k ω ≤ V
          · rcases hL with ⟨k, hkN, hkI, hAbs, hPV⟩
            have hR : (∃ k ≤ N, k ≤ I ω ∧ a ≤ X k ω - band1BlockPred spec (S r) k ω ∧
                  band1BlockPred spec (S r) k ω ≤ V) ∨
                (∃ k ≤ N, k ≤ I ω ∧ a ≤ band1BlockPred spec (S r) k ω - X k ω ∧
                  band1BlockPred spec (S r) k ω ≤ V) := by
              rw [le_abs] at hAbs
              rcases hAbs with h1 | h2
              · left; exact ⟨k, hkN, hkI, by rw [hXEq k]; exact h1, hPV⟩
              · right; exact ⟨k, hkN, hkI, by rw [hXEq k]; linarith, hPV⟩
            simp only [hR, ↓reduceIte]; split_ifs <;> linarith [μ.prob_nonneg ω]
          · simp [hL]; split_ifs <;> linarith [μ.prob_nonneg ω]
        · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω)
          simp [h0]
      exact le_trans hSub (μ.probOf_or_le _ _)
    -- Upper tail via `θ = log (1 + a / V) > 0` and `freedman_rate_func_ge`!
    have hUpper : μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧
          a ≤ X k ω - band1BlockPred spec (S r) k ω ∧ band1BlockPred spec (S r) k ω ≤ V) ≤
        Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) := by
      set t : ℝ := a / V
      have htPos : 0 < t := div_pos ha hV
      set θ : ℝ := Real.log (1 + t)
      have hExpT : Real.exp θ = 1 + t := Real.exp_log (by linarith)
      have hExpSub : Real.exp θ - 1 = t := by linarith
      have hθPos : 0 < θ := Real.log_pos (by linarith)
      have hRate := freedman_rate_func_ge htPos.le
      have hCLe : a ^ 2 / (2 * (V + a / 3)) ≤ V * ((1 + t) * Real.log (1 + t) - t) := by
        have h1 : V * (t ^ 2 / (2 * (1 + t / 3))) = a ^ 2 / (2 * (V + a / 3)) := by
          dsimp only [t]; field_simp [hV.ne']
        rw [← h1]
        exact mul_le_mul_of_nonneg_left hRate hV.le
      have hHitUp : ∀ k ≤ N, ∀ ω, k ≤ I ω →
          (a ≤ X k ω - band1BlockPred spec (S r) k ω ∧ band1BlockPred spec (S r) k ω ≤ V) →
          a ^ 2 / (2 * (V + a / 3)) ≤ θ * X k ω - (Real.exp θ - 1) * ∑ j ∈ Finset.range k, W j ω := by
        intro k hkN ω _ ⟨hDiff, hPV⟩
        rw [← hPredEq k hkN ω, hExpSub]
        have hLin : θ - t ≤ 0 := by
          have : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
          have hLog : Real.log (1 + t) ≤ Real.log (Real.exp t) :=
            Real.log_le_log (by linarith) this
          rw [Real.log_exp] at hLog
          exact sub_nonpos.mpr hLog
        have hId : θ * a + (θ - t) * V = V * ((1 + t) * Real.log (1 + t) - t) := by
          dsimp only [θ, t]; field_simp [hV.ne']; ring
        nlinarith [hDiff, hPV, hθPos, hLin, hId, hCLe]
      exact exp_chernoff_supermartingale_max μ ℱ N I hIAdapt X W hX0 hXAdapt hWAdapt
        (fun k ω => a ≤ X k ω - band1BlockPred spec (S r) k ω ∧ band1BlockPred spec (S r) k ω ≤ V)
        (fun k hk ω₁ ω₂ hEq => by
          dsimp only
          have hP : band1BlockPred spec (S r) k ω₁ = band1BlockPred spec (S r) k ω₂ :=
            hPredAdapt k hk ω₁ ω₂ hEq
          rw [hXAdapt k hk ω₁ ω₂ hEq, hP])
        θ (Real.exp θ - 1) (a ^ 2 / (2 * (V + a / 3)))
        (hMGFAll θ) hHitUp
    -- Lower tail via `θ = -(a / V) < 0` and `exp_neg_sub_one_add_le_half_sq`!
    have hLower : μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧
          a ≤ band1BlockPred spec (S r) k ω - X k ω ∧ band1BlockPred spec (S r) k ω ≤ V) ≤
        Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) := by
      set u : ℝ := a / V
      have huPos : 0 < u := div_pos ha hV
      set θ : ℝ := -u
      have hQuad := exp_neg_sub_one_add_le_half_sq huPos.le
      have hCLe : a ^ 2 / (2 * (V + a / 3)) ≤ a ^ 2 / (2 * V) := by
        apply div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) (by linarith)
      have hHitLo : ∀ k ≤ N, ∀ ω, k ≤ I ω →
          (a ≤ band1BlockPred spec (S r) k ω - X k ω ∧ band1BlockPred spec (S r) k ω ≤ V) →
          a ^ 2 / (2 * V) ≤ θ * X k ω - (Real.exp θ - 1) * ∑ j ∈ Finset.range k, W j ω := by
        intro k hkN ω _ ⟨hDiff, hPV⟩
        rw [← hPredEq k hkN ω]
        have hWNN : 0 ≤ band1BlockPred spec (S r) k ω := by
          unfold band1BlockPred
          refine Finset.sum_nonneg fun j hj => ?_
          have hjLt := Finset.mem_range.mp hj
          have hjN := lt_of_lt_of_le hjLt hkN
          rw [dif_pos hjN]
          unfold blockOpenTargetSum
          refine Finset.sum_nonneg fun l _ => ?_
          by_cases hlO : ((ω ⟨j, lt_trans hjN (Nat.lt_succ_self N)⟩).lineState l).1 < 2
          · rw [if_pos hlO]
            have hSl := hSlackOfLtI j hjN ω (lt_of_lt_of_le hjLt ‹k ≤ I ω›) l hlO
            have hR0 := (realHitProb_bounds (spec.A_cur j) (spec.pCell j)
              (fun c => (ω ⟨j, lt_trans hjN (Nat.lt_succ_self N)⟩).openSet ∩ spec.cellPts c)
              (spec.linePts l) (spec.hp0 j) (spec.hpSum j).le).1
            linarith [hSl.1]
          · rw [if_neg hlO]
        have hTerm1 : u * a ≤ (-u) * (X k ω - band1BlockPred spec (S r) k ω) := by nlinarith
        have hTerm2 : (Real.exp (-u) - 1 + u) * band1BlockPred spec (S r) k ω ≤ (u ^ 2 / 2) * V := by
          have h1 : 0 ≤ Real.exp (-u) - 1 + u := by linarith [Real.add_one_le_exp (-u)]
          exact mul_le_mul hQuad hPV hWNN (by positivity)
        have hAlg : θ * X k ω - (Real.exp θ - 1) * band1BlockPred spec (S r) k ω =
            (-u) * (X k ω - band1BlockPred spec (S r) k ω) -
            (Real.exp (-u) - 1 + u) * band1BlockPred spec (S r) k ω := by dsimp only [θ]; ring
        have hId : u * a - (u ^ 2 / 2) * V = a ^ 2 / (2 * V) := by
          dsimp only [u]; field_simp [hV.ne']; ring
        linarith
      have hTailV := exp_chernoff_supermartingale_max μ ℱ N I hIAdapt X W hX0 hXAdapt hWAdapt
        (fun k ω => a ≤ band1BlockPred spec (S r) k ω - X k ω ∧ band1BlockPred spec (S r) k ω ≤ V)
        (fun k hk ω₁ ω₂ hEq => by
          dsimp only
          have hP : band1BlockPred spec (S r) k ω₁ = band1BlockPred spec (S r) k ω₂ :=
            hPredAdapt k hk ω₁ ω₂ hEq
          rw [hXAdapt k hk ω₁ ω₂ hEq, hP])
        θ (Real.exp θ - 1) (a ^ 2 / (2 * V))
        (hMGFAll θ) hHitLo
      exact le_trans hTailV (Real.exp_le_exp.mpr (by linarith))
    linarith
  calc μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
          a ≤ |band1BlockCount (S r) k ω - band1BlockPred spec (S r) k ω| ∧
          band1BlockPred spec (S r) k ω ≤ V)
      ≤ ∑ r : ι, μ.probOf (fun ω => ∃ k ≤ N, k ≤ I ω ∧
          a ≤ |band1BlockCount (S r) k ω - band1BlockPred spec (S r) k ω| ∧
          band1BlockPred spec (S r) k ω ≤ V) := μ.probOf_exists_univ_le _
    _ ≤ ∑ _r : ι, (2 * Real.exp (-(a ^ 2 / (2 * (V + a / 3))))) :=
        Finset.sum_le_sum fun r _ => hSingleBlock r
    _ = 2 * (Fintype.card ι : ℝ) * Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Exact Section 4.2 Block-Uniform Predictable Compensator Identity (`band1BlockPred_concretePaperSpec_eq`)**:
    Because `concreteTargetRate` is constant across every parallel Band-1 intercept block
    `paperBand1Block n R0 M_dir d b`, the predictable promotion compensator `band1BlockPred` literally
    equals `∑_{j < k} B_{d, j}^{(≤ 1)}(b) * (tildeLambda_d(st(j), b) / (beta_d(t_j, b) * n))`,
    matching Lemma 4.4(i) (`sec4_process_odes.tex:166`) verbatim! -/
theorem band1BlockPred_concretePaperSpec_eq
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (hLowMax : ℕ → ℝ) (pSub : ℕ → (Fin n × Fin n) → ℝ)
    (d : PaperBand1DirIdx R0) (b : ℤ) (k : ℕ)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpec hn R0 M_dir RB2 hLowMax pSub
    let blk := paperBand1Block n R0 M_dir d b
    band1BlockPred spec blk k ω =
      ∑ j ∈ Finset.range k,
        if hj : j < N then
          ((blk.filter (fun l => ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).lineState l).1 < 2)).card : ℝ) *
            band1BlockTargetRate M_dir n j d.1 b
        else 0 := by
  intro N spec blk
  unfold band1BlockPred
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j < N
  · rw [dif_pos hj, dif_pos hj]
    unfold blockOpenTargetSum
    have hCong : ∀ l ∈ blk,
        (if ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).lineState l).1 < 2 then spec.targetRate j l else 0) =
        (if ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).lineState l).1 < 2 then
          band1BlockTargetRate M_dir n j d.1 b else 0) := by
      intro l hl
      have hMem := (Finset.mem_filter.mp hl).2
      have hEq : spec.targetRate j l = band1BlockTargetRate M_dir n j d.1 b :=
        concreteTargetRateGen_eq_on_block (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          (certStageOfStep n) M_dir n R0 j hMem.1 hMem.2
      rw [hEq]
    rw [Finset.sum_congr rfl hCong, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  · rw [dif_neg hj, dif_neg hj]

/-- **INSTANTIATED ON THE CONCRETE SECTION 4.1–4.2 PROCESS (`concretePaperSpec_band1_blocks_twoSided_tail`)**:
    For the ACTUAL 10,594-stage exact-Lebesgue-area Section 4.1–4.2 process `concretePaperSpec`
    (with the exact intercept-band supremum + positive slack + closed-form `β` target rate
    `concreteTargetRate` and the `< 1/2` empty-cell detector `concreteEmptyThresh`, while `rExtra`
    carries the time-dependent `q(t_k, C)` tracking rule) and ALL parallel Band-1 intercept blocks
    `paperBand1Block n R0 M_dir d b`, proves the genuine two-sided maximal exponential concentration
    bound directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpec ...))` with ZERO
    `sorry`, ZERO `native_decide`, and ZERO external probability assumptions! -/
theorem concretePaperSpec_band1_blocks_twoSided_tail
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (hLowMax : ℕ → ℝ) (pSub : ℕ → (Fin n × Fin n) → ℝ)
    (rExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {ι : Type*} [Fintype ι]
    (blockIdx : ι → PaperBand1DirIdx R0 × ℤ)
    {a V : ℝ} (ha : 0 < a) (hV : 0 < V) :
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpec hn R0 M_dir RB2 hLowMax pSub
    let rGlo := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
                  (orFailureRule (ruleGloBand1Slack spec)
                    (orFailureRule (ruleGloTargetLeOne spec) rExtra))
    let I := prefixStop rGlo
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
        a ≤ |band1BlockCount (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω -
             band1BlockPred spec (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω| ∧
        band1BlockPred spec (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω ≤ V) ≤
      2 * (Fintype.card ι : ℝ) * Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) := by
  intro N spec rGlo I μ
  exact concrete_band1_blocks_twoSided_tail spec concreteEmptyThresh
    (fun k c _ => concreteEmptyThresh_pos k c)
    rExtra
    (fun r => paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2)
    (fun r => paperBand1Block_pairwise_disjoint n R0 M_dir (blockIdx r).1 (blockIdx r).2)
    ha hV

/-- Same concrete two-sided Band-1 block tail specialized directly to the fully parameter-free
    Definition 4.1 process `concretePaperSpecFull` (with `concreteHLowMax` and `concretePSub`)! -/
theorem concretePaperSpecFull_band1_blocks_twoSided_tail
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ)
    (rExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {ι : Type*} [Fintype ι]
    (blockIdx : ι → PaperBand1DirIdx R0 × ℤ)
    {a V : ℝ} (ha : 0 < a) (hV : 0 < V) :
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let rGlo := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
                  (orFailureRule (ruleGloBand1Slack spec)
                    (orFailureRule (ruleGloTargetLeOne spec) rExtra))
    let I := prefixStop rGlo
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    μ.probOf (fun ω => ∃ r : ι, ∃ k ≤ N, k ≤ I ω ∧
        a ≤ |band1BlockCount (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω -
             band1BlockPred spec (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω| ∧
        band1BlockPred spec (paperBand1Block n R0 M_dir (blockIdx r).1 (blockIdx r).2) k ω ≤ V) ≤
      2 * (Fintype.card ι : ℝ) * Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) :=
  concretePaperSpec_band1_blocks_twoSided_tail hn R0 M_dir RB2
    (concreteHLowMax C0 uMax eta1 n) (concretePSub hn R0 M_dir RB2) rExtra blockIdx ha hV

end NoThreeInLine.Closure
