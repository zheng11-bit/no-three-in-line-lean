import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import NoThreeInLine.Defs
import NoThreeInLine.Geometry.LatticeHeight
import NoThreeInLine.Prob.Freedman
import NoThreeInLine.Prob.PoissonRejection

/-!
# Three-Band Regularized Process State Machine and Exact `GeneralPosition` Invariant (Definition 4.1)

Formalizes both the deterministic geometric soundness envelope (`ValidStep`) and the concrete
transition/probability rules of **Definition 4.1** (Section 4.2):
- **Deterministic Soundness Envelope (`ValidStep`, `stateInvariant_step`)**: whenever `w_{k+1}` is
  chosen from `V_k`, and `V_{k+1}` deletes at least `w_{k+1}` and all lattice points collinear with
  `w_{k+1}` and any prior point `w ∈ S_k` (allowing additional Band-1 virtual-hit closures and
  site-regularization thinning), `S_k` satisfies `GeneralPosition S_k` and `S_k.card = k`
  deterministically at every step `k` prior to abort;
- **Probabilistic Realization Bridge (`f2_ge_of_threeBand_prob_abort_lt_one`,
  `f2_ge_of_markov_kernel_abort_lt_one`)**: any finite probability space or `MarkovKernel` carrying
  an `N`-step `ValidStep` process with `P(aborted) < 1` yields `N ≤ f2 n` (while proving `P(aborted) < 1`
  for a concrete schedule is the separate quantitative stopping-time task packaged in `DEMRealizationWitness`);
- **Concrete Definition 4.1 Rules (`realHitProb`, `virtualHitProb`, `band1_virtual_hit_exact`,
  `sequential_thinning_error_bound`, `concreteThreeBandKernel`)**: zero-division-free `h_k^{real}(L)`
  (restricting the active-cell sum to nonempty `V_k(C)`), clamped Band-1 virtual-hit equalization,
  exact sequential post-deletion thinning composition `h + (1 - h) p_thin = h + p_thin - h p_thin`,
  and the explicit cell-selection + deletion `MarkovKernel (ProcessState n)` satisfying `ValidStep`.
-/

namespace NoThreeInLine.Process

open NoThreeInLine NoThreeInLine.Geometry NoThreeInLine.Prob Classical

/-- Lift a grid point `p : Fin n × Fin n` to `ℤ × ℤ`. -/
def toZ {n : ℕ} (p : Fin n × Fin n) : ℤ × ℤ :=
  ((p.1 : ℤ), (p.2 : ℤ))

lemma toZ_injective {n : ℕ} : Function.Injective (toZ (n := n)) := by
  intro p q h
  have h1 : (p.1 : ℕ) = (q.1 : ℕ) := Int.ofNat.inj (congrArg Prod.fst h)
  have h2 : (p.2 : ℕ) = (q.2 : ℕ) := Int.ofNat.inj (congrArg Prod.snd h)
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- Exact geometric deletion set after adding `w` to `S`: `w` itself plus all points `v`
    collinear with `w` and some prior point `p ∈ S`. -/
noncomputable def geometricBlocked {n : ℕ} (S : Finset (Fin n × Fin n)) (w : Fin n × Fin n) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun v => v = w ∨ ∃ p ∈ S, Collinear (toZ p) (toZ w) (toZ v))

/-- State of a regularized random greedy general-position process on `[0, n)²`:
    - `placed`: currently placed general-position set `S_k`,
    - `openSet`: currently available open sites `V_k` (all geometrically legal & disjoint from `S_k`),
    - `aborted`: whether an active cell became empty before reaching step `k`. -/
structure ProcessState (n : ℕ) where
  placed : Finset (Fin n × Fin n)
  openSet : Finset (Fin n × Fin n)
  aborted : Bool

/-- Concrete `Fintype` instance on `ProcessState n`. -/
noncomputable instance instFintypeProcessState (n : ℕ) : Fintype (ProcessState n) :=
  Fintype.ofEquiv (Finset (Fin n × Fin n) × Finset (Fin n × Fin n) × Bool)
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      invFun := fun s => (s.placed, s.openSet, s.aborted)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Valid initial state `(S_0 = ∅, V_0 = [0, n)², aborted = false)`. -/
def initState (n : ℕ) : ProcessState n where
  placed := ∅
  openSet := Finset.univ
  aborted := false

/-- One valid step of the three-band regularized process (Definition 4.1):
    given current state `st` (if not aborted), either:
    - `st` aborts (`next.aborted = true`, `next.placed = st.placed`), OR
    - selects `w ∈ st.openSet`, sets `next.placed = insert w st.placed`, and sets
      `next.openSet ⊆ st.openSet \ geometricBlocked st.placed w` (allowing arbitrary
      additional Band-1 virtual closures and Band-2/Band-3 thinning deletions!). -/
def ValidStep {n : ℕ} (st next : ProcessState n) : Prop :=
  if st.aborted then
    next = st
  else
    (next.aborted = true ∧ next.placed = st.placed ∧ next.openSet = st.openSet) ∨
    (∃ w ∈ st.openSet,
      next.aborted = false ∧
      next.placed = insert w st.placed ∧
      next.openSet ⊆ st.openSet \ geometricBlocked st.placed w)

/-- Core loop invariant maintained deterministically at every step `k` of Definition 4.1:
    1. `GeneralPosition st.placed`;
    2. `st.openSet` is disjoint from `st.placed`;
    3. No point of `st.openSet` is collinear with any two distinct points of `st.placed`;
    4. If `st.aborted = false`, then `st.placed.card = k`. -/
def StateInvariant {n : ℕ} (k : ℕ) (st : ProcessState n) : Prop :=
  GeneralPosition st.placed ∧
  Disjoint st.openSet st.placed ∧
  (∀ v ∈ st.openSet, ∀ p ∈ st.placed, ∀ q ∈ st.placed,
    p ≠ q → ¬ Collinear (toZ p) (toZ q) (toZ v)) ∧
  (st.aborted = false → st.placed.card = k)

lemma stateInvariant_init (n : ℕ) : StateInvariant 0 (initState n) := by
  refine ⟨generalPosition_empty n, ?_, ?_, ?_⟩
  · simp [initState]
  · intro _ _ p hp; exact absurd hp (Finset.notMem_empty p)
  · intro _; simp [initState]

/-- **Deterministic Soundness of Every Three-Band Step (Definition 4.1)**:
    `ValidStep` preserves `StateInvariant` unconditionally, regardless of any Band-1 virtual
    hits or Band-2/Band-3 thinning deletions! -/
theorem stateInvariant_step {n k : ℕ} {st next : ProcessState n}
    (hInv : StateInvariant k st) (hStep : ValidStep st next) :
    StateInvariant (k + 1) next := by
  rcases hInv with ⟨hGP, hDisj, hNoCol, hCard⟩
  unfold ValidStep at hStep
  by_cases hAb : st.aborted = true
  · rw [if_pos hAb] at hStep
    subst hStep
    refine ⟨hGP, hDisj, hNoCol, fun hFalse => by rw [hAb] at hFalse; cases hFalse⟩
  · have hAbF : st.aborted = false := Bool.eq_false_iff.mpr hAb
    rw [if_neg hAb] at hStep
    rcases hStep with ⟨hNextAb, hP, hO⟩ | ⟨w, hwOpen, hNextAb, hP, hSub⟩
    · refine ⟨hP ▸ hGP, hP ▸ hO ▸ hDisj, hP ▸ hO ▸ hNoCol,
        fun hFalse => by rw [hNextAb] at hFalse; cases hFalse⟩
    · have hwNotMem : w ∉ st.placed := Finset.disjoint_left.mp hDisj hwOpen
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- 1. GeneralPosition (insert w st.placed)
        rw [hP]
        intro a ha b hb c hc hab hbc hac
        rcases Finset.mem_insert.mp ha with rfl | haS <;>
        rcases Finset.mem_insert.mp hb with rfl | hbS <;>
        rcases Finset.mem_insert.mp hc with rfl | hcS
        · exact absurd rfl hab
        · exact absurd rfl hab
        · exact absurd rfl hac
        · -- a = w, b ∈ S, c ∈ S
          intro hCol
          have hCol' : Collinear (toZ b) (toZ c) (toZ a) := by
            rw [collinear_symm_23, collinear_symm_12]; exact hCol
          exact hNoCol a hwOpen b hbS c hcS hbc hCol'
        · exact absurd rfl hbc
        · -- a ∈ S, b = w, c ∈ S
          intro hCol
          have hCol' : Collinear (toZ a) (toZ c) (toZ b) := by
            rw [collinear_symm_23]; exact hCol
          exact hNoCol b hwOpen a haS c hcS hac hCol'
        · -- a ∈ S, b ∈ S, c = w
          exact hNoCol c hwOpen a haS b hbS hab
        · -- a, b, c ∈ S
          exact hGP a haS b hbS c hcS hab hbc hac
      · -- 2. Disjoint next.openSet next.placed
        rw [hP, Finset.disjoint_left]
        intro v hv hvIns
        have hvDiff := hSub hv
        rw [Finset.mem_sdiff] at hvDiff
        rcases Finset.mem_insert.mp hvIns with rfl | hvS
        · apply hvDiff.2
          unfold geometricBlocked
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
        · exact Finset.disjoint_left.mp hDisj hvDiff.1 hvS
      · -- 3. No v ∈ next.openSet is collinear with any two distinct points of next.placed
        rw [hP]
        intro v hv p hp q hq hpq
        have hvDiff := hSub hv
        rw [Finset.mem_sdiff] at hvDiff
        have hvOpen : v ∈ st.openSet := hvDiff.1
        have hvNotBlocked : ¬ (v = w ∨ ∃ u ∈ st.placed, Collinear (toZ u) (toZ w) (toZ v)) := by
          intro hBad
          apply hvDiff.2
          unfold geometricBlocked
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBad⟩
        rcases Finset.mem_insert.mp hp with rfl | hpS <;>
        rcases Finset.mem_insert.mp hq with rfl | hqS
        · exact absurd rfl hpq
        · intro hCol
          apply hvNotBlocked; right
          exact ⟨q, hqS, (collinear_symm_12 (toZ q) (toZ p) (toZ v)).mpr hCol⟩
        · intro hCol
          apply hvNotBlocked; right
          exact ⟨p, hpS, hCol⟩
        · exact hNoCol v hvOpen p hpS q hqS hpq
      · -- 4. Card = k + 1
        intro _
        rw [hP, Finset.card_insert_of_notMem hwNotMem, hCard hAbF]

/-- By induction, any valid `N`-step trace starting from `initState n` satisfies `StateInvariant N`. -/
theorem stateInvariant_trace {n : ℕ} (trace : ℕ → ProcessState n)
    (hInit : trace 0 = initState n)
    (hSteps : ∀ k, ValidStep (trace k) (trace (k + 1))) :
    ∀ k, StateInvariant k (trace k) := by
  intro k
  induction k with
  | zero => rw [hInit]; exact stateInvariant_init n
  | succ k ih => exact stateInvariant_step ih (hSteps k)

/-- **Probabilistic Method Realization Bridge (Section 4.2 & Theorem 1.4 → Theorem 1.1)**:
    If there exists a finite probability space `(Ω, μ)` carrying a valid three-band process
    `trace : Ω → ℕ → ProcessState n` such that `P((trace ω N).aborted = true) < 1`, then
    there EXISTS a general-position subset `S ⊆ [0, n)²` of exact cardinality `N`, hence `N ≤ f2 n`! -/
theorem f2_ge_of_threeBand_prob_abort_lt_one {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) {n N : ℕ}
    (trace : Ω → ℕ → ProcessState n)
    (hInit : ∀ ω, trace ω 0 = initState n)
    (hSteps : ∀ ω k, ValidStep (trace ω k) (trace ω (k + 1)))
    (hAbort : μ.probOf (fun ω => (trace ω N).aborted = true) < 1) :
    ∃ S : Finset (Fin n × Fin n), GeneralPosition S ∧ S.card = N := by
  have hNot : μ.probOf (fun ω => ¬ ((trace ω N).aborted = false)) < 1 := by
    have hEq : (fun ω => ¬ ((trace ω N).aborted = false)) = (fun ω => (trace ω N).aborted = true) := by
      ext ω; cases (trace ω N).aborted <;> simp
    rw [hEq]; exact hAbort
  obtain ⟨ω, hGood⟩ := μ.exists_of_probOf_not_lt_one hNot
  have hInv := stateInvariant_trace (trace ω) (hInit ω) (hSteps ω) N
  exact ⟨(trace ω N).placed, hInv.1, hInv.2.2.2 hGood⟩

/-! ### Explicit Finite-Horizon Markov Transition Kernel Construction (Definition 4.1) -/

/-- A time-inhomogeneous finite-state Markov transition kernel over state type `S`:
    nonnegative transition probabilities summing to `1` from every state at every step `k`. -/
structure MarkovKernel (S : Type*) [Fintype S] where
  trans : ℕ → S → S → ℝ
  nonneg : ∀ k s s', 0 ≤ trans k s s'
  sum_one : ∀ k s, ∑ s' : S, trans k s s' = 1

/-- Exact path weight of a finite trajectory `ω : Fin (N + 1) → S` starting at `s₀`. -/
noncomputable def pathWeight {S : Type*} [Fintype S] [DecidableEq S]
    (K : MarkovKernel S) (s₀ : S) (N : ℕ) (ω : Fin (N + 1) → S) : ℝ :=
  (if ω 0 = s₀ then 1 else 0) *
    ∏ k : Fin N, K.trans k.1 (ω k.castSucc) (ω k.succ)

lemma pathWeight_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (K : MarkovKernel S) (s₀ : S) (N : ℕ) (ω : Fin (N + 1) → S) :
    0 ≤ pathWeight K s₀ N ω := by
  unfold pathWeight
  apply mul_nonneg
  · split_ifs <;> norm_num
  · exact Finset.prod_nonneg fun k _ => K.nonneg k.1 _ _

/-- Exact normalization `∑ ω, pathWeight K s₀ N ω = 1` by induction on horizon `N`. -/
theorem sum_pathWeight_eq_one {S : Type*} [Fintype S] [DecidableEq S]
    (K : MarkovKernel S) (s₀ : S) :
    ∀ N : ℕ, ∑ ω : Fin (N + 1) → S, pathWeight K s₀ N ω = 1
  | 0 => by
    -- Bijection between (Fin 1 → S) and S via evaluation at 0
    have hBij : ∑ ω : Fin 1 → S, pathWeight K s₀ 0 ω = ∑ s : S, (if s = s₀ then (1 : ℝ) else 0) := by
      apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) S)
      intro ω
      unfold pathWeight
      simp [Equiv.funUnique]
    rw [hBij, Finset.sum_ite_eq' Finset.univ s₀]
    simp
  | N + 1 => by
    -- Split (Fin (N + 2) → S) ≃ (Fin (N + 1) → S) × S via Fin.snocEquiv
    let hEquiv : (Fin (N + 2) → S) ≃ (Fin (N + 1) → S) × S := {
      toFun := fun ω => (fun i => ω i.castSucc, ω (Fin.last (N + 1)))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun ω => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc]
      right_inv := fun ⟨f, s⟩ =>
        Prod.ext (by ext i; simp only [Fin.snoc_castSucc]) (by simp only [Fin.snoc_last])
    }
    rw [Fintype.sum_equiv hEquiv _ (fun p => pathWeight K s₀ N p.1 * K.trans N (p.1 (Fin.last N)) p.2)]
    · rw [Fintype.sum_prod_type]
      have hInner : ∀ f : Fin (N + 1) → S,
          ∑ s : S, pathWeight K s₀ N f * K.trans N (f (Fin.last N)) s = pathWeight K s₀ N f := by
        intro f
        rw [← Finset.mul_sum, K.sum_one N (f (Fin.last N)), mul_one]
      simp_rw [hInner]
      exact sum_pathWeight_eq_one K s₀ N
    · intro ω
      unfold pathWeight
      dsimp only [hEquiv]
      rw [Fin.prod_univ_castSucc, ← mul_assoc]
      rfl

/-- Explicit `FinProbSpace` of `N`-step trajectories generated by any `MarkovKernel`. -/
noncomputable def markovPathSpace {S : Type*} [Fintype S] [DecidableEq S]
    (K : MarkovKernel S) (s₀ : S) (N : ℕ) : FinProbSpace (Fin (N + 1) → S) where
  prob := pathWeight K s₀ N
  prob_nonneg := pathWeight_nonneg K s₀ N
  sum_prob := sum_pathWeight_eq_one K s₀ N

/-- **Exact Three-Band Markov Kernel Realization Theorem**:
    Given ANY finite-state `MarkovKernel (ProcessState n)` whose positive-probability transitions
    all satisfy `ValidStep` (`K.trans k st next > 0 → ValidStep st next`), if the `N`-step abort
    probability under `markovPathSpace K (initState n) N` is strictly `< 1`, then there EXISTS
    a general-position subset `S ⊆ [0, n)²` of exact cardinality `N`! -/
theorem f2_ge_of_markov_kernel_abort_lt_one {n N : ℕ}
    [Fintype (ProcessState n)] [DecidableEq (ProcessState n)]
    (K : MarkovKernel (ProcessState n))
    (hValid : ∀ k st next, 0 < K.trans k st next → ValidStep st next)
    (hAbort : (markovPathSpace K (initState n) N).probOf
      (fun ω => (ω (Fin.last N)).aborted = true) < 1) :
    ∃ S : Finset (Fin n × Fin n), GeneralPosition S ∧ S.card = N := by
  let μ := markovPathSpace K (initState n) N
  have hNot : μ.probOf (fun ω => ¬ ((ω (Fin.last N)).aborted = false)) < 1 := by
    have hEq : (fun ω : Fin (N + 1) → ProcessState n => ¬ ((ω (Fin.last N)).aborted = false)) =
        (fun ω => (ω (Fin.last N)).aborted = true) := by
      ext ω; cases (ω (Fin.last N)).aborted <;> simp
    rw [hEq]; exact hAbort
  -- Extract a trajectory ω with strictly positive weight μ.prob ω > 0 and ¬ aborted!
  have hExistsPos : ∃ ω : Fin (N + 1) → ProcessState n, 0 < μ.prob ω ∧ (ω (Fin.last N)).aborted = false := by
    by_contra hAll
    push Not at hAll
    have hSum1 : μ.probOf (fun ω => ¬ ((ω (Fin.last N)).aborted = false)) = 1 := by
      unfold FinProbSpace.probOf
      trans (∑ ω : Fin (N + 1) → ProcessState n, μ.prob ω)
      · apply Finset.sum_congr rfl; intro ω _
        by_cases h0 : μ.prob ω = 0
        · simp [h0]
        · have hPos : 0 < μ.prob ω := lt_of_le_of_ne (μ.prob_nonneg ω) (Ne.symm h0)
          split_ifs with h
          · rfl
          · exact absurd (hAll ω hPos) h
      · exact μ.sum_prob
    linarith
  obtain ⟨ω, hPos, hNotAb⟩ := hExistsPos
  -- From 0 < pathWeight K (initState n) N ω, deduce ω 0 = initState n and every step is ValidStep!
  have hInit : ω 0 = initState n := by
    by_contra hne
    have h0 : μ.prob ω = 0 := by
      change pathWeight K (initState n) N ω = 0
      unfold pathWeight; rw [if_neg hne, zero_mul]
    linarith
  have hStepPos : ∀ k : Fin N, 0 < K.trans k.1 (ω k.castSucc) (ω k.succ) := by
    intro k
    by_contra hle
    have h0 : K.trans k.1 (ω k.castSucc) (ω k.succ) = 0 :=
      le_antisymm (not_lt.mp hle) (K.nonneg k.1 _ _)
    have hProd0 : ∏ j : Fin N, K.trans j.1 (ω j.castSucc) (ω j.succ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) h0
    have hw0 : μ.prob ω = 0 := by
      change pathWeight K (initState n) N ω = 0
      unfold pathWeight; rw [hProd0, mul_zero]
    linarith
  -- Inductively prove StateInvariant j (ω ⟨j, hj⟩) for every j ≤ N!
  have hInv : ∀ (j : ℕ) (hj : j ≤ N), StateInvariant j (ω ⟨j, Nat.lt_succ_of_le hj⟩) := by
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
      let kf : Fin N := ⟨k, hkLt⟩
      have hSt : ValidStep (ω kf.castSucc) (ω kf.succ) := hValid k _ _ (hStepPos kf)
      exact stateInvariant_step (ih (Nat.le_of_lt hkLt)) hSt
  have hFinal := hInv N le_rfl
  exact ⟨(ω (Fin.last N)).placed, hFinal.1, hFinal.2.2.2 hNotAb⟩

/-- **Additive Equalizer Identity**:
    Any nonnegative `h_act ≤ h_ceil` (`h_ceil > 0`) admits `p_eq = (h_ceil - h_act) / h_ceil ∈ [0, 1]`
    satisfying `h_act + p_eq * h_ceil = h_ceil`. For the conditional survival and sequential
    post-deletion formulas of Definition 4.1(3)–(4), see `band1_virtual_hit_exact` and
    `sequential_thinning_error_bound` below. -/
theorem equalizer_prob_sound {h_act h_ceil : ℝ} (_hAct0 : 0 ≤ h_act) (hCeilPos : 0 < h_ceil)
    (hLe : h_act ≤ h_ceil) :
    let p_eq := (h_ceil - h_act) / h_ceil
    0 ≤ p_eq ∧ p_eq ≤ 1 ∧ h_act + p_eq * h_ceil = h_ceil := by
  intro p_eq
  refine ⟨div_nonneg (sub_nonneg.mpr hLe) hCeilPos.le,
          (div_le_one hCeilPos).mpr (by linarith), ?_⟩
  dsimp only [p_eq]; field_simp [hCeilPos.ne']; ring

/-! ### Concrete Definition 4.1(1)–(4) Probability & Transition Rules -/

/-- **Zero-Division-Free Real Hit Probability `h_k^{real}(L)` (Definition 4.1(3))**:
    Sums `p_C(t_k) * |L ∩ V_k(C)| / |V_k(C)|` strictly over active polygons with `V_k(C) ≠ ∅`
    (so an active polygon emptied by independent thinning contributes `0` rather than `0 / 0`
    whenever step `k` selects a different, nonempty active polygon). -/
noncomputable def realHitProb {C Pt : Type*} [DecidableEq Pt]
    (A_cur : Finset C) (pCell : C → ℝ) (VCell : C → Finset Pt) (L : Finset Pt) : ℝ :=
  ∑ c ∈ A_cur,
    if (VCell c).card = 0 then 0
    else pCell c * (((L ∩ VCell c).card : ℝ) / ((VCell c).card : ℝ))

/-- `realHitProb` always lies in `[0, 1]` whenever `pCell ≥ 0` and `∑_{c ∈ A_cur} pCell c ≤ 1`,
    even if some active cells have `VCell c = ∅`. -/
theorem realHitProb_bounds {C Pt : Type*} [DecidableEq Pt]
    (A_cur : Finset C) (pCell : C → ℝ) (VCell : C → Finset Pt) (L : Finset Pt)
    (hp0 : ∀ c ∈ A_cur, 0 ≤ pCell c) (hpSum : ∑ c ∈ A_cur, pCell c ≤ 1) :
    0 ≤ realHitProb A_cur pCell VCell L ∧ realHitProb A_cur pCell VCell L ≤ 1 := by
  unfold realHitProb
  constructor
  · apply Finset.sum_nonneg
    intro c hc
    split_ifs
    · exact le_rfl
    · have hp := hp0 c hc
      positivity
  · calc ∑ c ∈ A_cur, (if (VCell c).card = 0 then 0
          else pCell c * (((L ∩ VCell c).card : ℝ) / ((VCell c).card : ℝ)))
        ≤ ∑ c ∈ A_cur, pCell c := by
          apply Finset.sum_le_sum
          intro c hc
          split_ifs with h0
          · exact hp0 c hc
          · have hPos : (0 : ℝ) < ((VCell c).card : ℝ) :=
              Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
            have hSub : (L ∩ VCell c).card ≤ (VCell c).card :=
              Finset.card_le_card Finset.inter_subset_right
            have hDivLe : ((L ∩ VCell c).card : ℝ) / ((VCell c).card : ℝ) ≤ 1 :=
              (div_le_one hPos).mpr (Nat.cast_le.mpr hSub)
            calc pCell c * (((L ∩ VCell c).card : ℝ) / ((VCell c).card : ℝ))
                ≤ pCell c * 1 := mul_le_mul_of_nonneg_left hDivLe (hp0 c hc)
              _ = pCell c := mul_one _
      _ ≤ 1 := hpSum

/-- **Clamped Band-1 Virtual-Hit Probability `p_virt(L; k)` (Definition 4.1(3), Eq. (4.13))**:
    `min(1, max(0, (target - h_real) / (1 - h_real)))` (with `0` when `h_real = 1`). -/
noncomputable def virtualHitProb (target h_real : ℝ) : ℝ :=
  if h_real = 1 then 0 else min 1 (max 0 ((target - h_real) / (1 - h_real)))

theorem virtualHitProb_bounds (target h_real : ℝ) :
    0 ≤ virtualHitProb target h_real ∧ virtualHitProb target h_real ≤ 1 := by
  unfold virtualHitProb
  split_ifs
  · norm_num
  · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- **Exact Band-1 Virtual-Hit Equalization (`band1_virtual_hit_exact`, Definition 4.1(3))**:
    Whenever `0 ≤ h_real ≤ target ≤ 1` and `h_real < 1`, `virtualHitProb target h_real ∈ [0, 1]`
    and the combined hit probability `h_real + (1 - h_real) * p_virt` equals `target` identically. -/
theorem band1_virtual_hit_exact {target h_real : ℝ}
    (_h0 : 0 ≤ h_real) (hLe : h_real ≤ target) (hT1 : target ≤ 1) (hLt1 : h_real < 1) :
    h_real + (1 - h_real) * virtualHitProb target h_real = target := by
  unfold virtualHitProb
  have hNe1 : h_real ≠ 1 := hLt1.ne
  have hDenPos : 0 < 1 - h_real := sub_pos.mpr hLt1
  rw [if_neg hNe1]
  have hFrac0 : 0 ≤ (target - h_real) / (1 - h_real) :=
    div_nonneg (sub_nonneg.mpr hLe) hDenPos.le
  have hFrac1 : (target - h_real) / (1 - h_real) ≤ 1 :=
    (div_le_one hDenPos).mpr (by linarith)
  rw [max_eq_right hFrac0, min_eq_right hFrac1]
  field_simp [hDenPos.ne']
  ring

/-- **Sequential Post-Deletion Thinning Identity (`band2_sequential_thinning_identity`, Definition 4.1(4))**:
    Because Step (4) thinning executes *after* Step (2)–(3) geometric/virtual deletion, applying
    thinning probability `H - h` to sites surviving deletion probability `h` yields combined deletion
    probability `h + (1 - h) * (H - h) = H - h * (H - h)`, with nonnegative second-order deficit
    `h * (H - h) ≤ h * H` whenever `0 ≤ h ≤ H`. -/
theorem band2_sequential_thinning_identity (h H : ℝ) :
    h + (1 - h) * (H - h) = H - h * (H - h) := by
  ring

/-- **General Sequential Thinning Composition & Remainder Bound (`sequential_thinning_error_bound`)**:
    For any Step (1)–(3) deletion probability `h_geo ∈ [0, 1]` and Step (4) independent thinning
    probability `p_thin ∈ [0, 1]`, the combined single-step deletion probability
    `h_tot = h_geo + (1 - h_geo) * p_thin` lies in `[0, 1]` and differs from the additive sum
    `h_geo + p_thin` by `-h_geo * p_thin` (so `|h_tot - (h_geo + p_thin)| = h_geo * p_thin`). -/
theorem sequential_thinning_error_bound {h_geo p_thin : ℝ}
    (hh0 : 0 ≤ h_geo) (hh1 : h_geo ≤ 1) (hp0 : 0 ≤ p_thin) (hp1 : p_thin ≤ 1) :
    let h_tot := h_geo + (1 - h_geo) * p_thin
    0 ≤ h_tot ∧ h_tot ≤ 1 ∧
    h_tot = h_geo + p_thin - h_geo * p_thin ∧
    |h_tot - (h_geo + p_thin)| = h_geo * p_thin := by
  intro h_tot
  have h1m : 0 ≤ 1 - h_geo := sub_nonneg.mpr hh1
  refine ⟨by dsimp only [h_tot]; positivity, ?_, by dsimp only [h_tot]; ring, ?_⟩
  · dsimp only [h_tot]
    nlinarith
  · have hSub : h_tot - (h_geo + p_thin) = -(h_geo * p_thin) := by dsimp only [h_tot]; ring
    rw [hSub, abs_neg, abs_of_nonneg (mul_nonneg hh0 hp0)]

/-- **Concrete Three-Band Step Transition Function (Definition 4.1(1)–(4))**:
    Explicitly encodes:
    - freezing once `st.aborted = true`,
    - selecting `c ∈ A_cur k` with probability `pCell k c`,
    - setting `aborted := true` (freezing `placed` and `openSet`) if `V_k(c) = ∅`,
    - otherwise choosing `w ∈ V_k(c)` uniformly with probability `1 / |V_k(c)|` and sampling the
      surviving open set `V' ⊆ st.openSet \ geometricBlocked st.placed w` from `delWeight k st w V'`
      (the joint law of Step (3) Band-1 virtual closures and Step (4) independent site thinning). -/
noncomputable def concreteThreeBandTrans {n : ℕ} {C : Type*}
    (A_cur : ℕ → Finset C) (pCell : ℕ → C → ℝ)
    (VCell : ProcessState n → C → Finset (Fin n × Fin n))
    (delWeight : ℕ → ProcessState n → Fin n × Fin n → Finset (Fin n × Fin n) → ℝ)
    (k : ℕ) (st next : ProcessState n) : ℝ :=
  if st.aborted then
    if next = st then 1 else 0
  else
    ∑ c ∈ A_cur k, pCell k c * (
      if (VCell st c).card = 0 then
        if next = { st with aborted := true } then 1 else 0
      else
        (1 / ((VCell st c).card : ℝ)) *
          ∑ w ∈ VCell st c,
            ∑ V' ∈ (st.openSet \ geometricBlocked st.placed w).powerset,
              delWeight k st w V' *
                (if next = ⟨insert w st.placed, V', false⟩ then 1 else 0))

/-- **Concrete Three-Band `MarkovKernel` Construction (`concreteThreeBandKernel`)**:
    Proves that `concreteThreeBandTrans` forms a normalized `MarkovKernel (ProcessState n)`. -/
noncomputable def concreteThreeBandKernel {n : ℕ} {C : Type*}
    [Fintype (ProcessState n)]
    (A_cur : ℕ → Finset C) (pCell : ℕ → C → ℝ)
    (VCell : ProcessState n → C → Finset (Fin n × Fin n))
    (delWeight : ℕ → ProcessState n → Fin n × Fin n → Finset (Fin n × Fin n) → ℝ)
    (hp0 : ∀ k c, c ∈ A_cur k → 0 ≤ pCell k c)
    (hpSum : ∀ k, ∑ c ∈ A_cur k, pCell k c = 1)
    (hd0 : ∀ k st w V', V' ∈ (st.openSet \ geometricBlocked st.placed w).powerset →
      0 ≤ delWeight k st w V')
    (hdSum : ∀ k st w,
      ∑ V' ∈ (st.openSet \ geometricBlocked st.placed w).powerset, delWeight k st w V' = 1) :
    MarkovKernel (ProcessState n) where
  trans := concreteThreeBandTrans A_cur pCell VCell delWeight
  nonneg := by
    intro k st next
    unfold concreteThreeBandTrans
    cases hAb : st.aborted
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply Finset.sum_nonneg
      intro c hc
      apply mul_nonneg (hp0 k c hc)
      by_cases hCard0 : (VCell st c).card = 0
      · simp only [hCard0, ↓reduceIte]
        by_cases hEq : next = { st with aborted := true } <;> simp [hEq]
      · simp only [hCard0, ↓reduceIte]
        apply mul_nonneg (by positivity)
        apply Finset.sum_nonneg
        intro w _
        apply Finset.sum_nonneg
        intro V' hV'
        apply mul_nonneg (hd0 k st w V' hV')
        by_cases hEq : next = ⟨insert w st.placed, V', false⟩ <;> simp [hEq]
    · simp only [↓reduceIte]
      by_cases hEq : next = st <;> simp [hEq]
  sum_one := by
    intro k st
    unfold concreteThreeBandTrans
    cases hAb : st.aborted
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_comm]
      have hPerC : ∀ c ∈ A_cur k,
          ∑ next : ProcessState n, pCell k c * (
            if (VCell st c).card = 0 then
              if next = { st with aborted := true } then 1 else 0
            else
              (1 / ((VCell st c).card : ℝ)) *
                ∑ w ∈ VCell st c,
                  ∑ V' ∈ (st.openSet \ geometricBlocked st.placed w).powerset,
                    delWeight k st w V' *
                      (if next = ⟨insert w st.placed, V', false⟩ then 1 else 0)) =
          pCell k c := by
        intro c _
        rw [← Finset.mul_sum]
        suffices hInner : (∑ next : ProcessState n,
            if (VCell st c).card = 0 then
              if next = { st with aborted := true } then (1 : ℝ) else 0
            else
              (1 / ((VCell st c).card : ℝ)) *
                ∑ w ∈ VCell st c,
                  ∑ V' ∈ (st.openSet \ geometricBlocked st.placed w).powerset,
                    delWeight k st w V' *
                      (if next = ⟨insert w st.placed, V', false⟩ then 1 else 0)) = 1 by
          rw [hInner, mul_one]
        by_cases hCard0 : (VCell st c).card = 0
        · simp only [hCard0, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
        · simp only [hCard0, ↓reduceIte]
          rw [← Finset.mul_sum, Finset.sum_comm]
          have hPerW : ∀ w ∈ VCell st c,
              ∑ next : ProcessState n,
                ∑ V' ∈ (st.openSet \ geometricBlocked st.placed w).powerset,
                  delWeight k st w V' *
                    (if next = ⟨insert w st.placed, V', false⟩ then (1 : ℝ) else 0) = 1 := by
            intro w _
            rw [Finset.sum_comm]
            have hPerV : ∀ V' ∈ (st.openSet \ geometricBlocked st.placed w).powerset,
                ∑ next : ProcessState n,
                  delWeight k st w V' *
                    (if next = ⟨insert w st.placed, V', false⟩ then (1 : ℝ) else 0) =
                delWeight k st w V' := by
              intro V' _
              rw [← Finset.mul_sum]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
            rw [Finset.sum_congr rfl hPerV]
            exact hdSum k st w
          rw [Finset.sum_congr rfl hPerW, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hPos : ((VCell st c).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hCard0
          exact one_div_mul_cancel hPos
      rw [Finset.sum_congr rfl hPerC]
      exact hpSum k
    · simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]

/-- **Every Positive-Probability Transition of `concreteThreeBandTrans` Satisfies `ValidStep`**:
    Links the concrete cell-selection + virtual-hit + thinning Markov chain directly to
    `f2_ge_of_markov_kernel_abort_lt_one`! -/
theorem concreteThreeBandTrans_validStep {n : ℕ} {C : Type*}
    (A_cur : ℕ → Finset C) (pCell : ℕ → C → ℝ)
    (VCell : ProcessState n → C → Finset (Fin n × Fin n))
    (delWeight : ℕ → ProcessState n → Fin n × Fin n → Finset (Fin n × Fin n) → ℝ)
    (hVSub : ∀ st c, VCell st c ⊆ st.openSet)
    (hp0 : ∀ k c, c ∈ A_cur k → 0 ≤ pCell k c)
    (k : ℕ) (st next : ProcessState n)
    (hPos : 0 < concreteThreeBandTrans A_cur pCell VCell delWeight k st next) :
    ValidStep st next := by
  unfold concreteThreeBandTrans at hPos
  unfold ValidStep
  cases hAb : st.aborted
  · rw [hAb] at hPos
    simp only [Bool.false_eq_true, ↓reduceIte] at hPos ⊢
    obtain ⟨c, hc, hcPos⟩ : ∃ c ∈ A_cur k, 0 < pCell k c * (
        if (VCell st c).card = 0 then
          if next = { st with aborted := true } then (1 : ℝ) else 0
        else
          (1 / ((VCell st c).card : ℝ)) *
            ∑ w ∈ VCell st c,
              ∑ V' ∈ (st.openSet \ geometricBlocked st.placed w).powerset,
                delWeight k st w V' *
                  (if next = ⟨insert w st.placed, V', false⟩ then 1 else 0)) := by
      by_contra hAll
      push Not at hAll
      have hZero : ∑ c ∈ A_cur k, pCell k c * (
          if (VCell st c).card = 0 then
            if next = { st with aborted := true } then (1 : ℝ) else 0
          else
            (1 / ((VCell st c).card : ℝ)) *
              ∑ w ∈ VCell st c,
                ∑ V' ∈ (st.openSet \ geometricBlocked st.placed w).powerset,
                  delWeight k st w V' *
                    (if next = ⟨insert w st.placed, V', false⟩ then 1 else 0)) ≤ 0 := by
        calc _ ≤ ∑ _c ∈ A_cur k, (0 : ℝ) := Finset.sum_le_sum hAll
          _ = 0 := Finset.sum_const_zero
      exact absurd hPos (not_lt_of_ge hZero)
    by_cases hCard0 : (VCell st c).card = 0
    · simp only [hCard0, ↓reduceIte] at hcPos
      left
      by_contra hBad
      have hne : next ≠ { st with aborted := true } := fun hEq => hBad (by subst hEq; simp)
      simp only [hne, ↓reduceIte, mul_zero] at hcPos
      exact lt_irrefl 0 hcPos
    · simp only [hCard0, ↓reduceIte] at hcPos
      right
      obtain ⟨w, hwC, hwPos⟩ : ∃ w ∈ VCell st c,
          0 < ∑ V' ∈ (st.openSet \ geometricBlocked st.placed w).powerset,
                delWeight k st w V' *
                  (if next = ⟨insert w st.placed, V', false⟩ then (1 : ℝ) else 0) := by
        by_contra hAllW
        push Not at hAllW
        have hSumW : ∑ w ∈ VCell st c,
            ∑ V' ∈ (st.openSet \ geometricBlocked st.placed w).powerset,
              delWeight k st w V' *
                (if next = ⟨insert w st.placed, V', false⟩ then (1 : ℝ) else 0) ≤ 0 := by
          calc _ ≤ ∑ _w ∈ VCell st c, (0 : ℝ) := Finset.sum_le_sum hAllW
            _ = 0 := Finset.sum_const_zero
        have hFactorNN : 0 ≤ pCell k c * (1 / ((VCell st c).card : ℝ)) :=
          mul_nonneg (hp0 k c hc) (by positivity)
        have hLe0 : pCell k c * ((1 / ((VCell st c).card : ℝ)) *
            ∑ w ∈ VCell st c,
              ∑ V' ∈ (st.openSet \ geometricBlocked st.placed w).powerset,
                delWeight k st w V' *
                  (if next = ⟨insert w st.placed, V', false⟩ then (1 : ℝ) else 0)) ≤ 0 := by
          rw [← mul_assoc]
          exact mul_nonpos_of_nonneg_of_nonpos hFactorNN hSumW
        exact absurd hcPos (not_lt_of_ge hLe0)
      obtain ⟨V', hV'Pow, hV'Pos⟩ : ∃ V' ∈ (st.openSet \ geometricBlocked st.placed w).powerset,
          0 < delWeight k st w V' *
                (if next = ⟨insert w st.placed, V', false⟩ then (1 : ℝ) else 0) := by
        by_contra hAllV
        push Not at hAllV
        have hSumV : ∑ V' ∈ (st.openSet \ geometricBlocked st.placed w).powerset,
            delWeight k st w V' *
              (if next = ⟨insert w st.placed, V', false⟩ then (1 : ℝ) else 0) ≤ 0 := by
          calc _ ≤ ∑ _V' ∈ (st.openSet \ geometricBlocked st.placed w).powerset, (0 : ℝ) :=
                  Finset.sum_le_sum hAllV
            _ = 0 := Finset.sum_const_zero
        exact absurd hwPos (not_lt_of_ge hSumV)
      have hNextEq : next = ⟨insert w st.placed, V', false⟩ := by
        by_contra hne
        simp only [hne, ↓reduceIte, mul_zero] at hV'Pos
        exact lt_irrefl 0 hV'Pos
      subst hNextEq
      exact ⟨w, hVSub st c hwC, rfl, rfl, Finset.mem_powerset.mp hV'Pow⟩
  · rw [hAb] at hPos
    simp only [↓reduceIte] at hPos ⊢
    by_contra hne
    simp only [hne, ↓reduceIte] at hPos
    exact lt_irrefl 0 hPos

/-! ### Complete Band-1 Line-State Process & Self-Contained Markov Kernel (Definition 4.1(1)–(4)) -/

/-- **Full State Space of Definition 4.1 (`FullProcessState n L_idx`)**:
    Records `(S_k, V_k, σ_k, aborted)` explicitly, including the Band-1 line occupancy counters
    `lineState : L_idx → Fin 3` (`σ(L) ∈ {0, 1, 2}`):
    - `0`: unhit open Band-1 line,
    - `1`: hit once (either by a real placement `w ∈ L` or a virtual hit in Step (3)), so the next
      real or virtual hit closes `L` and deletes `L ∩ V`,
    - `2`: closed Band-1 line (`L ∩ V` deleted). -/
structure FullProcessState (n : ℕ) (L_idx : Type*) where
  placed : Finset (Fin n × Fin n)
  openSet : Finset (Fin n × Fin n)
  lineState : L_idx → Fin 3
  aborted : Bool

/-- Concrete `Fintype` instance on `FullProcessState n L_idx`. -/
noncomputable instance instFintypeFullProcessState (n : ℕ) (L_idx : Type*)
    [Fintype L_idx] : Fintype (FullProcessState n L_idx) :=
  Fintype.ofEquiv
    (Finset (Fin n × Fin n) × Finset (Fin n × Fin n) × (L_idx → Fin 3) × Bool)
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
      invFun := fun s => (s.placed, s.openSet, s.lineState, s.aborted)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- Projection forgetting `lineState` to interface with `ProcessState` invariants. -/
def FullProcessState.toProcessState {n : ℕ} {L_idx : Type*}
    (st : FullProcessState n L_idx) : ProcessState n :=
  ⟨st.placed, st.openSet, st.aborted⟩

/-- Initial full state `(S_0 = ∅, V_0 = [0, n)², σ_0 ≡ 0, aborted = false)` of Definition 4.1. -/
def initFullState (n : ℕ) (L_idx : Type*) : FullProcessState n L_idx where
  placed := ∅
  openSet := Finset.univ
  lineState := fun _ => 0
  aborted := false

@[simp]
lemma initFullState_toProcessState (n : ℕ) (L_idx : Type*) :
    (initFullState n L_idx).toProcessState = initState n := rfl

/-- Capped Band-1 state increment `σ ↦ min(2, σ + 1)` on `Fin 3` (`0 ↦ 1`, `1 ↦ 2`, `2 ↦ 2`). -/
def bumpLineState (s : Fin 3) : Fin 3 :=
  if h : s.1 < 2 then ⟨s.1 + 1, by omega⟩ else ⟨2, by decide⟩

@[simp] lemma bumpLineState_zero : bumpLineState 0 = 1 := rfl
@[simp] lemma bumpLineState_one : bumpLineState 1 = 2 := rfl
@[simp] lemma bumpLineState_two : bumpLineState 2 = 2 := rfl

/-- **Exact Deterministic One-Step Update Given Coins (`stepFromCoins`, Definition 4.1(2)–(4))**:
    Given current state `st`, chosen placement `w ∈ V_k(C_k)`, Band-1 virtual coins `virtCoins : L_idx → Bool`,
    and independent site-thinning coins `thinCoins : (Fin n × Fin n) → Bool`:
    - **Step (2)**: deletes `geometricBlocked st.placed w` AND deletes all sites on any Band-1 line `l`
      containing `w` that already had `st.lineState l = 1` (closing `l`), and increments `σ(l)` for all `l ∋ w`;
    - **Step (3)**: for each open Band-1 line `l` (`st.lineState l < 2`) with `w ∉ linePts l` and
      `virtCoins l = true`, increments `σ(l)` and, if `σ(l)` reaches `2`, deletes `linePts l`;
    - **Step (4)**: deletes from the surviving open set every site `v` with `thinCoins v = true`. -/
noncomputable def stepFromCoins {n : ℕ} {L_idx : Type*} [Fintype L_idx]
    (linePts : L_idx → Finset (Fin n × Fin n))
    (st : FullProcessState n L_idx) (w : Fin n × Fin n)
    (virtCoins : L_idx → Bool) (thinCoins : (Fin n × Fin n) → Bool) :
    FullProcessState n L_idx :=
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
  let survAfter3 := st.openSet \ (geometricBlocked st.placed w ∪ realClosedPts ∪ virtClosedPts)
  let nextOpen := survAfter3.filter (fun v => thinCoins v = false)
  ⟨insert w st.placed, nextOpen, nextLine, false⟩

/-- Every coin realization of `stepFromCoins` from `w ∈ st.openSet` (when `st.aborted = false`)
    projects to a valid geometric step `ValidStep st.toProcessState (...)`. -/
theorem stepFromCoins_validStep {n : ℕ} {L_idx : Type*} [Fintype L_idx]
    (linePts : L_idx → Finset (Fin n × Fin n))
    (st : FullProcessState n L_idx) (hNotAb : st.aborted = false)
    {w : Fin n × Fin n} (hw : w ∈ st.openSet)
    (virtCoins : L_idx → Bool) (thinCoins : (Fin n × Fin n) → Bool) :
    ValidStep st.toProcessState
      (stepFromCoins linePts st w virtCoins thinCoins).toProcessState := by
  unfold ValidStep FullProcessState.toProcessState stepFromCoins
  dsimp only
  rw [hNotAb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  right
  refine ⟨w, hw, trivial, rfl, ?_⟩
  intro v hv
  have hvSurv : v ∈ st.openSet \
      (geometricBlocked st.placed w ∪
        ((Finset.univ : Finset L_idx).biUnion fun l =>
          if w ∈ linePts l ∧ st.lineState l = 1 then linePts l else ∅) ∪
        ((Finset.univ : Finset L_idx).biUnion fun l =>
          if ((st.lineState l).1 < 2 ∧ w ∉ linePts l ∧ virtCoins l = true) ∧
              (if (st.lineState l).1 < 2 ∧ w ∉ linePts l ∧ virtCoins l = true then
                bumpLineState (if w ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l)
               else if w ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l) = 2
          then linePts l else ∅)) := (Finset.mem_filter.mp hv).1
  rw [Finset.mem_sdiff] at hvSurv ⊢
  refine ⟨hvSurv.1, fun hGeo => hvSurv.2 ?_⟩
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hGeo)

/-- **Two-Step Virtual-Hit State Memory & Line Closure (`virtual_hit_two_step_closure`)**:
    Demonstrates that `FullProcessState` captures the exact stateful behavior of `σ(L)` in
    Definition 4.1(2)–(3):
    1. A virtual hit at `σ(l) = 0` (`w₁ ∉ linePts l`, `virtCoins₁ l = true`) advances `lineState l`
       from `0` to `1` even without placing a point on `l`;
    2. A subsequent real hit (`w₂ ∈ linePts l`) OR second virtual hit (`w₂ ∉ linePts l ∧ virtCoins₂ l = true`)
       advances `lineState l` from `1` to `2` and deletes all remaining open points on `linePts l`! -/
theorem virtual_hit_two_step_closure {n : ℕ} {L_idx : Type*} [Fintype L_idx]
    (linePts : L_idx → Finset (Fin n × Fin n))
    (st : FullProcessState n L_idx) (l : L_idx)
    (h0 : st.lineState l = 0)
    {w₁ : Fin n × Fin n} (hw₁ : w₁ ∉ linePts l)
    {virtCoins₁ : L_idx → Bool} (hv₁ : virtCoins₁ l = true)
    (thinCoins₁ : (Fin n × Fin n) → Bool)
    (w₂ : Fin n × Fin n) (virtCoins₂ : L_idx → Bool) (thinCoins₂ : (Fin n × Fin n) → Bool)
    (hHit₂ : w₂ ∈ linePts l ∨ (w₂ ∉ linePts l ∧ virtCoins₂ l = true)) :
    let st₁ := stepFromCoins linePts st w₁ virtCoins₁ thinCoins₁
    let st₂ := stepFromCoins linePts st₁ w₂ virtCoins₂ thinCoins₂
    st₁.lineState l = 1 ∧ st₂.lineState l = 2 ∧ Disjoint st₂.openSet (linePts l) := by
  intro st₁ st₂
  have hSt1 : st₁.lineState l = 1 := by
    show (stepFromCoins linePts st w₁ virtCoins₁ thinCoins₁).lineState l = 1
    unfold stepFromCoins
    dsimp only
    have hVF : (st.lineState l).1 < 2 ∧ w₁ ∉ linePts l ∧ virtCoins₁ l = true := by
      rw [h0]; exact ⟨by decide, hw₁, hv₁⟩
    simp [hVF, h0]
  refine ⟨hSt1, ?_, ?_⟩
  · show (stepFromCoins linePts st₁ w₂ virtCoins₂ thinCoins₂).lineState l = 2
    unfold stepFromCoins
    dsimp only
    rcases hHit₂ with hw₂In | ⟨hw₂Out, hv₂⟩
    · simp [hw₂In, hSt1]
    · have hVF₂ : (st₁.lineState l).1 < 2 ∧ w₂ ∉ linePts l ∧ virtCoins₂ l = true := by
        rw [hSt1]; exact ⟨by decide, hw₂Out, hv₂⟩
      simp [hVF₂, hSt1]
  · rw [Finset.disjoint_left]
    intro v hvOpen hvLine
    change v ∈ (stepFromCoins linePts st₁ w₂ virtCoins₂ thinCoins₂).openSet at hvOpen
    unfold stepFromCoins at hvOpen
    dsimp only at hvOpen
    have hvSurv := (Finset.mem_filter.mp hvOpen).1
    rw [Finset.mem_sdiff] at hvSurv
    apply hvSurv.2
    rcases hHit₂ with hw₂In | ⟨hw₂Out, hv₂⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, ?_⟩
      simp [hw₂In, hSt1, hvLine]
    · apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, ?_⟩
      have hVF₂ : (st₁.lineState l).1 < 2 ∧ w₂ ∉ linePts l ∧ virtCoins₂ l = true := by
        rw [hSt1]; exact ⟨by decide, hw₂Out, hv₂⟩
      simp [hVF₂, hSt1, hvLine]

/-- Complete schedule & geometric specification for **Definition 4.1(1)–(4)** on `[0, n)²`,
    requiring zero external `delWeight` oracles. -/
structure ThreeBandSpec (n : ℕ) (C L_idx : Type*) where
  A_cur : ℕ → Finset C
  pCell : ℕ → C → ℝ
  hp0 : ∀ k c, c ∈ A_cur k → 0 ≤ pCell k c
  hpSum : ∀ k, ∑ c ∈ A_cur k, pCell k c = 1
  cellPts : C → Finset (Fin n × Fin n)
  linePts : L_idx → Finset (Fin n × Fin n)
  targetRate : ℕ → L_idx → ℝ
  isBand2Triple : Fin n × Fin n → Fin n × Fin n → Fin n × Fin n → Prop
  livePts : ℕ → Finset (Fin n × Fin n)
  hLowMax : ℕ → ℝ
  pSub : ℕ → (Fin n × Fin n) → ℝ

/-- State-determined Band-1 virtual-hit probability `p_virt(l; k)` from Definition 4.1(3) Eq. (4.13)
    (`0` once `st.lineState l = 2`, and `virtualHitProb` applied to `realHitProb` when `σ(l) < 2`). -/
noncomputable def pVirtOfState {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx) (l : L_idx) : ℝ :=
  if (st.lineState l).1 < 2 then
    virtualHitProb (spec.targetRate k l)
      (realHitProb (spec.A_cur k) (spec.pCell k)
        (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l))
  else 0

lemma pVirtOfState_bounds {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx) (l : L_idx) :
    0 ≤ pVirtOfState spec k st l ∧ pVirtOfState spec k st l ≤ 1 := by
  unfold pVirtOfState
  split_ifs
  · exact virtualHitProb_bounds _ _
  · norm_num

/-- State-determined Band-2 geometric deletion probability `h_k^{Band2}(v)` in Definition 4.1(4). -/
noncomputable def band2DelProb {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (v : Fin n × Fin n) : ℝ :=
  realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c)
    (st.openSet.filter fun w => ∃ p ∈ st.placed, spec.isBand2Triple p w v)

/-- State-determined Step (4) site-regularization thinning probability `p_thin(v; k)` from Eq. (4.14). -/
noncomputable def pThinOfState {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (v : Fin n × Fin n) : ℝ :=
  if v ∈ st.openSet ∩ spec.livePts k then
    min 1 (max 0 (max 0 (spec.hLowMax k - band2DelProb spec k st v) + spec.pSub k v))
  else 0

lemma pThinOfState_bounds {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    (v : Fin n × Fin n) :
    0 ≤ pThinOfState spec k st v ∧ pThinOfState spec k st v ≤ 1 := by
  unfold pThinOfState
  split_ifs
  · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  · norm_num

/-- **Complete Self-Contained Transition Function of Definition 4.1(1)–(4) (`fullThreeBandTrans`)**:
    Computes exact transition probabilities on `FullProcessState n L_idx` directly from
    cell selection `pCell`, uniform site choice in `st.openSet ∩ spec.cellPts c`, independent
    Band-1 virtual-hit coins `bernWeight (pVirtOfState spec k st)`, and independent post-deletion
    thinning coins `bernWeight (pThinOfState spec k st)`. -/
noncomputable def fullThreeBandTrans {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st next : FullProcessState n L_idx) : ℝ :=
  if st.aborted then
    if next = st then 1 else 0
  else
    ∑ c ∈ spec.A_cur k, spec.pCell k c * (
      let Vc := st.openSet ∩ spec.cellPts c
      if Vc.card = 0 then
        if next = { st with aborted := true } then 1 else 0
      else
        (1 / (Vc.card : ℝ)) *
          ∑ w ∈ Vc,
            ∑ virtCoins : L_idx → Bool,
              bernWeight (pVirtOfState spec k st) virtCoins *
                ∑ thinCoins : (Fin n × Fin n) → Bool,
                  bernWeight (pThinOfState spec k st) thinCoins *
                    (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then 1 else 0))

/-- **Complete Self-Contained `MarkovKernel (FullProcessState n L_idx)` (`fullThreeBandKernel`)**:
    Proves nonnegativity and exact normalization `∑ next, fullThreeBandTrans spec k st next = 1`
    for Definition 4.1(1)–(4) with `lineState : L_idx → Fin 3` and zero external `delWeight`. -/
noncomputable def fullThreeBandKernel {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) : MarkovKernel (FullProcessState n L_idx) where
  trans := fullThreeBandTrans spec
  nonneg := by
    intro k st next
    unfold fullThreeBandTrans
    cases hAb : st.aborted
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply Finset.sum_nonneg
      intro c hc
      apply mul_nonneg (spec.hp0 k c hc)
      by_cases hCard0 : (st.openSet ∩ spec.cellPts c).card = 0
      · simp only [hCard0, ↓reduceIte]
        by_cases hEq : next = { st with aborted := true } <;> simp [hEq]
      · simp only [hCard0, ↓reduceIte]
        apply mul_nonneg (by positivity)
        apply Finset.sum_nonneg
        intro w _
        apply Finset.sum_nonneg
        intro virtCoins _
        have hvNN := bernWeight_nonneg
          (fun l => (pVirtOfState_bounds spec k st l).1)
          (fun l => (pVirtOfState_bounds spec k st l).2) virtCoins
        apply mul_nonneg hvNN
        apply Finset.sum_nonneg
        intro thinCoins _
        have htNN := bernWeight_nonneg
          (fun v => (pThinOfState_bounds spec k st v).1)
          (fun v => (pThinOfState_bounds spec k st v).2) thinCoins
        apply mul_nonneg htNN
        by_cases hEq : next = stepFromCoins spec.linePts st w virtCoins thinCoins <;> simp [hEq]
    · simp only [↓reduceIte]
      by_cases hEq : next = st <;> simp [hEq]
  sum_one := by
    intro k st
    unfold fullThreeBandTrans
    cases hAb : st.aborted
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_comm]
      have hPerC : ∀ c ∈ spec.A_cur k,
          ∑ next : FullProcessState n L_idx, spec.pCell k c * (
            let Vc := st.openSet ∩ spec.cellPts c
            if Vc.card = 0 then
              if next = { st with aborted := true } then 1 else 0
            else
              (1 / (Vc.card : ℝ)) *
                ∑ w ∈ Vc,
                  ∑ virtCoins : L_idx → Bool,
                    bernWeight (pVirtOfState spec k st) virtCoins *
                      ∑ thinCoins : (Fin n × Fin n) → Bool,
                        bernWeight (pThinOfState spec k st) thinCoins *
                          (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then 1 else 0)) =
          spec.pCell k c := by
        intro c _
        rw [← Finset.mul_sum]
        suffices hInner : (∑ next : FullProcessState n L_idx,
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
                          (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then 1 else 0)) = 1 by
          rw [hInner, mul_one]
        dsimp only
        by_cases hCard0 : (st.openSet ∩ spec.cellPts c).card = 0
        · simp only [hCard0, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
        · simp only [hCard0, ↓reduceIte]
          rw [← Finset.mul_sum, Finset.sum_comm]
          have hPerW : ∀ w ∈ st.openSet ∩ spec.cellPts c,
              ∑ next : FullProcessState n L_idx,
                ∑ virtCoins : L_idx → Bool,
                  bernWeight (pVirtOfState spec k st) virtCoins *
                    ∑ thinCoins : (Fin n × Fin n) → Bool,
                      bernWeight (pThinOfState spec k st) thinCoins *
                        (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then (1 : ℝ) else 0) = 1 := by
            intro w _
            rw [Finset.sum_comm]
            have hPerVirt : ∀ virtCoins : L_idx → Bool,
                ∑ next : FullProcessState n L_idx,
                  bernWeight (pVirtOfState spec k st) virtCoins *
                    ∑ thinCoins : (Fin n × Fin n) → Bool,
                      bernWeight (pThinOfState spec k st) thinCoins *
                        (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then (1 : ℝ) else 0) =
                bernWeight (pVirtOfState spec k st) virtCoins := by
              intro virtCoins
              rw [← Finset.mul_sum, Finset.sum_comm]
              have hPerThin : ∀ thinCoins : (Fin n × Fin n) → Bool,
                  ∑ next : FullProcessState n L_idx,
                    bernWeight (pThinOfState spec k st) thinCoins *
                      (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then (1 : ℝ) else 0) =
                  bernWeight (pThinOfState spec k st) thinCoins := by
                intro thinCoins
                rw [← Finset.mul_sum]
                simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
              rw [Finset.sum_congr rfl fun t _ => hPerThin t, sum_bernWeight, mul_one]
            rw [Finset.sum_congr rfl fun v _ => hPerVirt v, sum_bernWeight]
          rw [Finset.sum_congr rfl hPerW, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hPos : ((st.openSet ∩ spec.cellPts c).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hCard0
          exact one_div_mul_cancel hPos
      rw [Finset.sum_congr rfl hPerC]
      exact spec.hpSum k
    · simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]

/-- **Every Positive-Probability Step of `fullThreeBandTrans` Projects to `ValidStep`**:
    Proves that the complete stateful three-band Markov chain (with `σ(L) ∈ {0, 1, 2}`) preserves
    `StateInvariant` at every step! -/
theorem fullThreeBandTrans_validStep {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st next : FullProcessState n L_idx)
    (hPos : 0 < fullThreeBandTrans spec k st next) :
    ValidStep st.toProcessState next.toProcessState := by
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
      by_contra hAll
      push Not at hAll
      have hZero : ∑ c ∈ spec.A_cur k, spec.pCell k c * (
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
                        (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then 1 else 0)) ≤ 0 := by
        calc _ ≤ ∑ _c ∈ spec.A_cur k, (0 : ℝ) := Finset.sum_le_sum hAll
          _ = 0 := Finset.sum_const_zero
      exact absurd hPos (not_lt_of_ge hZero)
    dsimp only at hcPos
    by_cases hCard0 : (st.openSet ∩ spec.cellPts c).card = 0
    · simp only [hCard0, ↓reduceIte] at hcPos
      have hNextEq : next = { st with aborted := true } := by
        by_contra hne
        simp only [hne, ↓reduceIte, mul_zero] at hcPos
        exact lt_irrefl 0 hcPos
      subst hNextEq
      unfold ValidStep FullProcessState.toProcessState
      dsimp only
      rw [hAb]
      simp
    · simp only [hCard0, ↓reduceIte] at hcPos
      obtain ⟨w, hwVc, hwPos⟩ : ∃ w ∈ st.openSet ∩ spec.cellPts c,
          0 < ∑ virtCoins : L_idx → Bool,
                bernWeight (pVirtOfState spec k st) virtCoins *
                  ∑ thinCoins : (Fin n × Fin n) → Bool,
                    bernWeight (pThinOfState spec k st) thinCoins *
                      (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then (1 : ℝ) else 0) := by
        by_contra hAllW
        push Not at hAllW
        have hSumW : ∑ w ∈ st.openSet ∩ spec.cellPts c,
            ∑ virtCoins : L_idx → Bool,
              bernWeight (pVirtOfState spec k st) virtCoins *
                ∑ thinCoins : (Fin n × Fin n) → Bool,
                  bernWeight (pThinOfState spec k st) thinCoins *
                    (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then (1 : ℝ) else 0) ≤ 0 := by
          calc _ ≤ ∑ _w ∈ st.openSet ∩ spec.cellPts c, (0 : ℝ) := Finset.sum_le_sum hAllW
            _ = 0 := Finset.sum_const_zero
        have hFactorNN : 0 ≤ spec.pCell k c * (1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) :=
          mul_nonneg (spec.hp0 k c hc) (by positivity)
        have hLe0 : spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
            ∑ w ∈ st.openSet ∩ spec.cellPts c,
              ∑ virtCoins : L_idx → Bool,
                bernWeight (pVirtOfState spec k st) virtCoins *
                  ∑ thinCoins : (Fin n × Fin n) → Bool,
                    bernWeight (pThinOfState spec k st) thinCoins *
                      (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then (1 : ℝ) else 0)) ≤ 0 := by
          rw [← mul_assoc]
          exact mul_nonpos_of_nonneg_of_nonpos hFactorNN hSumW
        exact absurd hcPos (not_lt_of_ge hLe0)
      obtain ⟨virtCoins, _, hvPos⟩ : ∃ virtCoins ∈ (Finset.univ : Finset (L_idx → Bool)),
          0 < bernWeight (pVirtOfState spec k st) virtCoins *
                ∑ thinCoins : (Fin n × Fin n) → Bool,
                  bernWeight (pThinOfState spec k st) thinCoins *
                    (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then (1 : ℝ) else 0) := by
        by_contra hAllV
        push Not at hAllV
        have hSumV : ∑ virtCoins : L_idx → Bool,
            bernWeight (pVirtOfState spec k st) virtCoins *
              ∑ thinCoins : (Fin n × Fin n) → Bool,
                bernWeight (pThinOfState spec k st) thinCoins *
                  (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then (1 : ℝ) else 0) ≤ 0 := by
          calc _ ≤ ∑ _v : L_idx → Bool, (0 : ℝ) := Finset.sum_le_sum hAllV
            _ = 0 := Finset.sum_const_zero
        exact absurd hwPos (not_lt_of_ge hSumV)
      obtain ⟨thinCoins, _, htPos⟩ : ∃ thinCoins ∈ (Finset.univ : Finset ((Fin n × Fin n) → Bool)),
          0 < bernWeight (pThinOfState spec k st) thinCoins *
                (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then (1 : ℝ) else 0) := by
        by_contra hAllT
        push Not at hAllT
        have hSumT : ∑ thinCoins : (Fin n × Fin n) → Bool,
            bernWeight (pThinOfState spec k st) thinCoins *
              (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then (1 : ℝ) else 0) ≤ 0 := by
          calc _ ≤ ∑ _t : (Fin n × Fin n) → Bool, (0 : ℝ) := Finset.sum_le_sum hAllT
            _ = 0 := Finset.sum_const_zero
        have hvNN := bernWeight_nonneg
          (fun l => (pVirtOfState_bounds spec k st l).1)
          (fun l => (pVirtOfState_bounds spec k st l).2) virtCoins
        have hLe0 := mul_nonpos_of_nonneg_of_nonpos hvNN hSumT
        exact absurd hvPos (not_lt_of_ge hLe0)
      have hNextEq : next = stepFromCoins spec.linePts st w virtCoins thinCoins := by
        by_contra hne
        simp only [hne, ↓reduceIte, mul_zero] at htPos
        exact lt_irrefl 0 htPos
      subst hNextEq
      exact stepFromCoins_validStep spec.linePts st hAb (Finset.mem_inter.mp hwVc).1 virtCoins thinCoins
  · rw [hAb] at hPos
    simp only [↓reduceIte] at hPos
    have hNextEq : next = st := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hPos
      exact lt_irrefl 0 hPos
    subst hNextEq
    unfold ValidStep FullProcessState.toProcessState
    dsimp only
    rw [hAb]
    simp

/-- **End-to-End Realization Bridge for `fullThreeBandKernel` (`f2_ge_of_fullThreeBandKernel_abort_lt_one`)**:
    If the `N`-step abort probability under `markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N`
    is strictly `< 1`, then there exists a general-position set `S ⊆ [0, n)²` of exact cardinality `N`! -/
theorem f2_ge_of_fullThreeBandKernel_abort_lt_one {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (hAbort : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).probOf
      (fun ω => (ω (Fin.last N)).aborted = true) < 1) :
    ∃ S : Finset (Fin n × Fin n), GeneralPosition S ∧ S.card = N := by
  let K := fullThreeBandKernel spec
  let μ := markovPathSpace K (initFullState n L_idx) N
  have hNot : μ.probOf (fun ω => ¬ ((ω (Fin.last N)).aborted = false)) < 1 := by
    have hEq : (fun ω : Fin (N + 1) → FullProcessState n L_idx =>
        ¬ ((ω (Fin.last N)).aborted = false)) =
        (fun ω => (ω (Fin.last N)).aborted = true) := by
      ext ω; cases (ω (Fin.last N)).aborted <;> simp
    rw [hEq]; exact hAbort
  have hExistsPos : ∃ ω : Fin (N + 1) → FullProcessState n L_idx,
      0 < μ.prob ω ∧ (ω (Fin.last N)).aborted = false := by
    by_contra hAll
    push Not at hAll
    have hSum1 : μ.probOf (fun ω => ¬ ((ω (Fin.last N)).aborted = false)) = 1 := by
      unfold FinProbSpace.probOf
      trans (∑ ω : Fin (N + 1) → FullProcessState n L_idx, μ.prob ω)
      · apply Finset.sum_congr rfl; intro ω _
        by_cases h0 : μ.prob ω = 0
        · simp [h0]
        · have hPos : 0 < μ.prob ω := lt_of_le_of_ne (μ.prob_nonneg ω) (Ne.symm h0)
          split_ifs with h
          · rfl
          · exact absurd (hAll ω hPos) h
      · exact μ.sum_prob
    linarith
  obtain ⟨ω, hPos, hNotAb⟩ := hExistsPos
  have hInit : ω 0 = initFullState n L_idx := by
    by_contra hne
    have h0 : μ.prob ω = 0 := by
      change pathWeight K (initFullState n L_idx) N ω = 0
      unfold pathWeight; rw [ite_eq_right_iff.mpr fun h => absurd h hne, zero_mul]
    linarith
  have hStepPos : ∀ k : Fin N, 0 < K.trans k.1 (ω k.castSucc) (ω k.succ) := by
    intro k
    by_contra hle
    have h0 : K.trans k.1 (ω k.castSucc) (ω k.succ) = 0 :=
      le_antisymm (not_lt.mp hle) (K.nonneg k.1 _ _)
    have hProd0 : ∏ j : Fin N, K.trans j.1 (ω j.castSucc) (ω j.succ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) h0
    have hw0 : μ.prob ω = 0 := by
      change pathWeight K (initFullState n L_idx) N ω = 0
      unfold pathWeight; rw [hProd0, mul_zero]
    linarith
  have hInv : ∀ (j : ℕ) (hj : j ≤ N),
      StateInvariant j (ω ⟨j, Nat.lt_succ_of_le hj⟩).toProcessState := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := rfl
      rw [h0, hInit, initFullState_toProcessState]
      exact stateInvariant_init n
    | succ k ih =>
      intro hk
      have hkLt : k < N := Nat.lt_of_succ_le hk
      let kf : Fin N := ⟨k, hkLt⟩
      have hSt : ValidStep (ω kf.castSucc).toProcessState (ω kf.succ).toProcessState :=
        fullThreeBandTrans_validStep spec k _ _ (hStepPos kf)
      exact stateInvariant_step (ih (Nat.le_of_lt hkLt)) hSt
  have hFinal := hInv N le_rfl
  exact ⟨(ω (Fin.last N)).placed, hFinal.1, hFinal.2.2.2 hNotAb⟩

/-- Concrete Band-2 collinear-triple predicate on `[0, n)²` hard-wired directly to
    `NoThreeInLine.Collinear` and primitive `ℓ_∞`-height `R0 < r_∞(p, w) ≤ RB2`! -/
def isLatticeBand2Triple {n : ℕ} (R0 RB2 : ℕ)
    (p w v : Fin n × Fin n) : Prop :=
  p ≠ w ∧ w ≠ v ∧ p ≠ v ∧
  Collinear (toZ p) (toZ w) (toZ v) ∧
  R0 < rInfVec (primVec ((w.1 : ℤ) - (p.1 : ℤ), (w.2 : ℤ) - (p.2 : ℤ))) ∧
  rInfVec (primVec ((w.1 : ℤ) - (p.1 : ℤ), (w.2 : ℤ) - (p.2 : ℤ))) ≤ RB2

/-- Concrete lattice line point set `{z ∈ [0, n)² | d.1 * z.2 - d.2 * z.1 = ξ}` for direction `d` and intercept `ξ`. -/
def latticeLinePts {n : ℕ} (d : ℤ × ℤ) (ξ : ℤ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun z => d.1 * (z.2 : ℤ) - d.2 * (z.1 : ℤ) = ξ

/-- Any three points lying on `latticeLinePts d ξ` for a nonzero direction `d` are genuinely `Collinear`! -/
theorem collinear_of_mem_latticeLinePts {n : ℕ} {d : ℤ × ℤ} {ξ : ℤ}
    (hd : d ≠ (0, 0)) {p q r : Fin n × Fin n}
    (hp : p ∈ latticeLinePts d ξ) (hq : q ∈ latticeLinePts d ξ) (hr : r ∈ latticeLinePts d ξ) :
    Collinear (toZ p) (toZ q) (toZ r) := by
  have hpEq : d.1 * (p.2 : ℤ) - d.2 * (p.1 : ℤ) = ξ := (Finset.mem_filter.mp hp).2
  have hqEq : d.1 * (q.2 : ℤ) - d.2 * (q.1 : ℤ) = ξ := (Finset.mem_filter.mp hq).2
  have hrEq : d.1 * (r.2 : ℤ) - d.2 * (r.1 : ℤ) = ξ := (Finset.mem_filter.mp hr).2
  unfold Collinear toZ
  dsimp only
  by_cases hd1 : d.1 = 0
  · have hd2 : d.2 ≠ 0 := by intro h2; exact hd (Prod.ext hd1 h2)
    rw [hd1, zero_mul, zero_sub] at hpEq hqEq hrEq
    have hpx : (p.1 : ℤ) = (q.1 : ℤ) := by
      have : d.2 * ((p.1 : ℤ) - (q.1 : ℤ)) = 0 := by
        calc d.2 * ((p.1 : ℤ) - (q.1 : ℤ))
            = (- (d.2 * (q.1 : ℤ))) - (- (d.2 * (p.1 : ℤ))) := by ring
          _ = ξ - ξ := by rw [hqEq, hpEq]
          _ = 0 := sub_self ξ
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hd2
      · linarith
    have hrx : (r.1 : ℤ) = (p.1 : ℤ) := by
      have : d.2 * ((r.1 : ℤ) - (p.1 : ℤ)) = 0 := by
        calc d.2 * ((r.1 : ℤ) - (p.1 : ℤ))
            = (- (d.2 * (p.1 : ℤ))) - (- (d.2 * (r.1 : ℤ))) := by ring
          _ = ξ - ξ := by rw [hpEq, hrEq]
          _ = 0 := sub_self ξ
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hd2
      · linarith
    have hGoal : ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) =
        ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ)) := by
      rw [hrx, hpx]; ring
    exact hGoal
  · have h1 : d.1 * ((q.2 : ℤ) - (p.2 : ℤ)) = d.2 * ((q.1 : ℤ) - (p.1 : ℤ)) := by
      calc d.1 * ((q.2 : ℤ) - (p.2 : ℤ))
          = (d.1 * (q.2 : ℤ) - d.2 * (q.1 : ℤ)) - (d.1 * (p.2 : ℤ) - d.2 * (p.1 : ℤ)) +
            d.2 * ((q.1 : ℤ) - (p.1 : ℤ)) := by ring
        _ = ξ - ξ + d.2 * ((q.1 : ℤ) - (p.1 : ℤ)) := by rw [hqEq, hpEq]
        _ = d.2 * ((q.1 : ℤ) - (p.1 : ℤ)) := by ring
    have h2 : d.1 * ((r.2 : ℤ) - (p.2 : ℤ)) = d.2 * ((r.1 : ℤ) - (p.1 : ℤ)) := by
      calc d.1 * ((r.2 : ℤ) - (p.2 : ℤ))
          = (d.1 * (r.2 : ℤ) - d.2 * (r.1 : ℤ)) - (d.1 * (p.2 : ℤ) - d.2 * (p.1 : ℤ)) +
            d.2 * ((r.1 : ℤ) - (p.1 : ℤ)) := by ring
        _ = ξ - ξ + d.2 * ((r.1 : ℤ) - (p.1 : ℤ)) := by rw [hrEq, hpEq]
        _ = d.2 * ((r.1 : ℤ) - (p.1 : ℤ)) := by ring
    have hCross : d.1 * (((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) -
        ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))) = 0 := by
      calc d.1 * (((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) -
              ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ)))
          = ((q.1 : ℤ) - (p.1 : ℤ)) * (d.1 * ((r.2 : ℤ) - (p.2 : ℤ))) -
            (d.1 * ((q.2 : ℤ) - (p.2 : ℤ))) * ((r.1 : ℤ) - (p.1 : ℤ)) := by ring
        _ = ((q.1 : ℤ) - (p.1 : ℤ)) * (d.2 * ((r.1 : ℤ) - (p.1 : ℤ))) -
            (d.2 * ((q.1 : ℤ) - (p.1 : ℤ))) * ((r.1 : ℤ) - (p.1 : ℤ)) := by rw [h1, h2]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hCross with h0 | h0
    · exact absurd h0 hd1
    · linarith

/-- **Concrete Lattice-Geometric `ThreeBandSpec` Constructor (`mkLatticeThreeBandSpec`)**:
    Instantiates `linePts` directly via `latticeLinePts` (`{z | d₁ z₂ - d₂ z₁ = ξ}`) and `isBand2Triple`
    directly via `isLatticeBand2Triple R0 RB2` (`Collinear` + `R0 < rInfVec (primVec (w - p)) ≤ RB2`),
    eliminating uninterpreted geometric predicates from `ThreeBandSpec`! -/
noncomputable def mkLatticeThreeBandSpec (n R0 RB2 : ℕ) {C L_idx : Type*}
    (A_cur : ℕ → Finset C) (pCell : ℕ → C → ℝ)
    (hp0 : ∀ k c, c ∈ A_cur k → 0 ≤ pCell k c)
    (hpSum : ∀ k, ∑ c ∈ A_cur k, pCell k c = 1)
    (cellPts : C → Finset (Fin n × Fin n))
    (lineDir : L_idx → ℤ × ℤ) (lineIntercept : L_idx → ℤ)
    (targetRate : ℕ → L_idx → ℝ)
    (livePts : ℕ → Finset (Fin n × Fin n))
    (hLowMax : ℕ → ℝ) (pSub : ℕ → (Fin n × Fin n) → ℝ) :
    ThreeBandSpec n C L_idx where
  A_cur := A_cur
  pCell := pCell
  hp0 := hp0
  hpSum := hpSum
  cellPts := cellPts
  linePts := fun l => latticeLinePts (lineDir l) (lineIntercept l)
  targetRate := targetRate
  isBand2Triple := isLatticeBand2Triple R0 RB2
  livePts := livePts
  hLowMax := hLowMax
  pSub := pSub

/-- **All-`n` Pairwise Disjoint Three-Band Height Partition (`threeBand_height_partition_disjoint`, Section 4.2)**:
    Setting `R_B2 := max R0 n_eta1`, for *every* `R0, n_eta1 : ℝ` (including small `n` such as `n = 5`
    where `n^{η₁} < R0`) and every primitive height `r ≥ 1`, the three bands
    - Band 1: `1 ≤ r ∧ r ≤ R0`,
    - Band 2: `R0 < r ∧ r ≤ max R0 n_eta1` (empty when `n_eta1 ≤ R0`),
    - Band 3: `max R0 n_eta1 < r`,
    are mutually exclusive and exhaustive on `{r ≥ 1}`, and satisfy `max R0 n_eta1 = n_eta1`
    identically whenever `R0 ≤ n_eta1`! -/
theorem threeBand_height_partition_disjoint (R0 n_eta1 r : ℝ) (hr : 1 ≤ r) :
    let B1 := 1 ≤ r ∧ r ≤ R0
    let B2 := R0 < r ∧ r ≤ max R0 n_eta1
    let B3 := max R0 n_eta1 < r
    (B1 ∨ B2 ∨ B3) ∧ ¬(B1 ∧ B2) ∧ ¬(B1 ∧ B3) ∧ ¬(B2 ∧ B3) ∧
    (R0 ≤ n_eta1 → max R0 n_eta1 = n_eta1) := by
  dsimp only
  have hR0le : R0 ≤ max R0 n_eta1 := le_max_left R0 n_eta1
  refine ⟨?_, ?_, ?_, ?_, max_eq_right⟩
  · by_cases h1 : r ≤ R0
    · exact Or.inl ⟨hr, h1⟩
    · by_cases h2 : r ≤ max R0 n_eta1
      · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, h2⟩)
      · exact Or.inr (Or.inr (lt_of_not_ge h2))
  · rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; linarith
  · rintro ⟨⟨_, h1⟩, h3⟩; linarith
  · rintro ⟨⟨_, h2⟩, h3⟩; linarith

end NoThreeInLine.Process
