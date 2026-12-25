import NoThreeInLine.Closure.ConcreteConSeqCoupling

/-!
# Concrete `I_con` Exact Zero-TV Sequential Stream-Grid Coupling (`ConcreteConSeqGrid`)

Couples a single two-block per-cell Bernoulli grid `(L_lo c + L_mid c)` + independent step-indexed
two-sided Band-1 virtual coins `(virtLo, virtDel)` + independent upper thinning coins `thinHi`
to the exact sequential-cursor rejection-sampling Markov chain `seqRejKernel` (from
`ConcreteConSeqCoupling.lean`), with **ZERO total-variation error** and **ZERO `R_rej` density blowup**:

1. **Sequential Stream Reader (`seqPick`) & `seqRejDrawTransGiven`**:
   - Reads entries `S c (ptr c), S c (ptr c + 1), ...` one-by-one up to `R_rej` draws, stopping at
     the very first open site `x ∈ V_c`.
   - Proves deterministic pointer monotonicity, `cellVisitCount c ≤ ptr_{m₁} c`, accepted-site
     membership in the revealed prefix, and exact lower inclusion (`seqPick_inspected_open_accepted`).
2. **Unrevealed-Stream Conditional Averaging (`unrevAvg`) & Exact Zero-TV Marginal**:
   - Proves one-coordinate peeling `unrevAvg_peel_one`, the `r`-draw induction
     `unrevAvg_seqRejDrawTransGiven`, and backward-horizon induction `unrevAvg_pathWeight_eq`.
   - Deduces **`seqGridProbSpace_seq_marginal_eq`** and
     **`seqGridProbSpace_glue_marginal_eq_condPrefix`** (exact ZERO-TV pushforward to
     `condPrefixProbSpace` of `fullThreeBandKernel`).
3. **Exact Independent Bernoulli Marginals (`π_hi`, `π_lo`)**:
   - `π_hi`: block-OR site activations `X_hi` + step-indexed `virtHi = virtLo || virtDel` +
     block-OR site thinning `thinHi` — size `O(n² + m₁ |L_idx|)`, completely independent of `L_lo, L_mid`.
   - `π_lo`: 5 mutually independent Bernoulli blocks `(X_lo, X_mid, virtLo, virtDel, thinHi)` with
     `X_hi = X_lo || X_mid` and `virtHi = virtLo || virtDel`.
   - Proves **`seqGridProbSpace_hi_marginal_eq`** and **`seqGridProbSpace_lo_marginal_eq`**.
4. **Deterministic Sandwich & Closed-Form Failure Bound**:
   - **`seqGridSample_deterministic_sandwich`**: proves exact upper placement containment, exact
     lower placement containment (`X_lo \ Deleted ⊆ placed_{m₁}`), two-sided Band-1 line-state
     witnesses (including TWO DISTINCT witnesses for `0 → 2` closure!), and the 6-way upper deletion
     witness theorem.
   - **`seqGridProbSpace_failEvent_prob_le`**: explicit closed-form upper bound on all 6 coupling
     failure events via `seqRejPathSpace_exhaust_prob_le`, `seqRejPathSpace_ptr_upper_prob_le`,
     `bernHitCount_chernoff_lower`/`upper`, and `bernGrid_multiFire_prob_le`.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Process NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Upper Chernoff Tail & Single-Firing Tick Marginal -/

/-- Exact Chernoff upper tail for `bernHitCount S bits` under `bernWeight p` via `bernHitCount_mgf (+η)`. -/
theorem bernHitCount_chernoff_upper {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (S : Finset ι) {η : ℝ} (hη : 0 ≤ η) (a : ℝ) :
    (∑ bits : ι → Bool, bernWeight p bits * (if a ≤ bernHitCount S bits then (1 : ℝ) else 0)) ≤
      Real.exp ((Real.exp η - 1) * (∑ i ∈ S, p i) - η * a) := by
  have hExpPos : 0 < Real.exp (η * a) := Real.exp_pos _
  have hStep :
      (∑ bits : ι → Bool, bernWeight p bits * (if a ≤ bernHitCount S bits then (1 : ℝ) else 0)) *
        Real.exp (η * a) ≤
      ∑ bits : ι → Bool, bernWeight p bits * Real.exp (η * bernHitCount S bits) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun bits _ => ?_
    have hbw : 0 ≤ bernWeight p bits := bernWeight_nonneg hp0 hp1 bits
    by_cases h : a ≤ bernHitCount S bits
    · rw [ite_eq_left_iff.mpr fun hc => absurd h hc, mul_one]
      have hArg : η * a ≤ η * bernHitCount S bits := by nlinarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hArg) hbw
    · rw [ite_eq_right_iff.mpr fun hc => absurd hc h, mul_zero, zero_mul]
      exact mul_nonneg hbw (Real.exp_pos _).le
  have hDiv := (le_div_iff₀ hExpPos).mpr (le_trans hStep (bernHitCount_mgf p hp0 hp1 S η))
  rwa [← Real.exp_sub] at hDiv

/-- Exact `Bern(q_sf)` marginal of `sfTicksOf L g` on a Bernoulli grid `F × Fin L → Bool`! -/
theorem bernGrid_sfTicksOf_marginal_eq {F : Type*} [Fintype F] [DecidableEq F]
    (hF : 0 < Fintype.card F) (L : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ξ : Fin L → Bool) :
    (∑ g : F × Fin L → Bool,
      if sfTicksOf L g = ξ then bernWeight (fun _ : F × Fin L => p) g else 0) =
    bernWeight (fun _ : Fin L => (Fintype.card F : ℝ) * (p * (1 - p) ^ (Fintype.card F - 1))) ξ := by
  have hEx := bernGrid_streamOf_exact_unif hF hp0 hp1 L 0 ξ (fun i => Fin.elim0 i)
  have hUniqFb : (Finset.univ : Finset (Fin 0 → F)) = {fun i => Fin.elim0 i} := by
    ext fb; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
  simp only [pow_zero, div_one, mul_one] at hEx
  rw [← hEx]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [hUniqFb, Finset.sum_singleton]
  have hStr : streamOf L 0 g (fun i => Fin.elim0 i) = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
  simp only [hStr, and_true]

/-- Single-firing tick probability `q_sf = |F| * p * (1 - p)^(|F|-1)` lies in `[0, 1]`. -/
lemma sfTickProb_bounds {F : Type*} [Fintype F] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ (Fintype.card F : ℝ) * (p * (1 - p) ^ (Fintype.card F - 1)) ∧
    (Fintype.card F : ℝ) * (p * (1 - p) ^ (Fintype.card F - 1)) ≤ 1 := by
  have hEq := bernProd_anySingleFire_prob_eq (F := F) hp0 hp1
  constructor
  · have : 0 ≤ (1 - p) ^ (Fintype.card F - 1) := pow_nonneg (sub_nonneg.mpr hp1) _
    positivity
  · rw [← hEq]
    exact (bernProdSpace (fun _ : F => p) (fun _ => hp0) (fun _ => hp1)).probOf_le_one _

/-! ### 2. Sequential Stream Reader `seqPick`, `coinStepWeightGiven`, and `seqRejGivenKernel` -/

/-- Deterministic sequential stream reader: inspects `S (ptr c), S (ptr c + 1), ...` up to `r` draws,
    accepting the first open site `x ∈ V` and advancing `ptr c` by the exact number of draws consumed. -/
def seqPick {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) (M_cap : ℕ)
    (c : {c : C // c ∈ A_win})
    (S : Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (V : Finset (Fin n × Fin n)) :
    ℕ → ({c : C // c ∈ A_win} → Fin (M_cap + 1)) → Bool →
      Option (Fin n × Fin n) × ({c : C // c ∈ A_win} → Fin (M_cap + 1)) × Bool
  | 0, ptr, _ => (none, ptr, true)
  | r + 1, ptr, ex =>
      let ptr' := bumpPtr ptr c
      if hLt : (ptr c).1 < M_cap then
        let x := (S ⟨(ptr c).1, hLt⟩).1
        if x ∈ V then (some x, ptr', ex)
        else seqPick spec st₀ A_win M_cap c S V r ptr' ex
      else
        (none, ptr', true)

lemma seqPick_ptr_mono {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) (M_cap : ℕ) (c : {c : C // c ∈ A_win})
    (S : Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (V : Finset (Fin n × Fin n))
    (r : ℕ) (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1)) (ex : Bool)
    (c' : {c : C // c ∈ A_win}) :
    (ptr c').1 ≤ ((seqPick spec st₀ A_win M_cap c S V r ptr ex).2.1 c').1 := by
  induction r generalizing ptr with
  | zero => exact le_rfl
  | succ r ih =>
    unfold seqPick; dsimp only
    have hBump : (ptr c').1 ≤ (bumpPtr ptr c c').1 := by
      by_cases hEq : c' = c
      · subst hEq; unfold bumpPtr; simp only [Function.update_self]
        exact le_min (Nat.le_succ _) (Nat.le_of_lt_succ (ptr c').2)
      · rw [bumpPtr_ne ptr hEq]
    split_ifs with hLt hx
    · exact hBump
    · exact le_trans hBump (ih (bumpPtr ptr c))
    · exact hBump

lemma seqPick_ptr_le_add {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) (M_cap : ℕ) (c : {c : C // c ∈ A_win})
    (S : Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (V : Finset (Fin n × Fin n))
    (r : ℕ) (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1)) (ex : Bool)
    (c' : {c : C // c ∈ A_win}) :
    ((seqPick spec st₀ A_win M_cap c S V r ptr ex).2.1 c').1 ≤
      (ptr c').1 + (if c' = c then r else 0) := by
  induction r generalizing ptr with
  | zero => simp [seqPick]
  | succ r ih =>
    unfold seqPick; dsimp only
    have hBump : (bumpPtr ptr c c').1 ≤ (ptr c').1 + (if c' = c then 1 else 0) := by
      by_cases hEq : c' = c
      · subst hEq; simp only [↓reduceIte]; unfold bumpPtr; simp only [Function.update_self]
        exact Nat.min_le_left _ _
      · simp only [hEq, ↓reduceIte, add_zero]; rw [bumpPtr_ne ptr hEq]
    by_cases hLt : (ptr c).1 < M_cap
    · simp only [hLt, ↓reduceDIte]
      by_cases hx : (S ⟨(ptr c).1, hLt⟩).1 ∈ V
      · simp only [hx, ↓reduceIte]
        refine le_trans hBump ?_; by_cases hEq : c' = c <;> simp [hEq]
      · simp only [hx, ↓reduceIte]
        refine le_trans (ih (bumpPtr ptr c)) ?_
        by_cases hEq : c' = c <;> simp only [hEq, ↓reduceIte] at hBump ⊢ <;> omega
    · simp only [hLt, ↓reduceDIte]
      refine le_trans hBump ?_; by_cases hEq : c' = c <;> simp [hEq]

lemma seqPick_ptr_succ_of_pos {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) (M_cap : ℕ) (c : {c : C // c ∈ A_win})
    (S : Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (V : Finset (Fin n × Fin n))
    {r : ℕ} (hr : 1 ≤ r) (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1)) (ex : Bool)
    (hLt : (ptr c).1 < M_cap) :
    (ptr c).1 + 1 ≤ ((seqPick spec st₀ A_win M_cap c S V r ptr ex).2.1 c).1 := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  unfold seqPick; dsimp only
  simp only [hLt, ↓reduceDIte]
  have hB : (bumpPtr ptr c c).1 = (ptr c).1 + 1 := bumpPtr_self_val ptr c hLt
  by_cases hx : (S ⟨(ptr c).1, hLt⟩).1 ∈ V
  · simp only [hx, ↓reduceIte]; omega
  · simp only [hx, ↓reduceIte]; rw [← hB]
    exact seqPick_ptr_mono spec st₀ A_win M_cap c S V r' (bumpPtr ptr c) ex c

lemma seqPick_ex_mono {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) (M_cap : ℕ) (c : {c : C // c ∈ A_win})
    (S : Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (V : Finset (Fin n × Fin n))
    (r : ℕ) (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1)) (ex : Bool)
    (hEx : ex = true) :
    (seqPick spec st₀ A_win M_cap c S V r ptr ex).2.2 = true := by
  induction r generalizing ptr with
  | zero => rfl
  | succ r ih =>
    unfold seqPick; dsimp only
    by_cases hLt : (ptr c).1 < M_cap
    · simp only [hLt, ↓reduceDIte]
      by_cases hx : (S ⟨(ptr c).1, hLt⟩).1 ∈ V
      · simp only [hx, ↓reduceIte]; exact hEx
      · simp only [hx, ↓reduceIte]; exact ih (bumpPtr ptr c)
    · simp only [hLt, ↓reduceDIte]

lemma seqPick_none_implies_exhaust {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) (M_cap : ℕ) (c : {c : C // c ∈ A_win})
    (S : Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (V : Finset (Fin n × Fin n))
    (r : ℕ) (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1)) (ex : Bool)
    (hNone : (seqPick spec st₀ A_win M_cap c S V r ptr ex).1 = none) :
    (seqPick spec st₀ A_win M_cap c S V r ptr ex).2.2 = true := by
  induction r generalizing ptr with
  | zero => rfl
  | succ r ih =>
    unfold seqPick at hNone ⊢; dsimp only at hNone ⊢
    by_cases hLt : (ptr c).1 < M_cap
    · simp only [hLt, ↓reduceDIte] at hNone ⊢
      by_cases hx : (S ⟨(ptr c).1, hLt⟩).1 ∈ V
      · simp only [hx, ↓reduceIte] at hNone; cases hNone
      · simp only [hx, ↓reduceIte] at hNone ⊢; exact ih (bumpPtr ptr c) hNone
    · simp only [hLt, ↓reduceDIte]

lemma seqPick_some_witness {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) (M_cap : ℕ) (c : {c : C // c ∈ A_win})
    (S : Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (V : Finset (Fin n × Fin n))
    (r : ℕ) (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1)) (ex : Bool)
    {w : Fin n × Fin n}
    (hSome : (seqPick spec st₀ A_win M_cap c S V r ptr ex).1 = some w) :
    w ∈ V ∧ ∃ i : Fin M_cap,
      (ptr c).1 ≤ i.1 ∧ i.1 < ((seqPick spec st₀ A_win M_cap c S V r ptr ex).2.1 c).1 ∧ (S i).1 = w := by
  induction r generalizing ptr with
  | zero => simp [seqPick] at hSome
  | succ r ih =>
    unfold seqPick at hSome ⊢; dsimp only at hSome ⊢
    by_cases hLt : (ptr c).1 < M_cap
    · simp only [hLt, ↓reduceDIte] at hSome ⊢
      by_cases hx : (S ⟨(ptr c).1, hLt⟩).1 ∈ V
      · simp only [hx, ↓reduceIte] at hSome ⊢
        injection hSome with hEq
        subst hEq
        refine ⟨hx, ⟨(ptr c).1, hLt⟩, le_rfl, ?_, rfl⟩
        have hVal : (⟨(ptr c).1, hLt⟩ : Fin M_cap).1 = (ptr c).1 := rfl
        rw [hVal, bumpPtr_self_val ptr c hLt]; omega
      · simp only [hx, ↓reduceIte] at hSome ⊢
        rcases ih (bumpPtr ptr c) hSome with ⟨hwV, i, hiGe, hiLt, hiEq⟩
        have hB := bumpPtr_self_val ptr c hLt
        exact ⟨hwV, i, by omega, hiLt, hiEq⟩
    · simp only [hLt, ↓reduceDIte] at hSome; cases hSome

/-- Exact lower-sandwich step lemma: if `seqPick` advances past index `i` (so `(ptr c).1 ≤ i.1 < (ptr_out c).1`)
    and `(S i).1 ∈ V`, then `seqPick` MUST have accepted `some (S i).1`! -/
lemma seqPick_inspected_open_accepted {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) (M_cap : ℕ) (c : {c : C // c ∈ A_win})
    (S : Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (V : Finset (Fin n × Fin n))
    (r : ℕ) (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1)) (ex : Bool)
    (i : Fin M_cap)
    (hiGe : (ptr c).1 ≤ i.1)
    (hiLt : i.1 < ((seqPick spec st₀ A_win M_cap c S V r ptr ex).2.1 c).1)
    (hOpen : (S i).1 ∈ V) :
    (seqPick spec st₀ A_win M_cap c S V r ptr ex).1 = some (S i).1 := by
  induction r generalizing ptr with
  | zero => simp [seqPick] at hiLt; omega
  | succ r ih =>
    unfold seqPick at hiLt ⊢; dsimp only at hiLt ⊢
    have hLt : (ptr c).1 < M_cap := lt_of_le_of_lt hiGe i.2
    simp only [hLt, ↓reduceDIte] at hiLt ⊢
    have hB : (bumpPtr ptr c c).1 = (ptr c).1 + 1 := bumpPtr_self_val ptr c hLt
    by_cases hEq : (ptr c).1 = i.1
    · have hFinEq : (⟨(ptr c).1, hLt⟩ : Fin M_cap) = i := Fin.ext hEq
      rw [hFinEq]; simp only [hOpen, ↓reduceIte]
    · have hStrict : (ptr c).1 + 1 ≤ i.1 := by omega
      by_cases hx : (S ⟨(ptr c).1, hLt⟩).1 ∈ V
      · simp only [hx, ↓reduceIte] at hiLt; omega
      · simp only [hx, ↓reduceIte] at hiLt ⊢
        exact ih (bumpPtr ptr c) (by rw [hB]; exact hStrict) hiLt

/-- One-step coin transition weight conditioned on two-sided virtual coins `(vLo, vDel)` and upper
    thinning coins `tHi`! -/
noncomputable def coinStepWeightGiven {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (j : ℕ) (st : FullProcessState n L_idx)
    (pVLo pVDel : L_idx → ℝ) (pTHi : (Fin n × Fin n) → ℝ)
    (vLo vDel : L_idx → Bool) (tHi : (Fin n × Fin n) → Bool)
    (w : Fin n × Fin n) (nextSt : FullProcessState n L_idx) : ℝ :=
  ∑ vc : L_idx → Bool,
    condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc *
      ∑ tc : (Fin n × Fin n) → Bool,
        condBernVecWeight pTHi (pThinOfState spec j st) tHi tc *
          (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0)

lemma coinStepWeightGiven_nonneg {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (j : ℕ) (st : FullProcessState n L_idx)
    {pVLo pVDel : L_idx → ℝ} (hlo0 : ∀ l, 0 ≤ pVLo l) (hlo1 : ∀ l, pVLo l ≤ 1)
    (hdel0 : ∀ l, 0 ≤ pVDel l) (hdel1 : ∀ l, pVDel l ≤ 1)
    {pTHi : (Fin n × Fin n) → ℝ} (ht0 : ∀ v, 0 ≤ pTHi v)
    (vLo vDel : L_idx → Bool) (tHi : (Fin n × Fin n) → Bool)
    (w : Fin n × Fin n) (nextSt : FullProcessState n L_idx) :
    0 ≤ coinStepWeightGiven spec j st pVLo pVDel pTHi vLo vDel tHi w nextSt := by
  unfold coinStepWeightGiven
  refine Finset.sum_nonneg fun vc _ => mul_nonneg
    (condBernVecWeight2_nonneg hlo0 hlo1 hdel0 hdel1
      (fun l => (pVirtOfState_bounds spec j st l).1)
      (fun l => (pVirtOfState_bounds spec j st l).2) vLo vDel vc) ?_
  refine Finset.sum_nonneg fun tc _ => mul_nonneg
    (condBernVecWeight_nonneg ht0
      (fun v => (pThinOfState_bounds spec j st v).1)
      (fun v => (pThinOfState_bounds spec j st v).2) tHi tc) ?_
  split_ifs <;> norm_num

lemma sum_coinStepWeightGiven_eq_one {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (j : ℕ) (st : FullProcessState n L_idx)
    (pVLo pVDel : L_idx → ℝ) (pTHi : (Fin n × Fin n) → ℝ)
    (vLo vDel : L_idx → Bool) (tHi : (Fin n × Fin n) → Bool)
    (w : Fin n × Fin n) :
    ∑ nextSt : FullProcessState n L_idx,
      coinStepWeightGiven spec j st pVLo pVDel pTHi vLo vDel tHi w nextSt = 1 := by
  unfold coinStepWeightGiven
  rw [Finset.sum_comm]
  have h1 : ∀ vc : L_idx → Bool,
      (∑ nextSt : FullProcessState n L_idx,
        condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc *
          ∑ tc : (Fin n × Fin n) → Bool,
            condBernVecWeight pTHi (pThinOfState spec j st) tHi tc *
              (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0)) =
      condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc := fun vc => by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h2 : ∀ tc : (Fin n × Fin n) → Bool,
        (∑ nextSt : FullProcessState n L_idx,
          condBernVecWeight pTHi (pThinOfState spec j st) tHi tc *
            (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0)) =
        condBernVecWeight pTHi (pThinOfState spec j st) tHi tc := fun tc => by
      rw [← Finset.mul_sum, Finset.sum_eq_single (stepFromCoins spec.linePts st w vc tc)]
      · simp
      · intro s _ hne; exact ite_eq_right_iff.mpr fun h => (hne h).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl fun tc _ => h2 tc, sum_condBernVecWeight, mul_one]
  rw [Finset.sum_congr rfl fun vc _ => h1 vc, sum_condBernVecWeight2]

/-- Averaging `coinStepWeightGiven` over `(vLo, vDel, tHi)` recovers `coinStepWeight` **IDENTICALLY**! -/
lemma sum_coins_coinStepWeightGiven_eq {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (j : ℕ) (st : FullProcessState n L_idx)
    (pVLo pVDel : L_idx → ℝ) (pTHi : (Fin n × Fin n) → ℝ)
    (w : Fin n × Fin n) (nextSt : FullProcessState n L_idx) :
    (∑ vLo : L_idx → Bool, bernWeight pVLo vLo *
      ∑ vDel : L_idx → Bool, bernWeight pVDel vDel *
        ∑ tHi : (Fin n × Fin n) → Bool, bernWeight pTHi tHi *
          coinStepWeightGiven spec j st pVLo pVDel pTHi vLo vDel tHi w nextSt) =
    coinStepWeight spec j st w nextSt := by
  unfold coinStepWeightGiven coinStepWeight
  have hInner : ∀ (vLo vDel : L_idx → Bool),
      (∑ tHi : (Fin n × Fin n) → Bool, bernWeight pTHi tHi *
        ∑ vc : L_idx → Bool,
          condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc *
            ∑ tc : (Fin n × Fin n) → Bool,
              condBernVecWeight pTHi (pThinOfState spec j st) tHi tc *
                (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0)) =
      ∑ vc : L_idx → Bool,
        condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc *
          ∑ tc : (Fin n × Fin n) → Bool,
            bernWeight (pThinOfState spec j st) tc *
              (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0) := by
    intro vLo vDel
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun vc _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tc _ => ?_
    have hSwap : ∀ tHi : (Fin n × Fin n) → Bool,
        bernWeight pTHi tHi *
          (condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc *
            (condBernVecWeight pTHi (pThinOfState spec j st) tHi tc *
              (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0))) =
        (bernWeight pTHi tHi * condBernVecWeight pTHi (pThinOfState spec j st) tHi tc) *
          (condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc *
            (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0)) := fun _ => by ring
    rw [Finset.sum_congr rfl fun tHi _ => hSwap tHi, ← Finset.sum_mul,
        sum_bernWeight_mul_condBernVecWeight (fun v => (pThinOfState_bounds spec j st v).1) tc]
    ring
  simp_rw [hInner]
  have hMid : ∀ vLo : L_idx → Bool,
      (∑ vDel : L_idx → Bool, bernWeight pVDel vDel *
        ∑ vc : L_idx → Bool,
          condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc *
            ∑ tc : (Fin n × Fin n) → Bool,
              bernWeight (pThinOfState spec j st) tc *
                (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0)) =
      ∑ vc : L_idx → Bool,
        (∑ vDel : L_idx → Bool,
          bernWeight pVDel vDel * condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc) *
          ∑ tc : (Fin n × Fin n) → Bool,
            bernWeight (pThinOfState spec j st) tc *
              (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0) := fun vLo => by
    have hD1 : ∀ vDel : L_idx → Bool,
        bernWeight pVDel vDel *
          (∑ vc : L_idx → Bool,
            condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc *
              ∑ tc : (Fin n × Fin n) → Bool,
                bernWeight (pThinOfState spec j st) tc *
                  (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0)) =
        ∑ vc : L_idx → Bool,
          (bernWeight pVDel vDel * condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc) *
            ∑ tc : (Fin n × Fin n) → Bool,
              bernWeight (pThinOfState spec j st) tc *
                (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0) := fun vDel => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun vc _ => by ring
    simp_rw [hD1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun vc _ => by rw [← Finset.sum_mul]
  simp_rw [hMid]
  have hL1 : ∀ vLo : L_idx → Bool,
      bernWeight pVLo vLo *
        (∑ vc : L_idx → Bool,
          (∑ vDel : L_idx → Bool,
            bernWeight pVDel vDel * condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc) *
            ∑ tc : (Fin n × Fin n) → Bool,
              bernWeight (pThinOfState spec j st) tc *
                (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0)) =
      ∑ vc : L_idx → Bool,
        (bernWeight pVLo vLo *
          ∑ vDel : L_idx → Bool,
            bernWeight pVDel vDel * condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc) *
          ∑ tc : (Fin n × Fin n) → Bool,
            bernWeight (pThinOfState spec j st) tc *
              (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0) := fun vLo => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun vc _ => by ring
  simp_rw [hL1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun vc _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  have hPull : (∑ vLo : L_idx → Bool, bernWeight pVLo vLo *
      ∑ vDel : L_idx → Bool,
        bernWeight pVDel vDel * condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc) =
      ∑ vLo : L_idx → Bool, ∑ vDel : L_idx → Bool,
        bernWeight pVLo vLo * bernWeight pVDel vDel *
          condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc :=
    Finset.sum_congr rfl fun vLo _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hPull]
  exact sum_bernWeight_mul_condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vc

/-- Positive `coinStepWeightGiven` witnesses concrete `(vc, tc)` realizing `stepFromCoins` with positive weights. -/
lemma coinStepWeightGiven_pos_witness {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (j : ℕ) (st : FullProcessState n L_idx)
    {pVLo pVDel : L_idx → ℝ} (hlo0 : ∀ l, 0 ≤ pVLo l) (hlo1 : ∀ l, pVLo l ≤ 1)
    (hdel0 : ∀ l, 0 ≤ pVDel l) (hdel1 : ∀ l, pVDel l ≤ 1)
    {pTHi : (Fin n × Fin n) → ℝ} (ht0 : ∀ v, 0 ≤ pTHi v)
    (vLo vDel : L_idx → Bool) (tHi : (Fin n × Fin n) → Bool)
    (w : Fin n × Fin n) (nextSt : FullProcessState n L_idx)
    (hPos : 0 < coinStepWeightGiven spec j st pVLo pVDel pTHi vLo vDel tHi w nextSt) :
    ∃ (vc : L_idx → Bool) (tc : (Fin n × Fin n) → Bool),
      (∀ l, 0 < condBernBitWeight2 (pVLo l) (pVDel l) (pVirtOfState spec j st l) (vLo l) (vDel l) (vc l)) ∧
      (∀ v, 0 < condBernBitWeight (pTHi v) (pThinOfState spec j st v) (tHi v) (tc v)) ∧
      nextSt = stepFromCoins spec.linePts st w vc tc := by
  unfold coinStepWeightGiven at hPos
  have hEx1 : ∃ vc ∈ (Finset.univ : Finset (L_idx → Bool)),
      0 < condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc *
        ∑ tc : (Fin n × Fin n) → Bool,
          condBernVecWeight pTHi (pThinOfState spec j st) tHi tc *
            (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0) := by
    by_contra hAll
    push Not at hAll
    have hLe : (∑ vc : L_idx → Bool,
        condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc *
          ∑ tc : (Fin n × Fin n) → Bool,
            condBernVecWeight pTHi (pThinOfState spec j st) tHi tc *
              (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0)) ≤ 0 :=
      Finset.sum_nonpos fun vc hvc => hAll vc hvc
    linarith
  rcases hEx1 with ⟨vc, _, hVcPos⟩
  have hVcNN : 0 ≤ condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc :=
    condBernVecWeight2_nonneg hlo0 hlo1 hdel0 hdel1
      (fun l => (pVirtOfState_bounds spec j st l).1)
      (fun l => (pVirtOfState_bounds spec j st l).2) vLo vDel vc
  have hSumTcNN : 0 ≤ ∑ tc : (Fin n × Fin n) → Bool,
      condBernVecWeight pTHi (pThinOfState spec j st) tHi tc *
        (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun tc _ => mul_nonneg
      (condBernVecWeight_nonneg ht0 (fun v => (pThinOfState_bounds spec j st v).1)
        (fun v => (pThinOfState_bounds spec j st v).2) tHi tc) (by split_ifs <;> norm_num)
  have hVcStrict : 0 < condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc := by
    by_contra hLe; have hZ : condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc = 0 := le_antisymm (not_lt.mp hLe) hVcNN
    rw [hZ, zero_mul] at hVcPos; linarith
  have hSumTcStrict : 0 < ∑ tc : (Fin n × Fin n) → Bool,
      condBernVecWeight pTHi (pThinOfState spec j st) tHi tc *
        (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0) := by
    by_contra hLe
    have hZ : (∑ tc : (Fin n × Fin n) → Bool,
        condBernVecWeight pTHi (pThinOfState spec j st) tHi tc *
          (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0)) = 0 :=
      le_antisymm (not_lt.mp hLe) hSumTcNN
    rw [hZ, mul_zero] at hVcPos; linarith
  have hEx2 : ∃ tc ∈ (Finset.univ : Finset ((Fin n × Fin n) → Bool)),
      0 < condBernVecWeight pTHi (pThinOfState spec j st) tHi tc *
        (if nextSt = stepFromCoins spec.linePts st w vc tc then (1 : ℝ) else 0) := by
    by_contra hAll; push Not at hAll
    linarith [Finset.sum_nonpos fun tc htc => hAll tc htc]
  rcases hEx2 with ⟨tc, _, hTcPos⟩
  have hEq : nextSt = stepFromCoins spec.linePts st w vc tc := by
    by_contra hNe
    rw [ite_eq_right_iff.mpr fun h => absurd h hNe, mul_zero] at hTcPos; linarith
  rw [ite_eq_left_iff.mpr fun h => absurd hEq h, mul_one] at hTcPos
  refine ⟨vc, tc, ?_, ?_, hEq⟩
  · intro l
    by_contra hLe
    have hZ : condBernBitWeight2 (pVLo l) (pVDel l) (pVirtOfState spec j st l) (vLo l) (vDel l) (vc l) = 0 :=
      le_antisymm (not_lt.mp hLe) (condBernBitWeight2_nonneg (hlo0 l) (hlo1 l) (hdel0 l) (hdel1 l)
        (pVirtOfState_bounds spec j st l).1 (pVirtOfState_bounds spec j st l).2 _ _ _)
    have hP0 : condBernVecWeight2 pVLo pVDel (pVirtOfState spec j st) vLo vDel vc = 0 := by
      unfold condBernVecWeight2
      exact Finset.prod_eq_zero (Finset.mem_univ l) hZ
    linarith
  · intro v
    by_contra hLe
    have hZ : condBernBitWeight (pTHi v) (pThinOfState spec j st v) (tHi v) (tc v) = 0 :=
      le_antisymm (not_lt.mp hLe) (condBernBitWeight_nonneg (ht0 v)
        (pThinOfState_bounds spec j st v).1 (pThinOfState_bounds spec j st v).2 _ _)
    have hP0 : condBernVecWeight pTHi (pThinOfState spec j st) tHi tc = 0 := by
      unfold condBernVecWeight
      exact Finset.prod_eq_zero (Finset.mem_univ v) hZ
    linarith

/-- Stream-conditioned sequential draw transition parameterized by any one-step site weight `wStep`. -/
noncomputable def seqRejDrawTransGiven {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) (M_cap : ℕ) (c : {c : C // c ∈ A_win})
    (S : Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (st : FullProcessState n L_idx) (r : ℕ)
    (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1)) (ex : Bool)
    (wStep : (Fin n × Fin n) → FullProcessState n L_idx → ℝ)
    (next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap) : ℝ :=
  match seqPick spec st₀ A_win M_cap c S (st.openSet ∩ spec.cellPts c.1) r ptr ex with
  | (some w, ptr_out, ex_out) =>
      if next.ptr = ptr_out ∧ next.anyExhaust = ex_out then wStep w next.st else 0
  | (none, ptr_out, ex_out) =>
      if next.ptr = ptr_out ∧ next.anyExhaust = ex_out then
        (1 / ((st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
          ∑ fb ∈ st.openSet ∩ spec.cellPts c.1, wStep fb next.st
      else 0

lemma seqRejDrawTransGiven_nonneg {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) (M_cap : ℕ) (c : {c : C // c ∈ A_win})
    (S : Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (st : FullProcessState n L_idx) (r : ℕ)
    (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1)) (ex : Bool)
    {wStep : (Fin n × Fin n) → FullProcessState n L_idx → ℝ}
    (hwNN : ∀ w st', 0 ≤ wStep w st')
    (next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap) :
    0 ≤ seqRejDrawTransGiven spec st₀ A_win M_cap c S st r ptr ex wStep next := by
  unfold seqRejDrawTransGiven
  rcases seqPick spec st₀ A_win M_cap c S (st.openSet ∩ spec.cellPts c.1) r ptr ex with ⟨opt, ptr_out, ex_out⟩
  cases opt with
  | none =>
    dsimp only
    split_ifs
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun fb _ => hwNN fb _)
    · exact le_rfl
  | some w =>
    dsimp only
    split_ifs
    · exact hwNN w _
    · exact le_rfl

private lemma sum_seqRejState_fixed_local {n : ℕ} {L_idx CAct : Type*}
    [Fintype L_idx] [Fintype CAct] {M_cap : ℕ}
    (p : CAct → Fin (M_cap + 1)) (b : Bool) (f : FullProcessState n L_idx → ℝ) :
    (∑ next : SeqRejState n L_idx CAct M_cap,
      if next.ptr = p ∧ next.anyExhaust = b then f next.st else 0) =
    ∑ st' : FullProcessState n L_idx, f st' := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun next : SeqRejState n L_idx CAct M_cap => next.st) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun st' _ => ?_
  let target : SeqRejState n L_idx CAct M_cap := ⟨st', p, b⟩
  rw [Finset.sum_eq_single target]
  · simp [target]
  · intro next hMem hne
    have hst : next.st = st' := (Finset.mem_filter.mp hMem).2
    refine ite_eq_right_iff.mpr fun ⟨h1, h2⟩ => ?_
    exfalso; apply hne
    cases next; dsimp only [target] at hst h1 h2 ⊢; subst hst h1 h2; rfl
  · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim

lemma sum_seqRejDrawTransGiven_eq_one {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) (M_cap : ℕ) (c : {c : C // c ∈ A_win})
    (S : Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (st : FullProcessState n L_idx) (hVNe : (st.openSet ∩ spec.cellPts c.1).card ≠ 0)
    (r : ℕ) (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1)) (ex : Bool)
    {wStep : (Fin n × Fin n) → FullProcessState n L_idx → ℝ}
    (hwSum : ∀ w, ∑ st' : FullProcessState n L_idx, wStep w st' = 1) :
    ∑ next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap,
      seqRejDrawTransGiven spec st₀ A_win M_cap c S st r ptr ex wStep next = 1 := by
  unfold seqRejDrawTransGiven
  rcases seqPick spec st₀ A_win M_cap c S (st.openSet ∩ spec.cellPts c.1) r ptr ex with ⟨opt, ptr_out, ex_out⟩
  cases opt with
  | none =>
    dsimp only
    rw [sum_seqRejState_fixed_local ptr_out ex_out
        (fun st' => (1 / ((st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
          ∑ fb ∈ st.openSet ∩ spec.cellPts c.1, wStep fb st'),
      ← Finset.mul_sum, Finset.sum_comm]
    have hVPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c.1).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hVNe)
    simp_rw [hwSum, Finset.sum_const, nsmul_eq_mul, mul_one]
    field_simp [hVPos.ne']
  | some w =>
    dsimp only
    rw [sum_seqRejState_fixed_local ptr_out ex_out (wStep w), hwSum]

/-- Full conditioned Markov kernel given `(S, cSeq, virtLo, virtDel, thinHi)` on `[0, m₁)` and
    standard `fullThreeBandTrans` on `[m₁, mFull)`. -/
noncomputable def seqRejGivenKernel {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R_rej k₀ m₁ : ℕ)
    (A_win : Finset C) (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win) (M_cap : ℕ)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ) (ht0 : ∀ t v, 0 ≤ pThinHi t v)
    (S : (c : {c : C // c ∈ A_win}) →
      Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (cSeq : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)})
    (virtLo virtDel : Fin m₁ → L_idx → Bool) (thinHi : Fin m₁ → (Fin n × Fin n) → Bool) :
    MarkovKernel (SeqRejState n L_idx {c : C // c ∈ A_win} M_cap) where
  trans t aug next :=
    if ht : t < m₁ then
      if aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
          (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0) then
        let cAct : {c : C // c ∈ A_win} := ⟨(cSeq ⟨t, ht⟩).1, hAWin ⟨t, ht⟩ (cSeq ⟨t, ht⟩).2⟩
        seqRejDrawTransGiven spec st₀ A_win M_cap cAct (S cAct) aug.st R_rej aug.ptr aug.anyExhaust
          (coinStepWeightGiven spec (k₀ + t) aug.st (pVirtLo ⟨t, ht⟩) (pVirtDel ⟨t, ht⟩)
            (pThinHi ⟨t, ht⟩) (virtLo ⟨t, ht⟩) (virtDel ⟨t, ht⟩) (thinHi ⟨t, ht⟩)) next
      else
        if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
          fullThreeBandTrans spec (k₀ + t) aug.st next.st
        else 0
    else
      if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
        fullThreeBandTrans spec (k₀ + t) aug.st next.st
      else 0
  nonneg t aug next := by
    split_ifs with ht hG hEq hEq2
    · exact seqRejDrawTransGiven_nonneg spec st₀ A_win M_cap _ _ aug.st R_rej aug.ptr aug.anyExhaust
        (fun w st' => coinStepWeightGiven_nonneg spec (k₀ + t) aug.st
          (hlo0 ⟨t, ht⟩) (hlo1 ⟨t, ht⟩) (hdel0 ⟨t, ht⟩) (hdel1 ⟨t, ht⟩) (ht0 ⟨t, ht⟩) _ _ _ w st') next
    · exact (fullThreeBandKernel spec).nonneg (k₀ + t) aug.st next.st
    · exact le_rfl
    · exact (fullThreeBandKernel spec).nonneg (k₀ + t) aug.st next.st
    · exact le_rfl
  sum_one t aug := by
    by_cases ht : t < m₁
    · simp only [ht, ↓reduceDIte]
      by_cases hG : aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
          (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0)
      · have hUnf : ∀ next, (if aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
            (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0) then
            seqRejDrawTransGiven spec st₀ A_win M_cap ⟨(cSeq ⟨t, ht⟩).1, hAWin ⟨t, ht⟩ (cSeq ⟨t, ht⟩).2⟩
              (S ⟨(cSeq ⟨t, ht⟩).1, hAWin ⟨t, ht⟩ (cSeq ⟨t, ht⟩).2⟩) aug.st R_rej aug.ptr aug.anyExhaust
              (coinStepWeightGiven spec (k₀ + t) aug.st (pVirtLo ⟨t, ht⟩) (pVirtDel ⟨t, ht⟩)
                (pThinHi ⟨t, ht⟩) (virtLo ⟨t, ht⟩) (virtDel ⟨t, ht⟩) (thinHi ⟨t, ht⟩)) next
          else
            if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
              fullThreeBandTrans spec (k₀ + t) aug.st next.st else 0) =
          seqRejDrawTransGiven spec st₀ A_win M_cap ⟨(cSeq ⟨t, ht⟩).1, hAWin ⟨t, ht⟩ (cSeq ⟨t, ht⟩).2⟩
            (S ⟨(cSeq ⟨t, ht⟩).1, hAWin ⟨t, ht⟩ (cSeq ⟨t, ht⟩).2⟩) aug.st R_rej aug.ptr aug.anyExhaust
            (coinStepWeightGiven spec (k₀ + t) aug.st (pVirtLo ⟨t, ht⟩) (pVirtDel ⟨t, ht⟩)
              (pThinHi ⟨t, ht⟩) (virtLo ⟨t, ht⟩) (virtDel ⟨t, ht⟩) (thinHi ⟨t, ht⟩)) next :=
          fun _ => ite_eq_left_iff.mpr fun h => absurd hG h
        rw [Finset.sum_congr rfl fun next _ => hUnf next]
        exact sum_seqRejDrawTransGiven_eq_one spec st₀ A_win M_cap _ _ aug.st
          (hG.2.2 (cSeq ⟨t, ht⟩).1 (cSeq ⟨t, ht⟩).2) R_rej aug.ptr aug.anyExhaust
          (fun w => sum_coinStepWeightGiven_eq_one spec (k₀ + t) aug.st _ _ _ _ _ _ w)
      · have hUnf : ∀ next, (if aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
            (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0) then
            seqRejDrawTransGiven spec st₀ A_win M_cap ⟨(cSeq ⟨t, ht⟩).1, hAWin ⟨t, ht⟩ (cSeq ⟨t, ht⟩).2⟩
              (S ⟨(cSeq ⟨t, ht⟩).1, hAWin ⟨t, ht⟩ (cSeq ⟨t, ht⟩).2⟩) aug.st R_rej aug.ptr aug.anyExhaust
              (coinStepWeightGiven spec (k₀ + t) aug.st (pVirtLo ⟨t, ht⟩) (pVirtDel ⟨t, ht⟩)
                (pThinHi ⟨t, ht⟩) (virtLo ⟨t, ht⟩) (virtDel ⟨t, ht⟩) (thinHi ⟨t, ht⟩)) next
          else
            if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
              fullThreeBandTrans spec (k₀ + t) aug.st next.st else 0) =
          (if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
            fullThreeBandTrans spec (k₀ + t) aug.st next.st else 0) :=
          fun _ => ite_eq_right_iff.mpr fun h => absurd h hG
        rw [Finset.sum_congr rfl fun next _ => hUnf next,
            sum_seqRejState_fixed_local aug.ptr aug.anyExhaust]
        exact (fullThreeBandKernel spec).sum_one (k₀ + t) aug.st
    · simp only [ht, ↓reduceDIte]
      rw [sum_seqRejState_fixed_local aug.ptr aug.anyExhaust]
      exact (fullThreeBandKernel spec).sum_one (k₀ + t) aug.st

/-- Intermediate stream-only Markov kernel (obtained after averaging `(cSeq, virtLo, virtDel, thinHi)`
    out of `seqRejGivenKernel`). -/
noncomputable def seqRejGivenStreamKernel {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx) (R_rej k₀ m₁ : ℕ)
    (A_win : Finset C) (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win) (M_cap : ℕ)
    (S : (c : {c : C // c ∈ A_win}) →
      Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) :
    MarkovKernel (SeqRejState n L_idx {c : C // c ∈ A_win} M_cap) where
  trans t aug next :=
    if ht : t < m₁ then
      if aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
          (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0) then
        ∑ c : {c : C // c ∈ spec.A_cur (k₀ + t)},
          spec.pCell (k₀ + t) c.1 *
            seqRejDrawTransGiven spec st₀ A_win M_cap ⟨c.1, hAWin ⟨t, ht⟩ c.2⟩
              (S ⟨c.1, hAWin ⟨t, ht⟩ c.2⟩) aug.st R_rej aug.ptr aug.anyExhaust
              (coinStepWeight spec (k₀ + t) aug.st) next
      else
        if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
          fullThreeBandTrans spec (k₀ + t) aug.st next.st
        else 0
    else
      if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
        fullThreeBandTrans spec (k₀ + t) aug.st next.st
      else 0
  nonneg t aug next := by
    split_ifs with ht hG hEq hEq2
    · exact Finset.sum_nonneg fun c _ => mul_nonneg (spec.hp0 _ c.1 c.2)
        (seqRejDrawTransGiven_nonneg _ _ _ _ _ _ _ _ _ _ (fun w st' => coinStepWeight_nonneg _ _ _ w st') _)
    · exact (fullThreeBandKernel spec).nonneg (k₀ + t) aug.st next.st
    · exact le_rfl
    · exact (fullThreeBandKernel spec).nonneg (k₀ + t) aug.st next.st
    · exact le_rfl
  sum_one t aug := by
    by_cases ht : t < m₁
    · simp only [ht, ↓reduceDIte]
      by_cases hG : aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
          (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0)
      · have hUnf : ∀ next, (if aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
            (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0) then
            ∑ c : {c : C // c ∈ spec.A_cur (k₀ + t)}, spec.pCell (k₀ + t) c.1 *
              seqRejDrawTransGiven spec st₀ A_win M_cap ⟨c.1, hAWin ⟨t, ht⟩ c.2⟩
                (S ⟨c.1, hAWin ⟨t, ht⟩ c.2⟩) aug.st R_rej aug.ptr aug.anyExhaust
                (coinStepWeight spec (k₀ + t) aug.st) next
          else
            if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
              fullThreeBandTrans spec (k₀ + t) aug.st next.st else 0) =
          ∑ c : {c : C // c ∈ spec.A_cur (k₀ + t)}, spec.pCell (k₀ + t) c.1 *
            seqRejDrawTransGiven spec st₀ A_win M_cap ⟨c.1, hAWin ⟨t, ht⟩ c.2⟩
              (S ⟨c.1, hAWin ⟨t, ht⟩ c.2⟩) aug.st R_rej aug.ptr aug.anyExhaust
              (coinStepWeight spec (k₀ + t) aug.st) next :=
          fun _ => ite_eq_left_iff.mpr fun h => absurd hG h
        rw [Finset.sum_congr rfl fun next _ => hUnf next, Finset.sum_comm]
        have h1 : ∀ c : {c : C // c ∈ spec.A_cur (k₀ + t)},
            (∑ next, spec.pCell (k₀ + t) c.1 *
              seqRejDrawTransGiven spec st₀ A_win M_cap ⟨c.1, hAWin ⟨t, ht⟩ c.2⟩
                (S ⟨c.1, hAWin ⟨t, ht⟩ c.2⟩) aug.st R_rej aug.ptr aug.anyExhaust
                (coinStepWeight spec (k₀ + t) aug.st) next) = spec.pCell (k₀ + t) c.1 := fun c => by
          rw [← Finset.mul_sum, sum_seqRejDrawTransGiven_eq_one spec st₀ A_win M_cap _ _ aug.st
            (hG.2.2 c.1 c.2) R_rej aug.ptr aug.anyExhaust (fun w => sum_coinStepWeight _ _ _ w), mul_one]
        rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_coe_sort, spec.hpSum]
      · have hUnf : ∀ next, (if aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
            (∀ c ∈ spec.A_cur (k₀ + t), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0) then
            ∑ c : {c : C // c ∈ spec.A_cur (k₀ + t)}, spec.pCell (k₀ + t) c.1 *
              seqRejDrawTransGiven spec st₀ A_win M_cap ⟨c.1, hAWin ⟨t, ht⟩ c.2⟩
                (S ⟨c.1, hAWin ⟨t, ht⟩ c.2⟩) aug.st R_rej aug.ptr aug.anyExhaust
                (coinStepWeight spec (k₀ + t) aug.st) next
          else
            if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
              fullThreeBandTrans spec (k₀ + t) aug.st next.st else 0) =
          (if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
            fullThreeBandTrans spec (k₀ + t) aug.st next.st else 0) :=
          fun _ => ite_eq_right_iff.mpr fun h => absurd h hG
        rw [Finset.sum_congr rfl fun next _ => hUnf next,
            sum_seqRejState_fixed_local aug.ptr aug.anyExhaust]
        exact (fullThreeBandKernel spec).sum_one (k₀ + t) aug.st
    · simp only [ht, ↓reduceDIte]
      rw [sum_seqRejState_fixed_local aug.ptr aug.anyExhaust]
      exact (fullThreeBandKernel spec).sum_one (k₀ + t) aug.st

/-! ### 3. Unrevealed-Stream Averaging (`unrevAvg`) & Exact Zero-TV Sequential Marginal -/

/-- Agreement of two multi-cell streams on all already-revealed coordinates `< ptr c`. -/
def StreamAgreesBefore {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {A_win : Finset C} {M_cap : ℕ}
    (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1))
    (S₀ S : (c : {c : C // c ∈ A_win}) →
      Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) : Prop :=
  ∀ (c : {c : C // c ∈ A_win}) (i : Fin M_cap), i.1 < (ptr c).1 → S c i = S₀ c i

/-- Uniform average over all unrevealed stream entries (`i ≥ ptr c`), keeping entries `< ptr c`
    fixed to `S₀`. -/
noncomputable def unrevAvg {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) (M_cap : ℕ)
    (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1))
    (S₀ : (c : {c : C // c ∈ A_win}) →
      Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (F : ((c : {c : C // c ∈ A_win}) →
      Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) → ℝ) : ℝ :=
  (∏ c : {c : C // c ∈ A_win},
      (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (M_cap - (ptr c).1)))) *
    ∑ S : (c : {c : C // c ∈ A_win}) →
        Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
      if StreamAgreesBefore ptr S₀ S then F S else 0

lemma unrevAvg_zero {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) (M_cap : ℕ)
    (S₀ : (c : {c : C // c ∈ A_win}) →
      Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (F : ((c : {c : C // c ∈ A_win}) →
      Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) → ℝ) :
    unrevAvg spec st₀ A_win M_cap (fun _ => ⟨0, Nat.zero_lt_succ M_cap⟩) S₀ F =
      (∏ c : {c : C // c ∈ A_win},
          (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ M_cap))) *
        ∑ S, F S := by
  unfold unrevAvg
  simp only [Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  have hTriv : StreamAgreesBefore (fun _ => ⟨0, Nat.zero_lt_succ M_cap⟩) S₀ S := fun _ _ h => (Nat.not_lt_zero _ h).elim
  exact ite_eq_left_iff.mpr fun h => absurd hTriv h

lemma unrevAvg_congr {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {A_win : Finset C} {M_cap : ℕ}
    {ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1)}
    {S₀ : (c : {c : C // c ∈ A_win}) →
      Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}}
    {F G : ((c : {c : C // c ∈ A_win}) →
      Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) → ℝ}
    (h : ∀ S, StreamAgreesBefore ptr S₀ S → F S = G S) :
    unrevAvg spec st₀ A_win M_cap ptr S₀ F = unrevAvg spec st₀ A_win M_cap ptr S₀ G := by
  unfold unrevAvg; congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hA : StreamAgreesBefore ptr S₀ S
  · rw [ite_eq_left_iff.mpr fun hc => absurd hA hc, ite_eq_left_iff.mpr fun hc => absurd hA hc, h S hA]
  · rw [ite_eq_right_iff.mpr fun hc => absurd hc hA, ite_eq_right_iff.mpr fun hc => absurd hc hA]

lemma unrevAvg_mul_const_left {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) (M_cap : ℕ)
    (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1))
    (S₀ : (c : {c : C // c ∈ A_win}) →
      Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (a : ℝ)
    (F : ((c : {c : C // c ∈ A_win}) →
      Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) → ℝ) :
    unrevAvg spec st₀ A_win M_cap ptr S₀ (fun S => a * F S) =
      a * unrevAvg spec st₀ A_win M_cap ptr S₀ F := by
  unfold unrevAvg
  have h1 : ∀ S, (if StreamAgreesBefore ptr S₀ S then a * F S else 0) =
      a * (if StreamAgreesBefore ptr S₀ S then F S else 0) := fun S => by
    by_cases hA : StreamAgreesBefore ptr S₀ S <;> simp [hA]
  simp_rw [h1, ← Finset.mul_sum]; ring

lemma unrevAvg_const {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) (M_cap : ℕ)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1))
    (S₀ : (c : {c : C // c ∈ A_win}) →
      Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (a : ℝ) :
    unrevAvg spec st₀ A_win M_cap ptr S₀ (fun _ => a) = a := by
  rw [show (fun _ => a) = (fun _ => a * (1 : ℝ)) from funext fun _ => (mul_one a).symm]
  rw [unrevAvg_mul_const_left]
  suffices hOne : unrevAvg spec st₀ A_win M_cap ptr S₀ (fun _ => (1 : ℝ)) = 1 by rw [hOne, mul_one]
  unfold unrevAvg
  have hFac : ∀ S : (c : {c : C // c ∈ A_win}) →
      Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
      (if StreamAgreesBefore ptr S₀ S then (1 : ℝ) else 0) =
      ∏ c : {c : C // c ∈ A_win}, ∏ i : Fin M_cap,
        if i.1 < (ptr c).1 then (if S c i = S₀ c i then (1 : ℝ) else 0) else 1 := fun S => by
    by_cases hA : StreamAgreesBefore ptr S₀ S
    · rw [ite_eq_left_iff.mpr fun h => absurd hA h]
      symm; refine Finset.prod_eq_one fun c _ => Finset.prod_eq_one fun i _ => ?_
      by_cases hi : i.1 < (ptr c).1
      · simp only [hi, ↓reduceIte, hA c i hi]
      · simp only [hi, ↓reduceIte]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hA]
      unfold StreamAgreesBefore at hA; push Not at hA
      rcases hA with ⟨c, i, hi, hne⟩
      symm; refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi, hne]
  simp_rw [hFac]
  rw [← Fintype.prod_sum (fun (c : {c : C // c ∈ A_win})
    (Sc : Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) =>
    ∏ i : Fin M_cap, if i.1 < (ptr c).1 then (if Sc i = S₀ c i then (1 : ℝ) else 0) else 1)]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun c _ => ?_
  rw [← Fintype.prod_sum (fun (i : Fin M_cap)
    (x : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) =>
    if i.1 < (ptr c).1 then (if x = S₀ c i then (1 : ℝ) else 0) else 1)]
  have hEach : ∀ i : Fin M_cap,
      (∑ x : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
        if i.1 < (ptr c).1 then (if x = S₀ c i then (1 : ℝ) else 0) else 1) =
      if i.1 < (ptr c).1 then 1 else ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) := fun i => by
    by_cases hi : i.1 < (ptr c).1
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single (S₀ c i)]
      · simp
      · intro x _ hne; exact ite_eq_right_iff.mpr fun h => (hne h).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hi, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
  simp_rw [hEach]
  have hProdVal : (∏ i : Fin M_cap,
      if i.1 < (ptr c).1 then (1 : ℝ) else ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)) =
      ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (M_cap - (ptr c).1) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have hCardEq : ((Finset.univ : Finset (Fin M_cap)).filter (fun i => ¬ i.1 < (ptr c).1)).card =
        M_cap - (ptr c).1 := by
      have hTot : ((Finset.univ : Finset (Fin M_cap)).filter (fun i => i.1 < (ptr c).1)).card +
          ((Finset.univ : Finset (Fin M_cap)).filter (fun i => ¬ i.1 < (ptr c).1)).card = M_cap := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        trans (∑ _i : Fin M_cap, (1 : ℕ))
        · refine Finset.sum_congr rfl fun i _ => by by_cases h : i.1 < (ptr c).1 <;> simp [h]
        · simp
      have hLtCard : ((Finset.univ : Finset (Fin M_cap)).filter (fun i => i.1 < (ptr c).1)).card = (ptr c).1 := by
        have hpLe : (ptr c).1 ≤ M_cap := Nat.le_of_lt_succ (ptr c).2
        let f : Fin (ptr c).1 ↪ Fin M_cap := ⟨fun j => ⟨j.1, lt_of_lt_of_le j.2 hpLe⟩,
          fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hEqSet : (Finset.univ : Finset (Fin M_cap)).filter (fun i => i.1 < (ptr c).1) =
            Finset.univ.map f := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
          constructor
          · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
          · rintro ⟨j, rfl⟩; exact j.2
        rw [hEqSet, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      omega
    exact hCardEq
  rw [hProdVal]
  have hPos : (0 : ℝ) < ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (M_cap - (ptr c).1) :=
    pow_pos (Nat.cast_pos.mpr (hFNe c.1 c.2).card_pos) _
  field_simp [hPos.ne']

/-- **One-Coordinate Peeling Lemma (`unrevAvg_peel_one`)**:
    Peels the single unrevealed entry `(c, ptr c)` out of `unrevAvg ptr S₀ F`, advancing `ptr` to
    `bumpPtr ptr c` with zero dependent-type casts! -/
lemma unrevAvg_peel_one {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) (M_cap : ℕ)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1))
    (c : {c : C // c ∈ A_win}) (hLt : (ptr c).1 < M_cap)
    (S₀ : (c : {c : C // c ∈ A_win}) →
      Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (F : ((c : {c : C // c ∈ A_win}) →
      Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) → ℝ) :
    unrevAvg spec st₀ A_win M_cap ptr S₀ F =
      (1 / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)) *
        ∑ x : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
          unrevAvg spec st₀ A_win M_cap (bumpPtr ptr c)
            (Function.update S₀ c (Function.update (S₀ c) ⟨(ptr c).1, hLt⟩ x)) F := by
  unfold unrevAvg
  have hB : (bumpPtr ptr c c).1 = (ptr c).1 + 1 := bumpPtr_self_val ptr c hLt
  have hSub : M_cap - (ptr c).1 = (M_cap - (bumpPtr ptr c c).1) + 1 := by omega
  have hPref : (∏ c' : {c : C // c ∈ A_win},
        (1 / (((st₀.openSet ∩ spec.cellPts c'.1).card : ℝ) ^ (M_cap - (ptr c').1)))) =
      (1 / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)) *
        (∏ c' : {c : C // c ∈ A_win},
          (1 / (((st₀.openSet ∩ spec.cellPts c'.1).card : ℝ) ^ (M_cap - (bumpPtr ptr c c').1)))) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
    have hRest : (∏ c' ∈ Finset.univ.erase c,
        (1 / (((st₀.openSet ∩ spec.cellPts c'.1).card : ℝ) ^ (M_cap - (ptr c').1)))) =
        ∏ c' ∈ Finset.univ.erase c,
          (1 / (((st₀.openSet ∩ spec.cellPts c'.1).card : ℝ) ^ (M_cap - (bumpPtr ptr c c').1))) :=
      Finset.prod_congr rfl fun c' hc' => by rw [bumpPtr_ne ptr (Finset.ne_of_mem_erase hc')]
    rw [hRest, ← mul_assoc]; congr 1
    have hPos : (0 : ℝ) < ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) :=
      Nat.cast_pos.mpr (hFNe c.1 c.2).card_pos
    rw [hSub, pow_succ]
    field_simp [hPos.ne']
  have hSumSplit : (∑ S : (c : {c : C // c ∈ A_win}) →
        Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
        if StreamAgreesBefore ptr S₀ S then F S else 0) =
      ∑ x : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
        ∑ S : (c : {c : C // c ∈ A_win}) →
          Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
          if StreamAgreesBefore (bumpPtr ptr c)
              (Function.update S₀ c (Function.update (S₀ c) ⟨(ptr c).1, hLt⟩ x)) S then
            F S else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hIff : ∀ x : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
        StreamAgreesBefore (bumpPtr ptr c)
          (Function.update S₀ c (Function.update (S₀ c) ⟨(ptr c).1, hLt⟩ x)) S ↔
        (StreamAgreesBefore ptr S₀ S ∧ S c ⟨(ptr c).1, hLt⟩ = x) := fun x => by
      constructor
      · intro hA
        refine ⟨fun c' i hi => ?_, ?_⟩
        · by_cases hc' : c' = c
          · subst hc'
            have hi' : i.1 < (bumpPtr ptr c' c').1 := by omega
            have hEq := hA c' i hi'
            simp only [Function.update_self] at hEq
            have hNeI : i ≠ ⟨(ptr c').1, hLt⟩ := fun h => by rw [h] at hi; exact lt_irrefl _ hi
            rwa [Function.update_of_ne hNeI] at hEq
          · have hEq := hA c' i (by rwa [bumpPtr_ne ptr hc'])
            rwa [Function.update_of_ne hc'] at hEq
        · have hEq := hA c ⟨(ptr c).1, hLt⟩ (by dsimp only; omega)
          simpa only [Function.update_self] using hEq
      · rintro ⟨hA, hEqX⟩ c' i hi
        by_cases hc' : c' = c
        · subst hc'
          simp only [Function.update_self]
          by_cases hEqI : i = ⟨(ptr c').1, hLt⟩
          · subst hEqI; simp only [Function.update_self]; exact hEqX
          · rw [Function.update_of_ne hEqI]
            have hiLt : i.1 < (ptr c').1 := by
              have hNeVal : i.1 ≠ (ptr c').1 := fun h => hEqI (Fin.ext h)
              omega
            exact hA c' i hiLt
        · rw [Function.update_of_ne hc']
          exact hA c' i (by rwa [bumpPtr_ne ptr hc'] at hi)
    by_cases hA : StreamAgreesBefore ptr S₀ S
    · rw [ite_eq_left_iff.mpr fun h => absurd hA h]
      symm; rw [Finset.sum_eq_single (S c ⟨(ptr c).1, hLt⟩)]
      · exact ite_eq_left_iff.mpr fun h => absurd ((hIff _).mpr ⟨hA, rfl⟩) h
      · intro x _ hne; exact ite_eq_right_iff.mpr fun h => (hne ((hIff x).mp h).2.symm).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right_iff.mpr fun h => absurd h hA]
      symm; exact Finset.sum_eq_zero fun x _ => ite_eq_right_iff.mpr fun h => (hA ((hIff x).mp h).1).elim
  rw [hPref, hSumSplit, mul_assoc, Finset.mul_sum]

/-- **Core `r`-Draw Sequential Averaging Theorem (`unrevAvg_seqRejDrawTransGiven`)**:
    Averaging `seqRejDrawTransGiven r * Φ` over unrevealed entries yields `seqRejDrawTrans r * Ψ`
    **IDENTICALLY** (proved by clean 25-line induction on `r` via `unrevAvg_peel_one`)! -/
lemma unrevAvg_seqRejDrawTransGiven {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) (M_cap : ℕ)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (j : ℕ) (c : {c : C // c ∈ A_win}) (st : FullProcessState n L_idx)
    (_hSub : st.openSet ⊆ st₀.openSet)
    (next : SeqRejState n L_idx {c : C // c ∈ A_win} M_cap)
    (Φ : ((c : {c : C // c ∈ A_win}) →
      Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) → ℝ)
    (Ψ : ℝ)
    (r : ℕ) (ptr : {c : C // c ∈ A_win} → Fin (M_cap + 1)) (ex : Bool)
    (S₀ : (c : {c : C // c ∈ A_win}) →
      Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (hCap : (ptr c).1 + r ≤ M_cap)
    (hΦ : (∀ c', (next.ptr c').1 ≤ (ptr c').1 + (if c' = c then r else 0)) →
      ∀ S₁, unrevAvg spec st₀ A_win M_cap next.ptr S₁ Φ = Ψ) :
    unrevAvg spec st₀ A_win M_cap ptr S₀
      (fun S => seqRejDrawTransGiven spec st₀ A_win M_cap c (S c) st r ptr ex
        (coinStepWeight spec j st) next * Φ S) =
    seqRejDrawTrans spec st₀ A_win M_cap j c st r ptr ex next * Ψ := by
  induction r generalizing ptr S₀ with
  | zero =>
    unfold seqRejDrawTransGiven seqPick seqRejDrawTrans; dsimp only
    by_cases hEq : next.ptr = ptr ∧ next.anyExhaust = true
    · have hLeft : ∀ S,
          (if next.ptr = ptr ∧ next.anyExhaust = true then
            (1 / ((st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
              ∑ fb ∈ st.openSet ∩ spec.cellPts c.1, coinStepWeight spec j st fb next.st else 0) * Φ S =
          ((1 / ((st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
            ∑ fb ∈ st.openSet ∩ spec.cellPts c.1, coinStepWeight spec j st fb next.st) * Φ S :=
        fun _ => by rw [ite_eq_left_iff.mpr fun h => absurd hEq h]
      simp_rw [hLeft]
      rw [unrevAvg_mul_const_left, ite_eq_left_iff.mpr fun h => absurd hEq h]
      congr 1
      have hBnd : ∀ c', (next.ptr c').1 ≤ (ptr c').1 + (if c' = c then 0 else 0) := fun c' => by
        rw [hEq.1]; simp
      have hAvg := hΦ hBnd S₀
      rwa [hEq.1] at hAvg
    · have hLeft : ∀ S,
          (if next.ptr = ptr ∧ next.anyExhaust = true then
            (1 / ((st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
              ∑ fb ∈ st.openSet ∩ spec.cellPts c.1, coinStepWeight spec j st fb next.st else 0) * Φ S = 0 :=
        fun _ => by rw [ite_eq_right_iff.mpr fun h => absurd h hEq, zero_mul]
      simp_rw [hLeft]
      rw [unrevAvg_const spec st₀ A_win M_cap hFNe, ite_eq_right_iff.mpr fun h => absurd h hEq, zero_mul]
  | succ r ih =>
    have hLt : (ptr c).1 < M_cap := by omega
    have hB : (bumpPtr ptr c c).1 = (ptr c).1 + 1 := bumpPtr_self_val ptr c hLt
    rw [unrevAvg_peel_one spec st₀ A_win M_cap hFNe ptr c hLt S₀]
    have hPerX : ∀ x : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
        unrevAvg spec st₀ A_win M_cap (bumpPtr ptr c)
          (Function.update S₀ c (Function.update (S₀ c) ⟨(ptr c).1, hLt⟩ x))
          (fun S => seqRejDrawTransGiven spec st₀ A_win M_cap c (S c) st (r + 1) ptr ex
            (coinStepWeight spec j st) next * Φ S) =
        if x.1 ∈ st.openSet ∩ spec.cellPts c.1 then
          (if next.ptr = bumpPtr ptr c ∧ next.anyExhaust = ex then coinStepWeight spec j st x.1 next.st else 0) * Ψ
        else
          seqRejDrawTrans spec st₀ A_win M_cap j c st r (bumpPtr ptr c) ex next * Ψ := by
      intro x
      set S₁ := Function.update S₀ c (Function.update (S₀ c) ⟨(ptr c).1, hLt⟩ x)
      have hAgreeX : ∀ S, StreamAgreesBefore (bumpPtr ptr c) S₁ S → S c ⟨(ptr c).1, hLt⟩ = x := fun S hA => by
        have hEq := hA c ⟨(ptr c).1, hLt⟩ (by dsimp only; omega)
        simpa only [S₁, Function.update_self] using hEq
      by_cases hxV : x.1 ∈ st.openSet ∩ spec.cellPts c.1
      · rw [ite_eq_left_iff.mpr fun h => absurd hxV h]
        have hCong : unrevAvg spec st₀ A_win M_cap (bumpPtr ptr c) S₁
            (fun S => seqRejDrawTransGiven spec st₀ A_win M_cap c (S c) st (r + 1) ptr ex
              (coinStepWeight spec j st) next * Φ S) =
            unrevAvg spec st₀ A_win M_cap (bumpPtr ptr c) S₁
              (fun S => (if next.ptr = bumpPtr ptr c ∧ next.anyExhaust = ex then
                coinStepWeight spec j st x.1 next.st else 0) * Φ S) := by
          refine unrevAvg_congr fun S hA => ?_
          have hSx : S c ⟨(ptr c).1, hLt⟩ = x := hAgreeX S hA
          conv_lhs => unfold seqRejDrawTransGiven seqPick
          dsimp only
          simp only [hLt, ↓reduceDIte, hSx, hxV, ↓reduceIte]
        rw [hCong, unrevAvg_mul_const_left]
        by_cases hEq : next.ptr = bumpPtr ptr c ∧ next.anyExhaust = ex
        · rw [ite_eq_left_iff.mpr fun h => absurd hEq h]
          congr 1
          have hBnd : ∀ c', (next.ptr c').1 ≤ (ptr c').1 + (if c' = c then r + 1 else 0) := fun c' => by
            rw [hEq.1]
            by_cases hc' : c' = c
            · subst hc'; rw [hB]; simp
            · rw [bumpPtr_ne ptr hc']; simp [hc']
          have hAvg := hΦ hBnd S₁
          rwa [hEq.1] at hAvg
        · rw [ite_eq_right_iff.mpr fun h => absurd h hEq, zero_mul, zero_mul]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hxV]
        have hCong : unrevAvg spec st₀ A_win M_cap (bumpPtr ptr c) S₁
            (fun S => seqRejDrawTransGiven spec st₀ A_win M_cap c (S c) st (r + 1) ptr ex
              (coinStepWeight spec j st) next * Φ S) =
            unrevAvg spec st₀ A_win M_cap (bumpPtr ptr c) S₁
              (fun S => seqRejDrawTransGiven spec st₀ A_win M_cap c (S c) st r (bumpPtr ptr c) ex
                (coinStepWeight spec j st) next * Φ S) := by
          refine unrevAvg_congr fun S hA => ?_
          have hSx : S c ⟨(ptr c).1, hLt⟩ = x := hAgreeX S hA
          conv_lhs => unfold seqRejDrawTransGiven seqPick
          conv_rhs => unfold seqRejDrawTransGiven
          dsimp only
          simp only [hLt, ↓reduceDIte, hSx, hxV, ↓reduceIte]
        rw [hCong]
        refine ih (bumpPtr ptr c) S₁ (by omega) (fun hBnd' S₂ => hΦ (fun c' => ?_) S₂)
        have hcB := hBnd' c'
        by_cases hc' : c' = c
        · subst hc'; rw [hB] at hcB; simp only [↓reduceIte] at hcB ⊢; omega
        · rw [bumpPtr_ne ptr hc'] at hcB; simpa only [hc', ↓reduceIte] using hcB
    rw [Finset.sum_congr rfl fun x _ => hPerX x]
    conv_rhs => unfold seqRejDrawTrans; dsimp only
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← Finset.sum_mul,
        ← add_mul, mul_assoc]
    congr 1; congr 1
    have hSum1 : (∑ x ∈ Finset.univ.filter
          (fun x : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} =>
            x.1 ∈ st.openSet ∩ spec.cellPts c.1),
          (if next.ptr = bumpPtr ptr c ∧ next.anyExhaust = ex then coinStepWeight spec j st x.1 next.st else 0)) =
        if next.ptr = bumpPtr ptr c ∧ next.anyExhaust = ex then
          ∑ w ∈ (st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∈ st.openSet ∩ spec.cellPts c.1),
            coinStepWeight spec j st w next.st
        else 0 := by
      by_cases hEq : next.ptr = bumpPtr ptr c ∧ next.anyExhaust = ex
      · rw [ite_eq_left_iff.mpr fun h => absurd hEq h]
        simp_rw [ite_eq_left_iff.mpr fun h => absurd hEq h]
        rw [Finset.sum_filter, Finset.sum_coe_sort (st₀.openSet ∩ spec.cellPts c.1)
          (fun w => if w ∈ st.openSet ∩ spec.cellPts c.1 then coinStepWeight spec j st w next.st else 0),
          Finset.sum_filter]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hEq]
        exact Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd h hEq
    have hCard2 : (Finset.univ.filter
        (fun x : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} =>
          x.1 ∉ st.openSet ∩ spec.cellPts c.1)).card =
        ((st₀.openSet ∩ spec.cellPts c.1).filter (fun x => x ∉ st.openSet ∩ spec.cellPts c.1)).card := by
      rw [Finset.card_filter, Finset.card_filter]
      exact Finset.sum_coe_sort (st₀.openSet ∩ spec.cellPts c.1)
        (fun w => if w ∉ st.openSet ∩ spec.cellPts c.1 then (1 : ℕ) else 0)
    rw [hSum1, hCard2]

/-- Exact suffix product of Markov transitions from step `k` to `mFull`. -/
noncomputable def suffixProd {S : Type*} [Fintype S] (K : MarkovKernel S) {mFull : ℕ}
    (ω : Fin (mFull + 1) → S) (k : ℕ) (hk : k ≤ mFull) : ℝ :=
  ∏ t : Fin (mFull - k),
    K.trans (k + t.1) (ω ⟨k + t.1, by omega⟩) (ω ⟨k + t.1 + 1, by omega⟩)

lemma suffixProd_eq_of_eq {S : Type*} [Fintype S] (K : MarkovKernel S) {mFull : ℕ}
    (ω : Fin (mFull + 1) → S) {a b : ℕ} (hab : a = b) (ha : a ≤ mFull) (hb : b ≤ mFull) :
    suffixProd K ω a ha = suffixProd K ω b hb := by
  subst hab; rfl

lemma suffixProd_step {S : Type*} [Fintype S] (K : MarkovKernel S) {mFull : ℕ}
    (ω : Fin (mFull + 1) → S) {k : ℕ} (hk : k < mFull) :
    suffixProd K ω k hk.le =
      K.trans k (ω ⟨k, Nat.lt_succ_of_lt hk⟩) (ω ⟨k + 1, Nat.succ_lt_succ hk⟩) *
        suffixProd K ω (k + 1) hk := by
  unfold suffixProd
  have hSub : mFull - k = (mFull - (k + 1)) + 1 := by omega
  let e : Fin (mFull - k) ≃ Fin ((mFull - (k + 1)) + 1) := finCongr hSub
  rw [← Equiv.prod_comp e.symm, Fin.prod_univ_succ]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  have hS : (e.symm t.succ).1 = t.1 + 1 := rfl
  have hA : k + (t.1 + 1) = k + 1 + t.1 := by omega
  simp only [hS, hA]

/-- **Backward-Horizon Induction (`unrevAvg_pathWeight_eq`)**:
    Averaging `pathWeight (seqRejGivenStreamKernel S)` uniformly over ALL streams `S` recovers
    `pathWeight (seqRejKernel)` **IDENTICALLY** for every trajectory `ω`! -/
theorem unrevAvg_pathWeight_eq {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (hmLe : m₁ ≤ mFull)
    (A_win : Finset C) (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (M_cap : ℕ) (hMCap : m₁ * R_rej ≤ M_cap)
    (S₀ : (c : {c : C // c ∈ A_win}) →
      Fin M_cap → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
    (ω : Fin (mFull + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} M_cap) :
    unrevAvg spec st₀ A_win M_cap (fun _ => ⟨0, Nat.zero_lt_succ M_cap⟩) S₀
      (fun S => pathWeight (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap S)
        (initSeqRejState st₀) mFull ω) =
    pathWeight (seqRejKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap)
      (initSeqRejState st₀) mFull ω := by
  -- Prove backward induction on `d ≤ m₁` at `k = m₁ - d`!
  have hBack : ∀ d : ℕ, (hd : d ≤ m₁) →
      let k := m₁ - d
      have hkLe : k ≤ mFull := le_trans (Nat.sub_le m₁ d) hmLe
      (∀ c, ((ω ⟨k, Nat.lt_succ_of_le hkLe⟩).ptr c).1 + d * R_rej ≤ M_cap) →
      ∀ S₁,
        unrevAvg spec st₀ A_win M_cap (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).ptr S₁
          (fun S => suffixProd (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap S) ω k hkLe) =
        suffixProd (seqRejKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap) ω k hkLe := by
    intro d
    induction d with
    | zero =>
      intro _ k hkLe _ S₁
      have hkEq : k = m₁ := Nat.sub_zero m₁
      have hSame : ∀ S,
          suffixProd (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap S) ω k hkLe =
          suffixProd (seqRejKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap) ω k hkLe := fun S => by
        unfold suffixProd
        refine Finset.prod_congr rfl fun t _ => ?_
        have hNotLt : ¬ (k + t.1 < m₁) := by omega
        dsimp only [seqRejGivenStreamKernel, seqRejKernel, seqRejTrans]
        simp only [hNotLt, ↓reduceDIte]
      simp_rw [hSame]
      exact unrevAvg_const spec st₀ A_win M_cap hFNe _ S₁ _
    | succ d ih =>
      intro hd k hkLe hCap S₁
      have hkLtM1 : k < m₁ := by omega
      have hkLt : k < mFull := lt_of_lt_of_le hkLtM1 hmLe
      have hNextEq : k + 1 = m₁ - d := by omega
      have hStepG : ∀ S,
          suffixProd (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap S) ω k hkLe =
          (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap S).trans k
            (ω ⟨k, Nat.lt_succ_of_lt hkLt⟩) (ω ⟨k + 1, Nat.succ_lt_succ hkLt⟩) *
            suffixProd (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap S) ω (k + 1) hkLt :=
        fun S => suffixProd_step _ ω hkLt
      simp_rw [hStepG]
      rw [suffixProd_step _ ω hkLt]
      set aug := ω ⟨k, Nat.lt_succ_of_lt hkLt⟩
      set next := ω ⟨k + 1, Nat.succ_lt_succ hkLt⟩
      have hIH : (∀ c, (next.ptr c).1 + d * R_rej ≤ M_cap) →
          ∀ S₂, unrevAvg spec st₀ A_win M_cap next.ptr S₂
            (fun S => suffixProd (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap S) ω (k + 1) hkLt) =
          suffixProd (seqRejKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap) ω (k + 1) hkLt := by
        intro hCapN S₂
        have hCall := ih (Nat.le_of_succ_le hd)
        have hFinEq : (⟨k + 1, Nat.succ_lt_succ hkLt⟩ : Fin (mFull + 1)) =
            ⟨m₁ - d, Nat.lt_succ_of_le (le_trans (Nat.sub_le m₁ d) hmLe)⟩ := Fin.ext hNextEq
        have hRes := hCall (fun c => by rw [← hFinEq]; exact hCapN c) S₂
        have hPtrEq : (ω ⟨m₁ - d, Nat.lt_succ_of_le (le_trans (Nat.sub_le m₁ d) hmLe)⟩).ptr = next.ptr := by
          rw [← hFinEq]
        rw [hPtrEq] at hRes
        have hSufEq : ∀ K : MarkovKernel (SeqRejState n L_idx {c : C // c ∈ A_win} M_cap),
            suffixProd K ω (m₁ - d) (le_trans (Nat.sub_le m₁ d) hmLe) = suffixProd K ω (k + 1) hkLt :=
          fun K => suffixProd_eq_of_eq K ω hNextEq.symm _ _
        simpa only [hSufEq] using hRes
      have hTrG : ∀ S, (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap S).trans k aug next =
          if aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
              (∀ c ∈ spec.A_cur (k₀ + k), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0) then
            ∑ c : {c : C // c ∈ spec.A_cur (k₀ + k)},
              spec.pCell (k₀ + k) c.1 *
                seqRejDrawTransGiven spec st₀ A_win M_cap ⟨c.1, hAWin ⟨k, hkLtM1⟩ c.2⟩
                  (S ⟨c.1, hAWin ⟨k, hkLtM1⟩ c.2⟩) aug.st R_rej aug.ptr aug.anyExhaust
                  (coinStepWeight spec (k₀ + k) aug.st) next
          else
            if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
              fullThreeBandTrans spec (k₀ + k) aug.st next.st else 0 := fun S => by
        dsimp only [seqRejGivenStreamKernel]; simp only [hkLtM1, ↓reduceDIte]
      have hTrK : (seqRejKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap).trans k aug next =
          if aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
              (∀ c ∈ spec.A_cur (k₀ + k), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0) then
            ∑ c : {c : C // c ∈ spec.A_cur (k₀ + k)},
              spec.pCell (k₀ + k) c.1 *
                seqRejDrawTrans spec st₀ A_win M_cap (k₀ + k) ⟨c.1, hAWin ⟨k, hkLtM1⟩ c.2⟩
                  aug.st R_rej aug.ptr aug.anyExhaust next
          else
            if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
              fullThreeBandTrans spec (k₀ + k) aug.st next.st else 0 := by
        dsimp only [seqRejKernel, seqRejTrans]; simp only [hkLtM1, ↓reduceDIte]
      simp_rw [hTrG]; rw [hTrK]
      by_cases hG : aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
          (∀ c ∈ spec.A_cur (k₀ + k), (aug.st.openSet ∩ spec.cellPts c).card ≠ 0)
      · simp_rw [ite_eq_left_iff.mpr fun h => absurd hG h]
        have hLin : unrevAvg spec st₀ A_win M_cap aug.ptr S₁
            (fun S => (∑ c : {c : C // c ∈ spec.A_cur (k₀ + k)},
                spec.pCell (k₀ + k) c.1 *
                  seqRejDrawTransGiven spec st₀ A_win M_cap ⟨c.1, hAWin ⟨k, hkLtM1⟩ c.2⟩
                    (S ⟨c.1, hAWin ⟨k, hkLtM1⟩ c.2⟩) aug.st R_rej aug.ptr aug.anyExhaust
                    (coinStepWeight spec (k₀ + k) aug.st) next) *
              suffixProd (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap S) ω (k + 1) hkLt) =
            ∑ c : {c : C // c ∈ spec.A_cur (k₀ + k)}, spec.pCell (k₀ + k) c.1 *
              unrevAvg spec st₀ A_win M_cap aug.ptr S₁
                (fun S => seqRejDrawTransGiven spec st₀ A_win M_cap ⟨c.1, hAWin ⟨k, hkLtM1⟩ c.2⟩
                    (S ⟨c.1, hAWin ⟨k, hkLtM1⟩ c.2⟩) aug.st R_rej aug.ptr aug.anyExhaust
                    (coinStepWeight spec (k₀ + k) aug.st) next *
                  suffixProd (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap S) ω (k + 1) hkLt) := by
          unfold unrevAvg
          have hSwap : (∑ S, if StreamAgreesBefore aug.ptr S₁ S then
              (∑ c : {c : C // c ∈ spec.A_cur (k₀ + k)},
                spec.pCell (k₀ + k) c.1 *
                  seqRejDrawTransGiven spec st₀ A_win M_cap ⟨c.1, hAWin ⟨k, hkLtM1⟩ c.2⟩
                    (S ⟨c.1, hAWin ⟨k, hkLtM1⟩ c.2⟩) aug.st R_rej aug.ptr aug.anyExhaust
                    (coinStepWeight spec (k₀ + k) aug.st) next) *
                suffixProd (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap S) ω (k + 1) hkLt
            else 0) =
            ∑ c : {c : C // c ∈ spec.A_cur (k₀ + k)}, spec.pCell (k₀ + k) c.1 *
              ∑ S, if StreamAgreesBefore aug.ptr S₁ S then
                seqRejDrawTransGiven spec st₀ A_win M_cap ⟨c.1, hAWin ⟨k, hkLtM1⟩ c.2⟩
                  (S ⟨c.1, hAWin ⟨k, hkLtM1⟩ c.2⟩) aug.st R_rej aug.ptr aug.anyExhaust
                  (coinStepWeight spec (k₀ + k) aug.st) next *
                suffixProd (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap S) ω (k + 1) hkLt
              else 0 := by
            have hIn : ∀ S, (if StreamAgreesBefore aug.ptr S₁ S then
                (∑ c : {c : C // c ∈ spec.A_cur (k₀ + k)},
                  spec.pCell (k₀ + k) c.1 *
                    seqRejDrawTransGiven spec st₀ A_win M_cap ⟨c.1, hAWin ⟨k, hkLtM1⟩ c.2⟩
                      (S ⟨c.1, hAWin ⟨k, hkLtM1⟩ c.2⟩) aug.st R_rej aug.ptr aug.anyExhaust
                      (coinStepWeight spec (k₀ + k) aug.st) next) *
                  suffixProd (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap S) ω (k + 1) hkLt
              else 0) =
              ∑ c : {c : C // c ∈ spec.A_cur (k₀ + k)},
                spec.pCell (k₀ + k) c.1 *
                  (if StreamAgreesBefore aug.ptr S₁ S then
                    seqRejDrawTransGiven spec st₀ A_win M_cap ⟨c.1, hAWin ⟨k, hkLtM1⟩ c.2⟩
                      (S ⟨c.1, hAWin ⟨k, hkLtM1⟩ c.2⟩) aug.st R_rej aug.ptr aug.anyExhaust
                      (coinStepWeight spec (k₀ + k) aug.st) next *
                    suffixProd (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap S) ω (k + 1) hkLt
                  else 0) := fun S => by
              by_cases hA : StreamAgreesBefore aug.ptr S₁ S
              · rw [ite_eq_left_iff.mpr fun h => absurd hA h, Finset.sum_mul]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [ite_eq_left_iff.mpr fun h => absurd hA h]; ring
              · rw [ite_eq_right_iff.mpr fun h => absurd h hA]
                symm; exact Finset.sum_eq_zero fun c _ => by rw [ite_eq_right_iff.mpr fun h => absurd h hA, mul_zero]
            simp_rw [hIn]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c _ => by rw [← Finset.mul_sum]
          rw [hSwap, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [hLin, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [mul_assoc]; congr 1
        let cAct : {c : C // c ∈ A_win} := ⟨c.1, hAWin ⟨k, hkLtM1⟩ c.2⟩
        have hCapC : (aug.ptr cAct).1 + R_rej ≤ M_cap := by
          have h1 := hCap cAct; rw [Nat.succ_mul] at h1; omega
        refine unrevAvg_seqRejDrawTransGiven spec st₀ A_win M_cap hFNe (k₀ + k) cAct aug.st hG.2.1 next
          (fun S => suffixProd (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap S) ω (k + 1) hkLt)
          (suffixProd (seqRejKernel spec st₀ R_rej k₀ m₁ A_win hAWin M_cap) ω (k + 1) hkLt)
          R_rej aug.ptr aug.anyExhaust S₁ hCapC (fun hBnd S₂ => hIH (fun c' => ?_) S₂)
        have h1 := hBnd c'
        have h2 := hCap c'
        rw [Nat.succ_mul] at h2
        by_cases hc' : c' = cAct
        · subst hc'; simp only [↓reduceIte] at h1; omega
        · simp only [hc', ↓reduceIte] at h1; omega
      · simp_rw [ite_eq_right_iff.mpr fun h => absurd h hG]
        by_cases hEq : next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust
        · simp_rw [ite_eq_left_iff.mpr fun h => absurd hEq h]
          rw [unrevAvg_mul_const_left]; congr 1
          have hCapN : ∀ c', (next.ptr c').1 + d * R_rej ≤ M_cap := fun c' => by
            rw [hEq.1]; have h2 := hCap c'; rw [Nat.succ_mul] at h2; omega
          have hAvg := hIH hCapN S₁
          rwa [hEq.1] at hAvg
        · simp_rw [ite_eq_right_iff.mpr fun h => absurd h hEq, zero_mul]
          exact unrevAvg_const spec st₀ A_win M_cap hFNe aug.ptr S₁ 0
  -- Combine `d = m₁` (`k = 0`) with the initial indicator `ω 0 = initSeqRejState st₀`!
  have hPW : ∀ K : MarkovKernel (SeqRejState n L_idx {c : C // c ∈ A_win} M_cap),
      pathWeight K (initSeqRejState st₀) mFull ω =
        (if ω 0 = initSeqRejState st₀ then (1 : ℝ) else 0) * suffixProd K ω 0 (Nat.zero_le mFull) := fun K => by
    unfold pathWeight suffixProd
    congr 1
    have hSub0 : mFull - 0 = mFull := Nat.sub_zero mFull
    let e : Fin (mFull - 0) ≃ Fin mFull := finCongr hSub0
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun t _ => ?_
    have hE : (e t).1 = t.1 := rfl
    simp only [zero_add, hE]; rfl
  simp_rw [hPW]
  by_cases hInit : ω 0 = initSeqRejState st₀
  · simp_rw [ite_eq_left_iff.mpr fun h => absurd hInit h, one_mul]
    have hCall := hBack m₁ le_rfl
    have hSub : m₁ - m₁ = 0 := Nat.sub_self m₁
    have hFin0 : (⟨m₁ - m₁, Nat.lt_succ_of_le (le_trans (Nat.sub_le m₁ m₁) hmLe)⟩ : Fin (mFull + 1)) = 0 :=
      Fin.ext hSub
    have hPtr0 : (ω ⟨m₁ - m₁, Nat.lt_succ_of_le (le_trans (Nat.sub_le m₁ m₁) hmLe)⟩).ptr =
        fun _ => ⟨0, Nat.zero_lt_succ M_cap⟩ := by
      rw [hFin0, hInit]; rfl
    have hRes := hCall (fun c => by rw [hPtr0]; simp [hMCap]) S₀
    rw [hPtr0] at hRes
    have hSuf0 : ∀ K : MarkovKernel (SeqRejState n L_idx {c : C // c ∈ A_win} M_cap),
        suffixProd K ω (m₁ - m₁) (le_trans (Nat.sub_le m₁ m₁) hmLe) = suffixProd K ω 0 (Nat.zero_le mFull) :=
      fun K => suffixProd_eq_of_eq K ω (Nat.sub_self m₁) _ _
    simpa only [hSuf0] using hRes
  · simp_rw [ite_eq_right_iff.mpr fun h => absurd h hInit, zero_mul]
    exact unrevAvg_const spec st₀ A_win M_cap hFNe _ S₀ 0

/-! ### 4. Exact Finite Sample Space `SeqGridSample`, `seqGridProbSpace`, and Exact Marginals -/

/-- Exact finite sample space coupling ONE two-block Bernoulli grid `(L_lo c + L_mid c)` per cell,
    uniform fallback streams `fb`, independent step-indexed two-sided virtual coins `(virtLo, virtDel)`,
    independent upper thinning coins `thinHi`, and sequential-cursor path `ω_seq`. -/
structure SeqGridSample {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ) where
  grid    : (c : {c : C // c ∈ A_win}) →
              ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} ×
                Fin (L_lo c + L_mid c) → Bool)
  fb      : (c : {c : C // c ∈ A_win}) →
              (Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
  cSeq    : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}
  virtLo  : Fin m₁ → L_idx → Bool
  virtDel : Fin m₁ → L_idx → Bool
  thinHi  : Fin m₁ → (Fin n × Fin n) → Bool
  ω_seq   : Fin (mFull + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} (m₁ * R_rej)

noncomputable instance instFintypeSeqGridSample {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ) :
    Fintype (SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) :=
  Fintype.ofEquiv
    (((c : {c : C // c ∈ A_win}) →
        ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool)) ×
     ((c : {c : C // c ∈ A_win}) →
        (Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})) ×
     ((t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}) ×
     (Fin m₁ → L_idx → Bool) ×
     (Fin m₁ → L_idx → Bool) ×
     (Fin m₁ → (Fin n × Fin n) → Bool) ×
     (Fin (mFull + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} (m₁ * R_rej)))
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
      invFun := fun s => (s.grid, s.fb, s.cSeq, s.virtLo, s.virtDel, s.thinHi, s.ω_seq)
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }

/-- Fast one-shot stepwise sum expansion over `SeqGridSample`. -/
private lemma sum_SeqGridSample {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (f : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid → ℝ) :
    (∑ s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid, f s) =
      ∑ g, ∑ fb, ∑ cs, ∑ vl, ∑ vd, ∑ th, ∑ ω, f ⟨g, fb, cs, vl, vd, th, ω⟩ := by
  let T1 := (c : {c : C // c ∈ A_win}) →
    ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool)
  let T2 := (c : {c : C // c ∈ A_win}) →
    (Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
  let T3 := (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}
  let T4 := Fin m₁ → L_idx → Bool
  let T5 := Fin m₁ → L_idx → Bool
  let T6 := Fin m₁ → (Fin n × Fin n) → Bool
  let T7 := Fin (mFull + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} (m₁ * R_rej)
  let e : (T1 × T2 × T3 × T4 × T5 × T6 × T7) ≃
      SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid :=
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
      invFun := fun s => (s.grid, s.fb, s.cSeq, s.virtLo, s.virtDel, s.thinHi, s.ω_seq)
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun fb _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun cs _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun vl _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun vd _ => ?_
  rw [Fintype.sum_prod_type]; rfl

/-- Per-cell extracted uniform stream of a `SeqGridSample`. -/
noncomputable def seqGridStream {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    (c : {c : C // c ∈ A_win}) :
    Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} :=
  streamOf (L_lo c + L_mid c) (m₁ * R_rej) (s.grid c) (s.fb c)

/-- Exact finite probability space `seqGridProbSpace` coupling the two-block Bernoulli grids,
    step-indexed two-sided virtual coins `(virtLo, virtDel)`, upper thinning coins `thinHi`,
    and sequential-cursor Markov chain `seqRejKernel` with **ZERO TV error**! -/
noncomputable def seqGridProbSpace {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1) :
    FinProbSpace (SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) where
  prob s :=
    (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (s.grid c)) *
    (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
    (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (s.cSeq t).1) *
    (∏ t : Fin m₁, bernWeight (pVirtLo t) (s.virtLo t)) *
    (∏ t : Fin m₁, bernWeight (pVirtDel t) (s.virtDel t)) *
    (∏ t : Fin m₁, bernWeight (pThinHi t) (s.thinHi t)) *
    pathWeight (seqRejGivenKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej)
      pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0
      (seqGridStream s) s.cSeq s.virtLo s.virtDel s.thinHi)
      (initSeqRejState st₀) mFull s.ω_seq
  prob_nonneg s := by
    have h1 : 0 ≤ ∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (s.grid c) :=
      Finset.prod_nonneg fun c _ => bernWeight_nonneg (fun _ => hpc0 c) (fun _ => hpc1 c) (s.grid c)
    have h2 : 0 ≤ ∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej))) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have h3 : 0 ≤ ∏ t : Fin m₁, spec.pCell (k₀ + t.1) (s.cSeq t).1 :=
      Finset.prod_nonneg fun t _ => spec.hp0 (k₀ + t.1) (s.cSeq t).1 (s.cSeq t).2
    have h4 : 0 ≤ ∏ t : Fin m₁, bernWeight (pVirtLo t) (s.virtLo t) :=
      Finset.prod_nonneg fun t _ => bernWeight_nonneg (hlo0 t) (hlo1 t) (s.virtLo t)
    have h5 : 0 ≤ ∏ t : Fin m₁, bernWeight (pVirtDel t) (s.virtDel t) :=
      Finset.prod_nonneg fun t _ => bernWeight_nonneg (hdel0 t) (hdel1 t) (s.virtDel t)
    have h6 : 0 ≤ ∏ t : Fin m₁, bernWeight (pThinHi t) (s.thinHi t) :=
      Finset.prod_nonneg fun t _ => bernWeight_nonneg (ht0 t) (ht1 t) (s.thinHi t)
    have h7 : 0 ≤ pathWeight (seqRejGivenKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej)
        pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0
        (seqGridStream s) s.cSeq s.virtLo s.virtDel s.thinHi) (initSeqRejState st₀) mFull s.ω_seq :=
      pathWeight_nonneg _ _ _ _
    positivity
  sum_prob := by
    rw [sum_SeqGridSample]
    -- 1. Sum out `ω_seq` (= 1)
    have hSumW :
        ∀ (g : (c : {c : C // c ∈ A_win}) →
            ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool))
          (fb : (c : {c : C // c ∈ A_win}) →
            (Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}))
          (cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)})
          (vl vd : Fin m₁ → L_idx → Bool) (th : Fin m₁ → (Fin n × Fin n) → Bool),
        (∑ ω : Fin (mFull + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} (m₁ * R_rej),
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) *
          pathWeight (seqRejGivenKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej)
            pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0
            (seqGridStream ⟨g, fb, cs, vl, vd, th, ω⟩) cs vl vd th)
            (initSeqRejState st₀) mFull ω) =
        (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
        (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
        (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
        (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
        (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
        (∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) := fun g fb cs vl vd th => by
      have hStream : ∀ (ω : Fin (mFull + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} (m₁ * R_rej)),
          seqGridStream ⟨g, fb, cs, vl, vd, th, ω⟩ =
          fun c => streamOf (L_lo c + L_mid c) (m₁ * R_rej) (g c) (fb c) := fun _ => rfl
      simp_rw [hStream]
      rw [← Finset.mul_sum, sum_pathWeight_eq_one, mul_one]
    simp_rw [hSumW]
    have hThin1 : (∑ th : Fin m₁ → (Fin n × Fin n) → Bool, ∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) = 1 := by
      rw [← Fintype.prod_sum (fun t tc => bernWeight (pThinHi t) tc)]
      exact Finset.prod_eq_one fun t _ => sum_bernWeight _
    have hVDel1 : (∑ vd : Fin m₁ → L_idx → Bool, ∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) = 1 := by
      rw [← Fintype.prod_sum (fun t vc => bernWeight (pVirtDel t) vc)]
      exact Finset.prod_eq_one fun t _ => sum_bernWeight _
    have hVLo1 : (∑ vl : Fin m₁ → L_idx → Bool, ∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) = 1 := by
      rw [← Fintype.prod_sum (fun t vc => bernWeight (pVirtLo t) vc)]
      exact Finset.prod_eq_one fun t _ => sum_bernWeight _
    have hCS1 : (∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
        ∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) = 1 := by
      rw [← Fintype.prod_sum (fun (t : Fin m₁) (c : {c : C // c ∈ spec.A_cur (k₀ + t.1)}) => spec.pCell (k₀ + t.1) c.1)]
      exact Finset.prod_eq_one fun t _ => by
        rw [Finset.sum_coe_sort (spec.A_cur (k₀ + t.1)) (fun c => spec.pCell (k₀ + t.1) c), spec.hpSum]
    have hFb1 : (∑ _fb : (c : {c : C // c ∈ A_win}) →
        (Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
        ∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) = 1 := by
      rw [← Fintype.prod_sum (fun (c : {c : C // c ∈ A_win})
        (_f : Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) =>
        1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))]
      refine Finset.prod_eq_one fun c _ => ?_
      have hPos : (0 : ℝ) < ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej) :=
        pow_pos (Nat.cast_pos.mpr (hFNe c.1 c.2).card_pos) _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
      field_simp [hPos.ne']
    have hG1 : (∑ g : (c : {c : C // c ∈ A_win}) →
        ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool),
        ∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) = 1 := by
      rw [← Fintype.prod_sum (fun c gc => bernWeight (fun _ => p_c c) gc)]
      exact Finset.prod_eq_one fun c _ => sum_bernWeight _
    have hPeel :
        ∀ (g : (c : {c : C // c ∈ A_win}) →
            ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool))
          (_fb : (c : {c : C // c ∈ A_win}) →
            (Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})),
        (∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
          ∑ vl : Fin m₁ → L_idx → Bool, ∑ vd : Fin m₁ → L_idx → Bool, ∑ th : Fin m₁ → (Fin n × Fin n) → Bool,
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))) =
        (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
        (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) := by
      intro g _fb
      have h1 : ∀ (cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)})
          (vl vd : Fin m₁ → L_idx → Bool),
          (∑ th : Fin m₁ → (Fin n × Fin n) → Bool,
            (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
            (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
            (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
            (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
            (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
            (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))) =
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) := fun _ _ _ => by
        rw [← Finset.mul_sum, hThin1, mul_one]
      have h2 : ∀ (cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)})
          (vl : Fin m₁ → L_idx → Bool),
          (∑ vd : Fin m₁ → L_idx → Bool,
            (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
            (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
            (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
            (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
            (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t))) =
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) := fun _ _ => by
        rw [← Finset.mul_sum, hVDel1, mul_one]
      have h3 : ∀ (cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}),
          (∑ vl : Fin m₁ → L_idx → Bool,
            (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
            (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
            (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
            (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t))) =
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) := fun _ => by
        rw [← Finset.mul_sum, hVLo1, mul_one]
      simp_rw [h1, h2, h3]
      rw [← Finset.mul_sum, hCS1, mul_one]
    refine (Finset.sum_congr rfl fun g _ => ?_).trans hG1
    rw [Finset.sum_congr rfl fun fb _ => hPeel g fb, ← Finset.mul_sum, hFb1, mul_one]

/-- **Base-Marginal Projection of `seqGridProbSpace`**:
    Any event depending ONLY on `(grid, cSeq, virtLo, virtDel, thinHi)` integrates out `(fb, ω_seq)`
    identically to `1`! -/
theorem seqGridProbSpace_marginal_base {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    (E : ((c : {c : C // c ∈ A_win}) →
            ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool)) →
          ((t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}) →
          (Fin m₁ → L_idx → Bool) → (Fin m₁ → L_idx → Bool) →
          (Fin m₁ → (Fin n × Fin n) → Bool) → Prop) :
    (seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).probOf
        (fun s => E s.grid s.cSeq s.virtLo s.virtDel s.thinHi) =
    ∑ g, ∑ cs, ∑ vl, ∑ vd, ∑ th,
      if E g cs vl vd th then
        (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
        (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
        (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
        (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
        (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
      else 0 := by
  unfold FinProbSpace.probOf seqGridProbSpace; dsimp only
  rw [sum_SeqGridSample]
  have hFb1 : (∑ _fb : (c : {c : C // c ∈ A_win}) →
      (Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
      ∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) = 1 := by
    rw [← Fintype.prod_sum (fun (c : {c : C // c ∈ A_win})
      (_f : Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) =>
      1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))]
    refine Finset.prod_eq_one fun c _ => ?_
    have hPos : (0 : ℝ) < ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej) :=
      pow_pos (Nat.cast_pos.mpr (hFNe c.1 c.2).card_pos) _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
    field_simp [hPos.ne']
  refine Finset.sum_congr rfl fun g _ => ?_
  have hSumW : ∀ fb cs vl vd th,
      (∑ ω : Fin (mFull + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} (m₁ * R_rej),
        if E g cs vl vd th then
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) *
          pathWeight (seqRejGivenKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej)
            pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0
            (seqGridStream ⟨g, fb, cs, vl, vd, th, ω⟩) cs vl vd th)
            (initSeqRejState st₀) mFull ω
        else 0) =
      (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
        (if E g cs vl vd th then
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
        else 0) := fun fb cs vl vd th => by
    by_cases hE : E g cs vl vd th
    · simp_rw [ite_eq_left_iff.mpr fun h => absurd hE h]
      have hStream : ∀ (ω : Fin (mFull + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} (m₁ * R_rej)),
          seqGridStream ⟨g, fb, cs, vl, vd, th, ω⟩ =
          fun c => streamOf (L_lo c + L_mid c) (m₁ * R_rej) (g c) (fb c) := fun _ => rfl
      simp_rw [hStream]
      rw [← Finset.mul_sum, sum_pathWeight_eq_one, mul_one]; ring
    · simp_rw [ite_eq_right_iff.mpr fun h => absurd h hE, Finset.sum_const_zero, mul_zero]
  simp_rw [hSumW]
  have hPull : ∀ fb : (c : {c : C // c ∈ A_win}) →
      (Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
      (∑ cs, ∑ vl, ∑ vd, ∑ th,
        (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
          (if E g cs vl vd th then
            (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
            (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
            (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
            (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
            (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
          else 0)) =
      (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
        (∑ cs, ∑ vl, ∑ vd, ∑ th,
          if E g cs vl vd th then
            (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
            (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
            (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
            (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
            (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
          else 0) := fun _ => by
    simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun fb _ => hPull fb, ← Finset.sum_mul, hFb1, one_mul]

/-- **EXACT ZERO-TV `ω_seq` MARGINAL OF `seqGridProbSpace` (`seqGridProbSpace_seq_marginal_eq`)**:
    Pushing `seqGridProbSpace` forward along `s ↦ s.ω_seq` yields
    `markovPathSpace (seqRejKernel ...) (initSeqRejState st₀) mFull` **IDENTICALLY**! -/
theorem seqGridProbSpace_seq_marginal_eq {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (hmLe : m₁ ≤ mFull) (A_win : Finset C)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    (E : (Fin (mFull + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} (m₁ * R_rej)) → Prop) :
    (seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).probOf
        (fun s => E s.ω_seq) =
    (markovPathSpace (seqRejKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej))
        (initSeqRejState st₀) mFull).probOf E := by
  -- Step A: For any fixed stream `S` and trajectory `ω`, averaging over `(cSeq, virtLo, virtDel, thinHi)`
  -- yields `pathWeight (seqRejGivenStreamKernel S)`!
  have hAvgCoins : ∀ (S : (c : {c : C // c ∈ A_win}) →
        Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})
      (ω : Fin (mFull + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} (m₁ * R_rej)),
      (∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
        ∑ vl : Fin m₁ → L_idx → Bool, ∑ vd : Fin m₁ → L_idx → Bool, ∑ th : Fin m₁ → (Fin n × Fin n) → Bool,
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) *
          pathWeight (seqRejGivenKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej)
            pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 S cs vl vd th)
            (initSeqRejState st₀) mFull ω) =
      pathWeight (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej) S)
        (initSeqRejState st₀) mFull ω := by
    intro S ω
    -- Split `∏ k : Fin mFull` into `k < m₁` (`Fin m₁`) and `k ≥ m₁` (`Fin (mFull - m₁)`)!
    have hSplitPW : ∀ (K : MarkovKernel (SeqRejState n L_idx {c : C // c ∈ A_win} (m₁ * R_rej))),
        pathWeight K (initSeqRejState st₀) mFull ω =
          ((if ω 0 = initSeqRejState st₀ then (1 : ℝ) else 0) * suffixProd K ω m₁ hmLe) *
            ∏ t : Fin m₁, K.trans t.1
              (ω ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩)
              (ω ⟨t.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le t.2 hmLe)⟩) := by
      intro K
      unfold pathWeight suffixProd
      have hAdd : m₁ + (mFull - m₁) = mFull := Nat.add_sub_of_le hmLe
      let e : Fin m₁ ⊕ Fin (mFull - m₁) ≃ Fin mFull :=
        finSumFinEquiv.trans (finCongr hAdd)
      rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
      have hL : (∏ t : Fin m₁, K.trans (e (Sum.inl t)).1 (ω (e (Sum.inl t)).castSucc) (ω (e (Sum.inl t)).succ)) =
          ∏ t : Fin m₁, K.trans t.1
            (ω ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩)
            (ω ⟨t.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le t.2 hmLe)⟩) :=
        Finset.prod_congr rfl fun t _ => by rfl
      have hR : (∏ t : Fin (mFull - m₁), K.trans (e (Sum.inr t)).1 (ω (e (Sum.inr t)).castSucc) (ω (e (Sum.inr t)).succ)) =
          ∏ t : Fin (mFull - m₁), K.trans (m₁ + t.1) (ω ⟨m₁ + t.1, by omega⟩) (ω ⟨m₁ + t.1 + 1, by omega⟩) :=
        Finset.prod_congr rfl fun t _ => by rfl
      rw [hL, hR]; ring
    have hTailSame : ∀ cs vl vd th,
        suffixProd (seqRejGivenKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej)
            pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 S cs vl vd th) ω m₁ hmLe =
        suffixProd (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej) S) ω m₁ hmLe :=
      fun _ _ _ _ => Finset.prod_congr rfl fun t _ => by
        have hNot : ¬ (m₁ + t.1 < m₁) := by omega
        dsimp only [seqRejGivenKernel, seqRejGivenStreamKernel]; simp only [hNot, ↓reduceDIte]
    simp_rw [hSplitPW, hTailSame]
    set C0 : ℝ := (if ω 0 = initSeqRejState st₀ then (1 : ℝ) else 0) *
      suffixProd (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej) S) ω m₁ hmLe
    have hPullC0 : ∀ cs vl vd th,
        (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
        (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
        (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
        (∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) *
        (C0 * ∏ t : Fin m₁,
          (seqRejGivenKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej)
            pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 S cs vl vd th).trans t.1
            (ω ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩)
            (ω ⟨t.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le t.2 hmLe)⟩)) =
        C0 * ∏ t : Fin m₁,
          spec.pCell (k₀ + t.1) (cs t).1 *
            (bernWeight (pVirtLo t) (vl t) *
              (bernWeight (pVirtDel t) (vd t) *
                (bernWeight (pThinHi t) (th t) *
                  (seqRejGivenKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej)
                    pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 S cs vl vd th).trans t.1
                    (ω ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩)
                    (ω ⟨t.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le t.2 hmLe)⟩)))) := fun cs vl vd th => by
      simp only [Finset.prod_mul_distrib]; ring
    simp_rw [hPullC0, ← Finset.mul_sum]
    congr 1
    -- Factor each of `th`, `vd`, `vl`, `cs` across `∏ t : Fin m₁` via `Fintype.prod_sum`!
    let stepF : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)} →
        (L_idx → Bool) → (L_idx → Bool) → ((Fin n × Fin n) → Bool) → ℝ :=
      fun t c vL vD tH =>
        let aug := ω ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩
        let next := ω ⟨t.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le t.2 hmLe)⟩
        if aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
            (∀ c' ∈ spec.A_cur (k₀ + t.1), (aug.st.openSet ∩ spec.cellPts c').card ≠ 0) then
          seqRejDrawTransGiven spec st₀ A_win (m₁ * R_rej) ⟨c.1, hAWin t c.2⟩
            (S ⟨c.1, hAWin t c.2⟩) aug.st R_rej aug.ptr aug.anyExhaust
            (coinStepWeightGiven spec (k₀ + t.1) aug.st (pVirtLo t) (pVirtDel t) (pThinHi t) vL vD tH) next
        else
          if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
            fullThreeBandTrans spec (k₀ + t.1) aug.st next.st else 0
    have hEqF : ∀ cs vl vd th (t : Fin m₁),
        (seqRejGivenKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej)
          pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 S cs vl vd th).trans t.1
          (ω ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩)
          (ω ⟨t.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le t.2 hmLe)⟩) =
        stepF t (cs t) (vl t) (vd t) (th t) := fun cs vl vd th t => by
      dsimp only [seqRejGivenKernel, stepF]; simp only [t.2, ↓reduceDIte]
    simp_rw [hEqF]
    have hS4 : ∀ (cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)})
        (vl vd : Fin m₁ → L_idx → Bool),
        (∑ th : Fin m₁ → (Fin n × Fin n) → Bool,
          ∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1 *
            (bernWeight (pVirtLo t) (vl t) *
              (bernWeight (pVirtDel t) (vd t) *
                (bernWeight (pThinHi t) (th t) * stepF t (cs t) (vl t) (vd t) (th t))))) =
        ∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1 *
          (bernWeight (pVirtLo t) (vl t) *
            (bernWeight (pVirtDel t) (vd t) *
              ∑ tH : (Fin n × Fin n) → Bool, bernWeight (pThinHi t) tH * stepF t (cs t) (vl t) (vd t) tH)) :=
      fun cs vl vd => by
        rw [← Fintype.prod_sum (fun t tH => spec.pCell (k₀ + t.1) (cs t).1 *
          (bernWeight (pVirtLo t) (vl t) *
            (bernWeight (pVirtDel t) (vd t) *
              (bernWeight (pThinHi t) tH * stepF t (cs t) (vl t) (vd t) tH))))]
        exact Finset.prod_congr rfl fun t _ => by simp_rw [← Finset.mul_sum]
    have hS3 : ∀ (cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)})
        (vl : Fin m₁ → L_idx → Bool),
        (∑ vd : Fin m₁ → L_idx → Bool,
          ∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1 *
            (bernWeight (pVirtLo t) (vl t) *
              (bernWeight (pVirtDel t) (vd t) *
                ∑ tH : (Fin n × Fin n) → Bool, bernWeight (pThinHi t) tH * stepF t (cs t) (vl t) (vd t) tH))) =
        ∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1 *
          (bernWeight (pVirtLo t) (vl t) *
            ∑ vD : L_idx → Bool, bernWeight (pVirtDel t) vD *
              ∑ tH : (Fin n × Fin n) → Bool, bernWeight (pThinHi t) tH * stepF t (cs t) (vl t) vD tH) :=
      fun cs vl => by
        rw [← Fintype.prod_sum (fun t vD => spec.pCell (k₀ + t.1) (cs t).1 *
          (bernWeight (pVirtLo t) (vl t) *
            (bernWeight (pVirtDel t) vD *
              ∑ tH : (Fin n × Fin n) → Bool, bernWeight (pThinHi t) tH * stepF t (cs t) (vl t) vD tH)))]
        exact Finset.prod_congr rfl fun t _ => by simp_rw [← Finset.mul_sum]
    have hS2 : ∀ (cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}),
        (∑ vl : Fin m₁ → L_idx → Bool,
          ∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1 *
            (bernWeight (pVirtLo t) (vl t) *
              ∑ vD : L_idx → Bool, bernWeight (pVirtDel t) vD *
                ∑ tH : (Fin n × Fin n) → Bool, bernWeight (pThinHi t) tH * stepF t (cs t) (vl t) vD tH)) =
        ∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1 *
          ∑ vL : L_idx → Bool, bernWeight (pVirtLo t) vL *
            ∑ vD : L_idx → Bool, bernWeight (pVirtDel t) vD *
              ∑ tH : (Fin n × Fin n) → Bool, bernWeight (pThinHi t) tH * stepF t (cs t) vL vD tH :=
      fun cs => by
        rw [← Fintype.prod_sum (fun t vL => spec.pCell (k₀ + t.1) (cs t).1 *
          (bernWeight (pVirtLo t) vL *
            ∑ vD : L_idx → Bool, bernWeight (pVirtDel t) vD *
              ∑ tH : (Fin n × Fin n) → Bool, bernWeight (pThinHi t) tH * stepF t (cs t) vL vD tH))]
        exact Finset.prod_congr rfl fun t _ => by simp_rw [← Finset.mul_sum]
    simp_rw [hS4, hS3, hS2]
    rw [← Fintype.prod_sum (fun (t : Fin m₁) (c : {c : C // c ∈ spec.A_cur (k₀ + t.1)}) =>
      spec.pCell (k₀ + t.1) c.1 *
        ∑ vL : L_idx → Bool, bernWeight (pVirtLo t) vL *
          ∑ vD : L_idx → Bool, bernWeight (pVirtDel t) vD *
            ∑ tH : (Fin n × Fin n) → Bool, bernWeight (pThinHi t) tH * stepF t c vL vD tH)]
    refine Finset.prod_congr rfl fun t _ => ?_
    dsimp only [seqRejGivenStreamKernel]
    simp only [t.2, ↓reduceDIte]
    set aug := ω ⟨t.1, Nat.lt_succ_of_lt (lt_of_lt_of_le t.2 hmLe)⟩
    set next := ω ⟨t.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le t.2 hmLe)⟩
    by_cases hG : aug.st.aborted = false ∧ aug.st.openSet ⊆ st₀.openSet ∧
        (∀ c' ∈ spec.A_cur (k₀ + t.1), (aug.st.openSet ∩ spec.cellPts c').card ≠ 0)
    · rw [ite_eq_left_iff.mpr fun h => absurd hG h]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      have hStepUnf : ∀ vL vD tH, stepF t c vL vD tH =
          seqRejDrawTransGiven spec st₀ A_win (m₁ * R_rej) ⟨c.1, hAWin t c.2⟩
            (S ⟨c.1, hAWin t c.2⟩) aug.st R_rej aug.ptr aug.anyExhaust
            (coinStepWeightGiven spec (k₀ + t.1) aug.st (pVirtLo t) (pVirtDel t) (pThinHi t) vL vD tH) next :=
        fun _ _ _ => ite_eq_left_iff.mpr fun h => absurd hG h
      simp_rw [hStepUnf]
      unfold seqRejDrawTransGiven
      rcases seqPick spec st₀ A_win (m₁ * R_rej) ⟨c.1, hAWin t c.2⟩ (S ⟨c.1, hAWin t c.2⟩)
          (aug.st.openSet ∩ spec.cellPts c.1) R_rej aug.ptr aug.anyExhaust with ⟨opt, ptr_out, ex_out⟩
      cases opt with
      | some w =>
        dsimp only
        by_cases hEq : next.ptr = ptr_out ∧ next.anyExhaust = ex_out
        · simp_rw [ite_eq_left_iff.mpr fun h => absurd hEq h]
          exact sum_coins_coinStepWeightGiven_eq spec (k₀ + t.1) aug.st (pVirtLo t) (pVirtDel t) (pThinHi t) w next.st
        · simp_rw [ite_eq_right_iff.mpr fun h => absurd h hEq]; simp
      | none =>
        dsimp only
        by_cases hEq : next.ptr = ptr_out ∧ next.anyExhaust = ex_out
        · simp_rw [ite_eq_left_iff.mpr fun h => absurd hEq h]
          have hT : ∀ vL vD, (∑ tH : (Fin n × Fin n) → Bool, bernWeight (pThinHi t) tH *
              ((1 / ((aug.st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
                ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c.1,
                  coinStepWeightGiven spec (k₀ + t.1) aug.st (pVirtLo t) (pVirtDel t) (pThinHi t) vL vD tH fb next.st)) =
              (1 / ((aug.st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
                ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c.1,
                  ∑ tH : (Fin n × Fin n) → Bool, bernWeight (pThinHi t) tH *
                    coinStepWeightGiven spec (k₀ + t.1) aug.st (pVirtLo t) (pVirtDel t) (pThinHi t) vL vD tH fb next.st :=
            fun vL vD => by
              have h1 : ∀ tH, bernWeight (pThinHi t) tH *
                  ((1 / ((aug.st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
                    ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c.1,
                      coinStepWeightGiven spec (k₀ + t.1) aug.st (pVirtLo t) (pVirtDel t) (pThinHi t) vL vD tH fb next.st) =
                  (1 / ((aug.st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
                    ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c.1, bernWeight (pThinHi t) tH *
                      coinStepWeightGiven spec (k₀ + t.1) aug.st (pVirtLo t) (pVirtDel t) (pThinHi t) vL vD tH fb next.st :=
                fun tH => by rw [← mul_assoc, mul_comm (bernWeight (pThinHi t) tH), mul_assoc, Finset.mul_sum]
              rw [Finset.sum_congr rfl fun tH _ => h1 tH, ← Finset.mul_sum]; congr 1; exact Finset.sum_comm
          have hD : ∀ vL, (∑ vD : L_idx → Bool, bernWeight (pVirtDel t) vD *
              ((1 / ((aug.st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
                ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c.1,
                  ∑ tH : (Fin n × Fin n) → Bool, bernWeight (pThinHi t) tH *
                    coinStepWeightGiven spec (k₀ + t.1) aug.st (pVirtLo t) (pVirtDel t) (pThinHi t) vL vD tH fb next.st)) =
              (1 / ((aug.st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
                ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c.1,
                  ∑ vD : L_idx → Bool, bernWeight (pVirtDel t) vD *
                    ∑ tH : (Fin n × Fin n) → Bool, bernWeight (pThinHi t) tH *
                      coinStepWeightGiven spec (k₀ + t.1) aug.st (pVirtLo t) (pVirtDel t) (pThinHi t) vL vD tH fb next.st :=
            fun vL => by
              have h1 : ∀ vD, bernWeight (pVirtDel t) vD *
                  ((1 / ((aug.st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
                    ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c.1,
                      ∑ tH : (Fin n × Fin n) → Bool, bernWeight (pThinHi t) tH *
                        coinStepWeightGiven spec (k₀ + t.1) aug.st (pVirtLo t) (pVirtDel t) (pThinHi t) vL vD tH fb next.st) =
                  (1 / ((aug.st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
                    ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c.1, bernWeight (pVirtDel t) vD *
                      ∑ tH : (Fin n × Fin n) → Bool, bernWeight (pThinHi t) tH *
                        coinStepWeightGiven spec (k₀ + t.1) aug.st (pVirtLo t) (pVirtDel t) (pThinHi t) vL vD tH fb next.st :=
                fun vD => by rw [← mul_assoc, mul_comm (bernWeight (pVirtDel t) vD), mul_assoc, Finset.mul_sum]
              rw [Finset.sum_congr rfl fun vD _ => h1 vD, ← Finset.mul_sum]; congr 1; exact Finset.sum_comm
          simp_rw [hT, hD]
          have hL1 : ∀ vL, bernWeight (pVirtLo t) vL *
              ((1 / ((aug.st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
                ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c.1,
                  ∑ vD : L_idx → Bool, bernWeight (pVirtDel t) vD *
                    ∑ tH : (Fin n × Fin n) → Bool, bernWeight (pThinHi t) tH *
                      coinStepWeightGiven spec (k₀ + t.1) aug.st (pVirtLo t) (pVirtDel t) (pThinHi t) vL vD tH fb next.st) =
              (1 / ((aug.st.openSet ∩ spec.cellPts c.1).card : ℝ)) *
                ∑ fb ∈ aug.st.openSet ∩ spec.cellPts c.1, bernWeight (pVirtLo t) vL *
                  ∑ vD : L_idx → Bool, bernWeight (pVirtDel t) vD *
                    ∑ tH : (Fin n × Fin n) → Bool, bernWeight (pThinHi t) tH *
                      coinStepWeightGiven spec (k₀ + t.1) aug.st (pVirtLo t) (pVirtDel t) (pThinHi t) vL vD tH fb next.st :=
            fun vL => by rw [← mul_assoc, mul_comm (bernWeight (pVirtLo t) vL), mul_assoc, Finset.mul_sum]
          rw [Finset.sum_congr rfl fun vL _ => hL1 vL, ← Finset.mul_sum]
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun fb _ =>
            sum_coins_coinStepWeightGiven_eq spec (k₀ + t.1) aug.st (pVirtLo t) (pVirtDel t) (pThinHi t) fb next.st
        · simp_rw [ite_eq_right_iff.mpr fun h => absurd h hEq]; simp
    · rw [ite_eq_right_iff.mpr fun h => absurd h hG]
      set rhs : ℝ := if next.ptr = aug.ptr ∧ next.anyExhaust = aug.anyExhaust then
        fullThreeBandTrans spec (k₀ + t.1) aug.st next.st else 0
      have hStepUnf : ∀ c vL vD tH, stepF t c vL vD tH = rhs :=
        fun _ _ _ _ => ite_eq_right_iff.mpr fun h => absurd h hG
      simp_rw [hStepUnf, ← Finset.sum_mul, sum_bernWeight, one_mul]
      rw [Finset.sum_coe_sort (spec.A_cur (k₀ + t.1)) (fun c => spec.pCell (k₀ + t.1) c), spec.hpSum, one_mul]
  -- Step B + Step C: Expand `probOf`, pull `∑ ω` outside, apply `hAvgCoins`, `bernGrid_streamOf_marginal_eq_unif`,
  -- and `unrevAvg_pathWeight_eq`!
  unfold FinProbSpace.probOf seqGridProbSpace markovPathSpace; dsimp only
  rw [sum_SeqGridSample]
  -- Move `∑ ω` to the outermost sum!
  have hMoveW : ∀ (F : ((c : {c : C // c ∈ A_win}) →
        ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool)) →
        ((c : {c : C // c ∈ A_win}) →
          (Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})) →
        ((t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)}) →
        (Fin m₁ → L_idx → Bool) → (Fin m₁ → L_idx → Bool) → (Fin m₁ → (Fin n × Fin n) → Bool) →
        (Fin (mFull + 1) → SeqRejState n L_idx {c : C // c ∈ A_win} (m₁ * R_rej)) → ℝ),
      (∑ g, ∑ fb, ∑ cs, ∑ vl, ∑ vd, ∑ th, ∑ ω, F g fb cs vl vd th ω) =
      ∑ ω, ∑ g, ∑ fb, ∑ cs, ∑ vl, ∑ vd, ∑ th, F g fb cs vl vd th ω := by
    intro F
    have h1 : ∀ g fb cs vl vd, (∑ th, ∑ ω, F g fb cs vl vd th ω) = ∑ ω, ∑ th, F g fb cs vl vd th ω :=
      fun _ _ _ _ _ => Finset.sum_comm
    have h2 : ∀ g fb cs vl, (∑ vd, ∑ ω, ∑ th, F g fb cs vl vd th ω) = ∑ ω, ∑ vd, ∑ th, F g fb cs vl vd th ω :=
      fun _ _ _ _ => Finset.sum_comm
    have h3 : ∀ g fb cs, (∑ vl, ∑ ω, ∑ vd, ∑ th, F g fb cs vl vd th ω) = ∑ ω, ∑ vl, ∑ vd, ∑ th, F g fb cs vl vd th ω :=
      fun _ _ _ => Finset.sum_comm
    have h4 : ∀ g fb, (∑ cs, ∑ ω, ∑ vl, ∑ vd, ∑ th, F g fb cs vl vd th ω) =
        ∑ ω, ∑ cs, ∑ vl, ∑ vd, ∑ th, F g fb cs vl vd th ω := fun _ _ => Finset.sum_comm
    have h5 : ∀ g, (∑ fb, ∑ ω, ∑ cs, ∑ vl, ∑ vd, ∑ th, F g fb cs vl vd th ω) =
        ∑ ω, ∑ fb, ∑ cs, ∑ vl, ∑ vd, ∑ th, F g fb cs vl vd th ω := fun _ => Finset.sum_comm
    simp_rw [h1, h2, h3, h4, h5]
    exact Finset.sum_comm
  rw [hMoveW]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hE : E ω
  · simp_rw [ite_eq_left_iff.mpr fun h => absurd hE h]
    -- Apply Step A (`hAvgCoins`) for every `(g, fb)`!
    have hAfterA : ∀ g fb,
        (∑ cs, ∑ vl, ∑ vd, ∑ th,
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) *
          pathWeight (seqRejGivenKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej)
            pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0
            (seqGridStream ⟨g, fb, cs, vl, vd, th, ω⟩) cs vl vd th)
            (initSeqRejState st₀) mFull ω) =
        (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
        (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
        pathWeight (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej)
          (fun c => streamOf (L_lo c + L_mid c) (m₁ * R_rej) (g c) (fb c)))
          (initSeqRejState st₀) mFull ω := by
      intro g fb
      have hAssoc : ∀ cs vl vd th,
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) *
          pathWeight (seqRejGivenKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej)
            pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0
            (seqGridStream ⟨g, fb, cs, vl, vd, th, ω⟩) cs vl vd th)
            (initSeqRejState st₀) mFull ω =
          ((∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
            (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej))))) *
          ((∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
            (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
            (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
            (∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) *
            pathWeight (seqRejGivenKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej)
              pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0
              (fun c => streamOf (L_lo c + L_mid c) (m₁ * R_rej) (g c) (fb c)) cs vl vd th)
              (initSeqRejState st₀) mFull ω) := fun cs vl vd th => by
        have hSt : seqGridStream ⟨g, fb, cs, vl, vd, th, ω⟩ =
            fun c => streamOf (L_lo c + L_mid c) (m₁ * R_rej) (g c) (fb c) := rfl
        rw [hSt]; ring
      simp_rw [hAssoc, ← Finset.mul_sum]
      rw [hAvgCoins]
    simp_rw [hAfterA]
    -- Step B: Push `(g, fb)` forward to uniform `S` via `bernGrid_streamOf_marginal_eq_unif`!
    let Phi : ((c : {c : C // c ∈ A_win}) →
        Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) → ℝ :=
      fun S => pathWeight (seqRejGivenStreamKernel spec st₀ R_rej k₀ m₁ A_win hAWin (m₁ * R_rej) S)
        (initSeqRejState st₀) mFull ω
    have hPush :
        (∑ g : (c : {c : C // c ∈ A_win}) →
            ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool),
          ∑ fb : (c : {c : C // c ∈ A_win}) →
            (Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
            (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
            (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
            Phi (fun c => streamOf (L_lo c + L_mid c) (m₁ * R_rej) (g c) (fb c))) =
        (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
          ∑ S, Phi S := by
      have hPart :
          ∀ (g : (c : {c : C // c ∈ A_win}) →
              ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool))
            (fb : (c : {c : C // c ∈ A_win}) →
              (Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})),
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ c : {c : C // c ∈ A_win}, (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))) *
          Phi (fun c => streamOf (L_lo c + L_mid c) (m₁ * R_rej) (g c) (fb c)) =
          ∑ S : (c : {c : C // c ∈ A_win}) →
              Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
            (∏ c : {c : C // c ∈ A_win},
              if streamOf (L_lo c + L_mid c) (m₁ * R_rej) (g c) (fb c) = S c then
                bernWeight (fun _ => p_c c) (g c) *
                  (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))
              else 0) * Phi S := fun g fb => by
        rw [Finset.sum_eq_single (fun c => streamOf (L_lo c + L_mid c) (m₁ * R_rej) (g c) (fb c))]
        · simp only [↓reduceIte, Finset.prod_mul_distrib]
        · intro S _ hne
          have hEx : ∃ c, streamOf (L_lo c + L_mid c) (m₁ * R_rej) (g c) (fb c) ≠ S c := by
            by_contra hAll; push Not at hAll; exact hne (funext fun c => (hAll c).symm)
          rcases hEx with ⟨c, hcNe⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right_iff.mpr fun h => (hcNe h).elim), zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hPart]
      have hSw1 :
          ∀ (g : (c : {c : C // c ∈ A_win}) →
              ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool)),
          (∑ fb : (c : {c : C // c ∈ A_win}) →
              (Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
            ∑ S : (c : {c : C // c ∈ A_win}) →
              Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
            (∏ c : {c : C // c ∈ A_win},
              if streamOf (L_lo c + L_mid c) (m₁ * R_rej) (g c) (fb c) = S c then
                bernWeight (fun _ => p_c c) (g c) *
                  (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))
              else 0) * Phi S) =
          ∑ S : (c : {c : C // c ∈ A_win}) →
              Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
            (∑ fb : (c : {c : C // c ∈ A_win}) →
                (Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
              ∏ c : {c : C // c ∈ A_win},
                if streamOf (L_lo c + L_mid c) (m₁ * R_rej) (g c) (fb c) = S c then
                  bernWeight (fun _ => p_c c) (g c) *
                    (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))
                else 0) * Phi S := fun g => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun S _ => by rw [← Finset.sum_mul]
      simp_rw [hSw1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      have hFbFac :
          ∀ (g : (c : {c : C // c ∈ A_win}) →
              ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool)),
          (∑ fb : (c : {c : C // c ∈ A_win}) →
            (Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
            ∏ c : {c : C // c ∈ A_win},
              if streamOf (L_lo c + L_mid c) (m₁ * R_rej) (g c) (fb c) = S c then
                bernWeight (fun _ => p_c c) (g c) *
                  (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))
              else 0) =
          ∏ c : {c : C // c ∈ A_win},
            ∑ fbc : Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
              if streamOf (L_lo c + L_mid c) (m₁ * R_rej) (g c) fbc = S c then
                bernWeight (fun _ => p_c c) (g c) *
                  (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))
              else 0 := fun g =>
        (Fintype.prod_sum (fun c fbc =>
          if streamOf (L_lo c + L_mid c) (m₁ * R_rej) (g c) fbc = S c then
            bernWeight (fun _ => p_c c) (g c) *
              (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))
          else 0)).symm
      simp_rw [hFbFac]
      trans (∏ c : {c : C // c ∈ A_win},
        ∑ gc : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool,
          ∑ fbc : Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
            if streamOf (L_lo c + L_mid c) (m₁ * R_rej) gc fbc = S c then
              bernWeight (fun _ => p_c c) gc *
                (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))
            else 0)
      · exact (Fintype.prod_sum (fun (c : {c : C // c ∈ A_win})
          (gc : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool) =>
          ∑ fbc : Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
            if streamOf (L_lo c + L_mid c) (m₁ * R_rej) gc fbc = S c then
              bernWeight (fun _ => p_c c) gc *
                (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ^ (m₁ * R_rej)))
            else 0)).symm
      refine Finset.prod_congr rfl fun c _ => ?_
      have hFPos : 0 < Fintype.card {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} := by
        rw [Fintype.card_coe]; exact (hFNe c.1 c.2).card_pos
      have hUnif := bernGrid_streamOf_marginal_eq_unif hFPos (L_lo c + L_mid c) (m₁ * R_rej) (hpc0 c) (hpc1 c) (S c)
      rw [Fintype.card_coe] at hUnif
      exact hUnif
    rw [hPush]
    -- Step C: Apply `unrevAvg_pathWeight_eq`!
    let S_dummy : (c : {c : C // c ∈ A_win}) →
        Fin (m₁ * R_rej) → {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} :=
      fun c _ => ⟨(hFNe c.1 c.2).choose, (hFNe c.1 c.2).choose_spec⟩
    rw [← unrevAvg_zero spec st₀ A_win (m₁ * R_rej) S_dummy Phi]
    exact unrevAvg_pathWeight_eq spec st₀ R_rej k₀ m₁ mFull hmLe A_win hAWin hFNe (m₁ * R_rej) le_rfl S_dummy ω
  · simp_rw [ite_eq_right_iff.mpr fun h => absurd h hE, Finset.sum_const_zero]

/-- **EXACT ZERO-TV GLUED-TRAJECTORY MARGINAL COROLLARY (`seqGridProbSpace_glue_marginal_eq_condPrefix`)**:
    Gluing `pref₀` with `(s.ω_seq i).st` under `seqGridProbSpace` reproduces `condPrefixProbSpace`
    of `fullThreeBandKernel spec` **IDENTICALLY**! -/
theorem seqGridProbSpace_glue_marginal_eq_condPrefix {n : ℕ} {C L_idx : Type*}
    [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (N R_rej m₁ : ℕ) (k₀ : Fin (N + 1)) (hmLe : m₁ ≤ N - k₀.1)
    (A_win : Finset C) (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀.1 + t.1) ⊆ A_win)
    (pref₀ : Fin (k₀.1 + 1) → FullProcessState n L_idx)
    (hFNe : ∀ c ∈ A_win, ((pref₀ (Fin.last k₀.1)).openSet ∩ spec.cellPts c).Nonempty)
    (hPos : 0 < prefixFiberProb
      (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N) k₀ pref₀)
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    (E : (Fin (N + 1) → FullProcessState n L_idx) → Prop) :
    (seqGridProbSpace spec (pref₀ (Fin.last k₀.1)) R_rej k₀.1 m₁ (N - k₀.1) A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).probOf
        (fun s => E (gluePrefixSuffix k₀ pref₀ (fun i => (s.ω_seq i).st))) =
    (condPrefixProbSpace
      (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N) k₀ pref₀ hPos).probOf E := by
  rw [seqGridProbSpace_seq_marginal_eq spec (pref₀ (Fin.last k₀.1)) R_rej k₀.1 m₁ (N - k₀.1) hmLe A_win hAWin
      hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
      (fun ω_seq => E (gluePrefixSuffix k₀ pref₀ (fun i => (ω_seq i).st)))]
  exact seqRejPathSpace_glue_marginal_eq_condPrefix spec R_rej k₀ m₁ A_win hAWin (m₁ * R_rej) pref₀ hPos E

/-! ### 5. Exact Independent Bernoulli Marginals (`π_hi`, `π_lo`) -/

/-- Upper independent Bernoulli index type: `X_hi` sites ⊕ step-indexed `virtHi` ⊕ site `thinHi`
    (cardinality `≤ 2 n² + m₁ |L_idx|`, completely independent of `L_lo, L_mid`!). -/
abbrev SeqGridHiIdx {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (m₁ : ℕ) (A_win : Finset C) : Type _ :=
  ((c : {c : C // c ∈ A_win}) × {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) ⊕
    ((Fin m₁ × L_idx) ⊕ (Fin n × Fin n))

/-- Lower+loss independent Bernoulli index type: `X_lo` ⊕ `X_mid` ⊕ `virtLo` ⊕ `virtDel` ⊕ `thinHi`! -/
abbrev SeqGridLoIdx {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (m₁ : ℕ) (A_win : Finset C) : Type _ :=
  (((c : {c : C // c ∈ A_win}) × {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}) ⊕
   ((c : {c : C // c ∈ A_win}) × {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1})) ⊕
  (((Fin m₁ × L_idx) ⊕ (Fin m₁ × L_idx)) ⊕ (Fin n × Fin n))

/-- Upper Bernoulli projection `π_hi` (`X_hi`, step-indexed `virtLo || virtDel`, block-OR `thinHi`). -/
def seqGridPiHi {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) :
    SeqGridHiIdx spec st₀ m₁ A_win → Bool
  | Sum.inl ⟨c, x⟩ => decide (∃ t : Fin (L_lo c + L_mid c), s.grid c (x, t) = true)
  | Sum.inr (Sum.inl ⟨t, l⟩) => s.virtLo t l || s.virtDel t l
  | Sum.inr (Sum.inr v) => decide (∃ t : Fin m₁, s.thinHi t v = true)

/-- Lower+loss Bernoulli projection `π_lo` (5 mutually independent blocks: `X_lo`, `X_mid`,
    step-indexed `virtLo`, step-indexed `virtDel`, block-OR `thinHi`). -/
def seqGridPiLo {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) :
    SeqGridLoIdx spec st₀ m₁ A_win → Bool
  | Sum.inl (Sum.inl ⟨c, x⟩) => decide (∃ t : Fin (L_lo c), s.grid c (x, Fin.castAdd (L_mid c) t) = true)
  | Sum.inl (Sum.inr ⟨c, x⟩) => decide (∃ t : Fin (L_mid c), s.grid c (x, Fin.natAdd (L_lo c) t) = true)
  | Sum.inr (Sum.inl (Sum.inl ⟨t, l⟩)) => s.virtLo t l
  | Sum.inr (Sum.inl (Sum.inr ⟨t, l⟩)) => s.virtDel t l
  | Sum.inr (Sum.inr v) => decide (∃ t : Fin m₁, s.thinHi t v = true)

/-- Upper marginal probabilities `p_hi` on `SeqGridHiIdx`. -/
noncomputable def seqGridProbHi {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {m₁ : ℕ} {A_win : Finset C}
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ) :
    SeqGridHiIdx spec st₀ m₁ A_win → ℝ
  | Sum.inl ⟨c, _⟩ => 1 - (1 - p_c c) ^ (L_lo c + L_mid c)
  | Sum.inr (Sum.inl ⟨t, l⟩) => 1 - (1 - pVirtLo t l) * (1 - pVirtDel t l)
  | Sum.inr (Sum.inr v) => 1 - ∏ t : Fin m₁, (1 - pThinHi t v)

/-- Lower+loss marginal probabilities `p_lo` on `SeqGridLoIdx`. -/
noncomputable def seqGridProbLo {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {m₁ : ℕ} {A_win : Finset C}
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ) :
    SeqGridLoIdx spec st₀ m₁ A_win → ℝ
  | Sum.inl (Sum.inl ⟨c, _⟩) => 1 - (1 - p_c c) ^ (L_lo c)
  | Sum.inl (Sum.inr ⟨c, _⟩) => 1 - (1 - p_c c) ^ (L_mid c)
  | Sum.inr (Sum.inl (Sum.inl ⟨t, l⟩)) => pVirtLo t l
  | Sum.inr (Sum.inl (Sum.inr ⟨t, l⟩)) => pVirtDel t l
  | Sum.inr (Sum.inr v) => 1 - ∏ t : Fin m₁, (1 - pThinHi t v)

private lemma prod_one_sub_bounds {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) :
    0 ≤ 1 - ∏ i : ι, (1 - f i) ∧ 1 - ∏ i : ι, (1 - f i) ≤ 1 := by
  have hP : 0 ≤ ∏ i : ι, (1 - f i) ∧ ∏ i : ι, (1 - f i) ≤ 1 :=
    Finset.prod_induction (fun i : ι => 1 - f i) (fun x => 0 ≤ x ∧ x ≤ 1)
      (fun a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ =>
        ⟨mul_nonneg ha0 hb0, le_trans (mul_le_mul_of_nonneg_right ha1 hb0) (by linarith)⟩)
      ⟨zero_le_one, le_rfl⟩
      (fun i _ => ⟨sub_nonneg.mpr (hf1 i), by linarith [hf0 i]⟩)
  exact ⟨sub_nonneg.mpr hP.2, sub_le_self 1 hP.1⟩

lemma seqGridProbHi_bounds {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {m₁ : ℕ} {A_win : Finset C}
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    (i : SeqGridHiIdx spec st₀ m₁ A_win) :
    0 ≤ seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi i ∧
    seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi i ≤ 1 := by
  rcases i with ⟨c, _⟩ | (⟨t, l⟩ | v)
  · unfold seqGridProbHi
    have h0 : 0 ≤ 1 - p_c c := sub_nonneg.mpr (hpc1 c)
    have h1 : 1 - p_c c ≤ 1 := by linarith [hpc0 c]
    exact ⟨sub_nonneg.mpr (pow_le_one₀ h0 h1), sub_le_self 1 (pow_nonneg h0 _)⟩
  · unfold seqGridProbHi
    have h1 : 0 ≤ 1 - pVirtLo t l := sub_nonneg.mpr (hlo1 t l)
    have h2 : 0 ≤ 1 - pVirtDel t l := sub_nonneg.mpr (hdel1 t l)
    have h3 : (1 - pVirtLo t l) * (1 - pVirtDel t l) ≤ 1 := by nlinarith [hlo0 t l, hdel0 t l]
    exact ⟨sub_nonneg.mpr h3, sub_le_self 1 (mul_nonneg h1 h2)⟩
  · exact prod_one_sub_bounds (fun t => ht0 t v) (fun t => ht1 t v)

lemma seqGridProbLo_bounds {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {m₁ : ℕ} {A_win : Finset C}
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    (i : SeqGridLoIdx spec st₀ m₁ A_win) :
    0 ≤ seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi i ∧
    seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi i ≤ 1 := by
  rcases i with (⟨c, _⟩ | ⟨c, _⟩) | ((⟨t, l⟩ | ⟨t, l⟩) | v)
  · unfold seqGridProbLo
    have h0 : 0 ≤ 1 - p_c c := sub_nonneg.mpr (hpc1 c)
    have h1 : 1 - p_c c ≤ 1 := by linarith [hpc0 c]
    exact ⟨sub_nonneg.mpr (pow_le_one₀ h0 h1), sub_le_self 1 (pow_nonneg h0 _)⟩
  · unfold seqGridProbLo
    have h0 : 0 ≤ 1 - p_c c := sub_nonneg.mpr (hpc1 c)
    have h1 : 1 - p_c c ≤ 1 := by linarith [hpc0 c]
    exact ⟨sub_nonneg.mpr (pow_le_one₀ h0 h1), sub_le_self 1 (pow_nonneg h0 _)⟩
  · exact ⟨hlo0 t l, hlo1 t l⟩
  · exact ⟨hdel0 t l, hdel1 t l⟩
  · exact prod_one_sub_bounds (fun t => ht0 t v) (fun t => ht1 t v)

/-- **EXACT INDEPENDENT UPPER BERNOULLI MARGINAL (`seqGridProbSpace_hi_marginal_eq`)**:
    `seqGridPiHi` pushes `seqGridProbSpace` forward to `bernProdSpace (seqGridProbHi ...)`
    **IDENTICALLY** (via `seqGridProbSpace_marginal_base` + `bernProdSpace_blockOr_marginal_eq`)! -/
theorem seqGridProbSpace_hi_marginal_eq {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    (E : (SeqGridHiIdx spec st₀ m₁ A_win → Bool) → Prop) :
    (seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).probOf
        (fun s => E (seqGridPiHi s)) =
    (bernProdSpace (seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi)
      (fun i => (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 i).1)
      (fun i => (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 i).2)).probOf E := by
  let piOfBase :
      ((c : {c : C // c ∈ A_win}) →
        ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool)) →
      (Fin m₁ → L_idx → Bool) → (Fin m₁ → L_idx → Bool) → (Fin m₁ → (Fin n × Fin n) → Bool) →
      (SeqGridHiIdx spec st₀ m₁ A_win → Bool) :=
    fun g vl vd th i => match i with
      | Sum.inl ⟨c, x⟩ => decide (∃ t : Fin (L_lo c + L_mid c), g c (x, t) = true)
      | Sum.inr (Sum.inl ⟨t, l⟩) => vl t l || vd t l
      | Sum.inr (Sum.inr v) => decide (∃ t : Fin m₁, th t v = true)
  have hBase := seqGridProbSpace_marginal_base spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
    p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
    (fun g _ vl vd th => E (piOfBase g vl vd th))
  have hSame : (fun s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid => E (seqGridPiHi s)) =
      (fun s => E (piOfBase s.grid s.virtLo s.virtDel s.thinHi)) := rfl
  rw [hSame, hBase]
  -- Integrate out `cSeq` (`= 1`)!
  have hCS1 : (∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
      ∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) = 1 := by
    rw [← Fintype.prod_sum (fun (t : Fin m₁) (c : {c : C // c ∈ spec.A_cur (k₀ + t.1)}) => spec.pCell (k₀ + t.1) c.1)]
    exact Finset.prod_eq_one fun t _ => by
      rw [Finset.sum_coe_sort (spec.A_cur (k₀ + t.1)) (fun c => spec.pCell (k₀ + t.1) c), spec.hpSum]
  have hDropCS :
      ∀ (g : (c : {c : C // c ∈ A_win}) →
          ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool)),
      (∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
        ∑ vl : Fin m₁ → L_idx → Bool, ∑ vd : Fin m₁ → L_idx → Bool, ∑ th : Fin m₁ → (Fin n × Fin n) → Bool,
        if E (piOfBase g vl vd th) then
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
        else 0) =
      ∑ vl, ∑ vd, ∑ th,
        if E (piOfBase g vl vd th) then
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
        else 0 := fun g => by
    have hFactor :
        ∀ (cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)})
          (vl vd : Fin m₁ → L_idx → Bool) (th : Fin m₁ → (Fin n × Fin n) → Bool),
        (if E (piOfBase g vl vd th) then
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
        else 0) =
        (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (if E (piOfBase g vl vd th) then
            (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
            (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
            (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
            (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
          else 0) := fun cs vl vd th => by by_cases h : E (piOfBase g vl vd th) <;> simp [h]; ring
    simp_rw [hFactor, ← Finset.mul_sum]
    rw [← Finset.sum_mul, hCS1, one_mul]
  simp_rw [hDropCS]
  -- Package `(g, vl, vd, th)` into a dependent block family `(i : SeqGridHiIdx) → BlockHi i → Bool`!
  let BlockHi : SeqGridHiIdx spec st₀ m₁ A_win → Type := fun i => match i with
    | Sum.inl ⟨c, _⟩ => Fin (L_lo c + L_mid c)
    | Sum.inr (Sum.inl _) => Bool
    | Sum.inr (Sum.inr _) => Fin m₁
  let _instFinHi : ∀ i, Fintype (BlockHi i) := fun i => match i with
    | Sum.inl ⟨_, _⟩ => inferInstanceAs (Fintype (Fin _))
    | Sum.inr (Sum.inl _) => inferInstanceAs (Fintype Bool)
    | Sum.inr (Sum.inr _) => inferInstanceAs (Fintype (Fin _))
  let _instDecHi : ∀ i, DecidableEq (BlockHi i) := fun i => match i with
    | Sum.inl ⟨_, _⟩ => inferInstanceAs (DecidableEq (Fin _))
    | Sum.inr (Sum.inl _) => inferInstanceAs (DecidableEq Bool)
    | Sum.inr (Sum.inr _) => inferInstanceAs (DecidableEq (Fin _))
  let pBlk : (i : SeqGridHiIdx spec st₀ m₁ A_win) → BlockHi i → ℝ := fun i => match i with
    | Sum.inl ⟨c, _⟩ => fun _ => p_c c
    | Sum.inr (Sum.inl ⟨t, l⟩) => fun b => if b then pVirtDel t l else pVirtLo t l
    | Sum.inr (Sum.inr v) => fun t => pThinHi t v
  have hpBlk0 : ∀ i j, 0 ≤ pBlk i j := fun i => match i with
    | Sum.inl ⟨c, _⟩ => fun _ => hpc0 c
    | Sum.inr (Sum.inl ⟨t, l⟩) => fun b => by cases b <;> [exact hlo0 t l; exact hdel0 t l]
    | Sum.inr (Sum.inr v) => fun t => ht0 t v
  have hpBlk1 : ∀ i j, pBlk i j ≤ 1 := fun i => match i with
    | Sum.inl ⟨c, _⟩ => fun _ => hpc1 c
    | Sum.inr (Sum.inl ⟨t, l⟩) => fun b => by cases b <;> [exact hlo1 t l; exact hdel1 t l]
    | Sum.inr (Sum.inr v) => fun t => ht1 t v
  let GType := (c : {c : C // c ∈ A_win}) →
    ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool)
  let ePack : (GType × (Fin m₁ → L_idx → Bool) × (Fin m₁ → L_idx → Bool) × (Fin m₁ → (Fin n × Fin n) → Bool)) ≃
      ((i : SeqGridHiIdx spec st₀ m₁ A_win) → BlockHi i → Bool) :=
    { toFun := fun ⟨g, vl, vd, th⟩ i => match i with
        | Sum.inl ⟨c, x⟩ => fun t => g c (x, t)
        | Sum.inr (Sum.inl ⟨t, l⟩) => fun b => if b then vd t l else vl t l
        | Sum.inr (Sum.inr v) => fun t => th t v
      invFun := fun X =>
        (fun c p => X (Sum.inl ⟨c, p.1⟩) p.2,
         fun t l => X (Sum.inr (Sum.inl ⟨t, l⟩)) false,
         fun t l => X (Sum.inr (Sum.inl ⟨t, l⟩)) true,
         fun t v => X (Sum.inr (Sum.inr v)) t)
      left_inv := fun ⟨g, vl, vd, th⟩ => by
        refine Prod.ext (funext fun c => funext fun ⟨x, t⟩ => rfl)
          (Prod.ext (funext fun t => funext fun l => rfl)
            (Prod.ext (funext fun t => funext fun l => rfl)
              (funext fun t => funext fun v => rfl)))
      right_inv := fun X => by
        funext i
        rcases i with ⟨c, x⟩ | (⟨t, l⟩ | v)
        · funext t; rfl
        · funext b; cases b <;> rfl
        · funext t; rfl }
  have hQEq : (fun i : SeqGridHiIdx spec st₀ m₁ A_win => 1 - ∏ j : BlockHi i, (1 - pBlk i j)) =
      seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi := by
    funext i
    rcases i with ⟨c, x⟩ | (⟨t, l⟩ | v)
    · dsimp only [BlockHi, pBlk, seqGridProbHi]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · dsimp only [BlockHi, pBlk, seqGridProbHi]
      rw [Fintype.prod_bool]; simp only [↓reduceIte, Bool.false_eq_true]; ring
    · rfl
  have hBlk := bernProdSpace_blockOr_marginal_eq BlockHi pBlk hpBlk0 hpBlk1 E
  have hSumEq : (∑ g, ∑ vl, ∑ vd, ∑ th,
        if E (piOfBase g vl vd th) then
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
        else 0) =
      ∑ X : (i : SeqGridHiIdx spec st₀ m₁ A_win) → BlockHi i → Bool,
        if E (fun i => decide (∃ j : BlockHi i, X i j = true)) then
          ∏ i : SeqGridHiIdx spec st₀ m₁ A_win, bernWeight (pBlk i) (X i)
        else 0 := by
    rw [← Equiv.sum_comp ePack]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun vl _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun vd _ => ?_
    refine Finset.sum_congr rfl fun th _ => ?_
    have hPi : piOfBase g vl vd th = fun i => decide (∃ j : BlockHi i, ePack (g, vl, vd, th) i j = true) := by
      funext i
      rcases i with ⟨c, x⟩ | (⟨t, l⟩ | v)
      · simp only [piOfBase, ePack, BlockHi, decide_eq_decide]; exact Iff.rfl
      · trans (decide (vl t l = true ∨ vd t l = true))
        · dsimp only [piOfBase]
          cases vl t l <;> cases vd t l <;> decide
        · rw [decide_eq_decide]
          constructor
          · rintro (h1 | h2)
            · exact ⟨(false : Bool), by simpa [ePack] using h1⟩
            · exact ⟨(true : Bool), by simpa [ePack] using h2⟩
          · rintro ⟨b, hb⟩
            cases b
            · exact Or.inl (by simpa [ePack] using hb)
            · exact Or.inr (by simpa [ePack] using hb)
      · simp only [piOfBase, ePack, BlockHi, decide_eq_decide]; exact Iff.rfl
    have hW : (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
        (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
        (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
        (∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) =
        ∏ i : SeqGridHiIdx spec st₀ m₁ A_win, bernWeight (pBlk i) (ePack (g, vl, vd, th) i) := by
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
      have hW1 : (∏ cx : (c : {c : C // c ∈ A_win}) × {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
          bernWeight (pBlk (Sum.inl cx)) (ePack (g, vl, vd, th) (Sum.inl cx))) =
          ∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c) := by
        rw [Fintype.prod_sigma]
        refine Finset.prod_congr rfl fun c _ => ?_
        unfold bernWeight; rw [Fintype.prod_prod_type]; rfl
      have hW2 : (∏ tl : Fin m₁ × L_idx,
          bernWeight (pBlk (Sum.inr (Sum.inl tl))) (ePack (g, vl, vd, th) (Sum.inr (Sum.inl tl)))) =
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) * (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) := by
        rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ => ?_
        unfold bernWeight; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l _ => ?_
        dsimp only [BlockHi, pBlk, ePack, Equiv.coe_fn_mk]
        rw [Fintype.prod_bool]; simp only [↓reduceIte, Bool.false_eq_true]; ring
      have hW3 : (∏ v : Fin n × Fin n,
          bernWeight (pBlk (Sum.inr (Sum.inr v))) (ePack (g, vl, vd, th) (Sum.inr (Sum.inr v)))) =
          ∏ t : Fin m₁, bernWeight (pThinHi t) (th t) := by
        unfold bernWeight; rw [Finset.prod_comm]; rfl
      rw [hW1, hW2, hW3]; ring
    rw [hPi, hW]
  rw [hSumEq, hBlk]
  unfold FinProbSpace.probOf bernProdSpace; dsimp only
  simp_rw [hQEq]

/-- **EXACT INDEPENDENT LOWER+LOSS BERNOULLI MARGINAL (`seqGridProbSpace_lo_marginal_eq`)**:
    `seqGridPiLo` pushes `seqGridProbSpace` forward to `bernProdSpace (seqGridProbLo ...)`
    **IDENTICALLY** (all 5 blocks `(X_lo, X_mid, virtLo, virtDel, thinHi)` mutually independent)! -/
theorem seqGridProbSpace_lo_marginal_eq {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    (p_c : {c : C // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    (E : (SeqGridLoIdx spec st₀ m₁ A_win → Bool) → Prop) :
    (seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).probOf
        (fun s => E (seqGridPiLo s)) =
    (bernProdSpace (seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi)
      (fun i => (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 i).1)
      (fun i => (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 i).2)).probOf E := by
  let piOfBase :
      ((c : {c : C // c ∈ A_win}) →
        ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool)) →
      (Fin m₁ → L_idx → Bool) → (Fin m₁ → L_idx → Bool) → (Fin m₁ → (Fin n × Fin n) → Bool) →
      (SeqGridLoIdx spec st₀ m₁ A_win → Bool) :=
    fun g vl vd th i => match i with
      | Sum.inl (Sum.inl ⟨c, x⟩) => decide (∃ t : Fin (L_lo c), g c (x, Fin.castAdd (L_mid c) t) = true)
      | Sum.inl (Sum.inr ⟨c, x⟩) => decide (∃ t : Fin (L_mid c), g c (x, Fin.natAdd (L_lo c) t) = true)
      | Sum.inr (Sum.inl (Sum.inl ⟨t, l⟩)) => vl t l
      | Sum.inr (Sum.inl (Sum.inr ⟨t, l⟩)) => vd t l
      | Sum.inr (Sum.inr v) => decide (∃ t : Fin m₁, th t v = true)
  have hBase := seqGridProbSpace_marginal_base spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
    p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
    (fun g _ vl vd th => E (piOfBase g vl vd th))
  have hSame : (fun s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid => E (seqGridPiLo s)) =
      (fun s => E (piOfBase s.grid s.virtLo s.virtDel s.thinHi)) := rfl
  rw [hSame, hBase]
  have hCS1 : (∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
      ∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) = 1 := by
    rw [← Fintype.prod_sum (fun (t : Fin m₁) (c : {c : C // c ∈ spec.A_cur (k₀ + t.1)}) => spec.pCell (k₀ + t.1) c.1)]
    exact Finset.prod_eq_one fun t _ => by
      rw [Finset.sum_coe_sort (spec.A_cur (k₀ + t.1)) (fun c => spec.pCell (k₀ + t.1) c), spec.hpSum]
  have hDropCS :
      ∀ (g : (c : {c : C // c ∈ A_win}) →
          ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool)),
      (∑ cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)},
        ∑ vl : Fin m₁ → L_idx → Bool, ∑ vd : Fin m₁ → L_idx → Bool, ∑ th : Fin m₁ → (Fin n × Fin n) → Bool,
        if E (piOfBase g vl vd th) then
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
        else 0) =
      ∑ vl, ∑ vd, ∑ th,
        if E (piOfBase g vl vd th) then
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
        else 0 := fun g => by
    have hFactor :
        ∀ (cs : (t : Fin m₁) → {c : C // c ∈ spec.A_cur (k₀ + t.1)})
          (vl vd : Fin m₁ → L_idx → Bool) (th : Fin m₁ → (Fin n × Fin n) → Bool),
        (if E (piOfBase g vl vd th) then
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
        else 0) =
        (∏ t : Fin m₁, spec.pCell (k₀ + t.1) (cs t).1) *
          (if E (piOfBase g vl vd th) then
            (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
            (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
            (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
            (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
          else 0) := fun cs vl vd th => by by_cases h : E (piOfBase g vl vd th) <;> simp [h]; ring
    simp_rw [hFactor, ← Finset.mul_sum]
    rw [← Finset.sum_mul, hCS1, one_mul]
  simp_rw [hDropCS]
  let BlockLo : SeqGridLoIdx spec st₀ m₁ A_win → Type := fun i => match i with
    | Sum.inl (Sum.inl ⟨c, _⟩) => Fin (L_lo c)
    | Sum.inl (Sum.inr ⟨c, _⟩) => Fin (L_mid c)
    | Sum.inr (Sum.inl (Sum.inl _)) => Unit
    | Sum.inr (Sum.inl (Sum.inr _)) => Unit
    | Sum.inr (Sum.inr _) => Fin m₁
  let _instFinLo : ∀ i, Fintype (BlockLo i) := fun i => match i with
    | Sum.inl (Sum.inl ⟨_, _⟩) => inferInstanceAs (Fintype (Fin _))
    | Sum.inl (Sum.inr ⟨_, _⟩) => inferInstanceAs (Fintype (Fin _))
    | Sum.inr (Sum.inl (Sum.inl _)) => inferInstanceAs (Fintype Unit)
    | Sum.inr (Sum.inl (Sum.inr _)) => inferInstanceAs (Fintype Unit)
    | Sum.inr (Sum.inr _) => inferInstanceAs (Fintype (Fin _))
  let _instDecLo : ∀ i, DecidableEq (BlockLo i) := fun i => match i with
    | Sum.inl (Sum.inl ⟨_, _⟩) => inferInstanceAs (DecidableEq (Fin _))
    | Sum.inl (Sum.inr ⟨_, _⟩) => inferInstanceAs (DecidableEq (Fin _))
    | Sum.inr (Sum.inl (Sum.inl _)) => inferInstanceAs (DecidableEq Unit)
    | Sum.inr (Sum.inl (Sum.inr _)) => inferInstanceAs (DecidableEq Unit)
    | Sum.inr (Sum.inr _) => inferInstanceAs (DecidableEq (Fin _))
  let pBlk : (i : SeqGridLoIdx spec st₀ m₁ A_win) → BlockLo i → ℝ := fun i => match i with
    | Sum.inl (Sum.inl ⟨c, _⟩) => fun _ => p_c c
    | Sum.inl (Sum.inr ⟨c, _⟩) => fun _ => p_c c
    | Sum.inr (Sum.inl (Sum.inl ⟨t, l⟩)) => fun _ => pVirtLo t l
    | Sum.inr (Sum.inl (Sum.inr ⟨t, l⟩)) => fun _ => pVirtDel t l
    | Sum.inr (Sum.inr v) => fun t => pThinHi t v
  have hpBlk0 : ∀ i j, 0 ≤ pBlk i j := fun i => match i with
    | Sum.inl (Sum.inl ⟨c, _⟩) => fun _ => hpc0 c
    | Sum.inl (Sum.inr ⟨c, _⟩) => fun _ => hpc0 c
    | Sum.inr (Sum.inl (Sum.inl ⟨t, l⟩)) => fun _ => hlo0 t l
    | Sum.inr (Sum.inl (Sum.inr ⟨t, l⟩)) => fun _ => hdel0 t l
    | Sum.inr (Sum.inr v) => fun t => ht0 t v
  have hpBlk1 : ∀ i j, pBlk i j ≤ 1 := fun i => match i with
    | Sum.inl (Sum.inl ⟨c, _⟩) => fun _ => hpc1 c
    | Sum.inl (Sum.inr ⟨c, _⟩) => fun _ => hpc1 c
    | Sum.inr (Sum.inl (Sum.inl ⟨t, l⟩)) => fun _ => hlo1 t l
    | Sum.inr (Sum.inl (Sum.inr ⟨t, l⟩)) => fun _ => hdel1 t l
    | Sum.inr (Sum.inr v) => fun t => ht1 t v
  let GType := (c : {c : C // c ∈ A_win}) →
    ({x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} × Fin (L_lo c + L_mid c) → Bool)
  let ePack : (GType × (Fin m₁ → L_idx → Bool) × (Fin m₁ → L_idx → Bool) × (Fin m₁ → (Fin n × Fin n) → Bool)) ≃
      ((i : SeqGridLoIdx spec st₀ m₁ A_win) → BlockLo i → Bool) :=
    { toFun := fun ⟨g, vl, vd, th⟩ i => match i with
        | Sum.inl (Sum.inl ⟨c, x⟩) => fun t => g c (x, Fin.castAdd (L_mid c) t)
        | Sum.inl (Sum.inr ⟨c, x⟩) => fun t => g c (x, Fin.natAdd (L_lo c) t)
        | Sum.inr (Sum.inl (Sum.inl ⟨t, l⟩)) => fun _ => vl t l
        | Sum.inr (Sum.inl (Sum.inr ⟨t, l⟩)) => fun _ => vd t l
        | Sum.inr (Sum.inr v) => fun t => th t v
      invFun := fun X =>
        (fun c p =>
          match finSumFinEquiv.symm p.2 with
          | Sum.inl t => X (Sum.inl (Sum.inl ⟨c, p.1⟩)) t
          | Sum.inr t => X (Sum.inl (Sum.inr ⟨c, p.1⟩)) t,
         fun t l => X (Sum.inr (Sum.inl (Sum.inl ⟨t, l⟩))) (),
         fun t l => X (Sum.inr (Sum.inl (Sum.inr ⟨t, l⟩))) (),
         fun t v => X (Sum.inr (Sum.inr v)) t)
      left_inv := fun ⟨g, vl, vd, th⟩ => by
        refine Prod.ext (funext fun c => funext fun ⟨x, t⟩ => ?_)
          (Prod.ext (funext fun t => funext fun l => rfl)
            (Prod.ext (funext fun t => funext fun l => rfl)
              (funext fun t => funext fun v => rfl)))
        cases hT : finSumFinEquiv.symm t with
        | inl t1 =>
          have hEq : t = Fin.castAdd (L_mid c) t1 := by
            have := congrArg finSumFinEquiv hT
            rw [Equiv.apply_symm_apply] at this
            exact this
          dsimp only; rw [hT]; exact congrArg (fun u => g c (x, u)) hEq.symm
        | inr t2 =>
          have hEq : t = Fin.natAdd (L_lo c) t2 := by
            have := congrArg finSumFinEquiv hT
            rw [Equiv.apply_symm_apply] at this
            exact this
          dsimp only; rw [hT]; exact congrArg (fun u => g c (x, u)) hEq.symm
      right_inv := fun X => by
        funext i
        rcases i with (⟨c, x⟩ | ⟨c, x⟩) | ((⟨t, l⟩ | ⟨t, l⟩) | v)
        · funext t; dsimp only [BlockLo]
          have h1 : finSumFinEquiv.symm (Fin.castAdd (L_mid c) t) = Sum.inl t := by
            apply finSumFinEquiv.injective; simp [finSumFinEquiv]
          rw [h1]
        · funext t; dsimp only [BlockLo]
          have h1 : finSumFinEquiv.symm (Fin.natAdd (L_lo c) t) = Sum.inr t := by
            apply finSumFinEquiv.injective; simp [finSumFinEquiv]
          rw [h1]
        · funext u; cases u; rfl
        · funext u; cases u; rfl
        · funext t; rfl }
  have hQEq : (fun i : SeqGridLoIdx spec st₀ m₁ A_win => 1 - ∏ j : BlockLo i, (1 - pBlk i j)) =
      seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi := by
    funext i
    rcases i with (⟨c, x⟩ | ⟨c, x⟩) | ((⟨t, l⟩ | ⟨t, l⟩) | v)
    · dsimp only [BlockLo, pBlk, seqGridProbLo]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · dsimp only [BlockLo, pBlk, seqGridProbLo]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · dsimp only [BlockLo, pBlk, seqGridProbLo]; simp
    · dsimp only [BlockLo, pBlk, seqGridProbLo]; simp
    · rfl
  have hBlk := bernProdSpace_blockOr_marginal_eq BlockLo pBlk hpBlk0 hpBlk1 E
  have hSumEq : (∑ g, ∑ vl, ∑ vd, ∑ th,
        if E (piOfBase g vl vd th) then
          (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
          (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
          (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
          (∏ t : Fin m₁, bernWeight (pThinHi t) (th t))
        else 0) =
      ∑ X : (i : SeqGridLoIdx spec st₀ m₁ A_win) → BlockLo i → Bool,
        if E (fun i => decide (∃ j : BlockLo i, X i j = true)) then
          ∏ i : SeqGridLoIdx spec st₀ m₁ A_win, bernWeight (pBlk i) (X i)
        else 0 := by
    rw [← Equiv.sum_comp ePack]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun vl _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun vd _ => ?_
    refine Finset.sum_congr rfl fun th _ => ?_
    have hPi : piOfBase g vl vd th = fun i => decide (∃ j : BlockLo i, ePack (g, vl, vd, th) i j = true) := by
      funext i
      rcases i with (⟨c, x⟩ | ⟨c, x⟩) | ((⟨t, l⟩ | ⟨t, l⟩) | v)
      · simp only [piOfBase, ePack, BlockLo, decide_eq_decide]; exact Iff.rfl
      · simp only [piOfBase, ePack, BlockLo, decide_eq_decide]; exact Iff.rfl
      · dsimp only [piOfBase, ePack, BlockLo]; cases h : vl t l <;> simp [h]
      · dsimp only [piOfBase, ePack, BlockLo]; cases h : vd t l <;> simp [h]
      · simp only [piOfBase, ePack, BlockLo, decide_eq_decide]; exact Iff.rfl
    have hW : (∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c)) *
        (∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t)) *
        (∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t)) *
        (∏ t : Fin m₁, bernWeight (pThinHi t) (th t)) =
        ∏ i : SeqGridLoIdx spec st₀ m₁ A_win, bernWeight (pBlk i) (ePack (g, vl, vd, th) i) := by
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
      have hW1 : (∏ cx : (c : {c : C // c ∈ A_win}) × {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
            bernWeight (pBlk (Sum.inl (Sum.inl cx))) (ePack (g, vl, vd, th) (Sum.inl (Sum.inl cx)))) *
          (∏ cx : (c : {c : C // c ∈ A_win}) × {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1},
            bernWeight (pBlk (Sum.inl (Sum.inr cx))) (ePack (g, vl, vd, th) (Sum.inl (Sum.inr cx)))) =
          ∏ c : {c : C // c ∈ A_win}, bernWeight (fun _ => p_c c) (g c) := by
        rw [Fintype.prod_sigma, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun c _ => ?_
        rw [← Finset.prod_mul_distrib]
        unfold bernWeight; rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun x _ => ?_
        rw [← Equiv.prod_comp (finSumFinEquiv (m := L_lo c) (n := L_mid c)), Fintype.prod_sum_type]
        rfl
      have hW2 : (∏ tl : Fin m₁ × L_idx,
          bernWeight (pBlk (Sum.inr (Sum.inl (Sum.inl tl)))) (ePack (g, vl, vd, th) (Sum.inr (Sum.inl (Sum.inl tl))))) =
          ∏ t : Fin m₁, bernWeight (pVirtLo t) (vl t) := by
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun t _ => ?_
        unfold bernWeight; refine Finset.prod_congr rfl fun l _ => ?_; simp [BlockLo, pBlk, ePack]
      have hW3 : (∏ tl : Fin m₁ × L_idx,
          bernWeight (pBlk (Sum.inr (Sum.inl (Sum.inr tl)))) (ePack (g, vl, vd, th) (Sum.inr (Sum.inl (Sum.inr tl))))) =
          ∏ t : Fin m₁, bernWeight (pVirtDel t) (vd t) := by
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun t _ => ?_
        unfold bernWeight; refine Finset.prod_congr rfl fun l _ => ?_; simp [BlockLo, pBlk, ePack]
      have hW4 : (∏ v : Fin n × Fin n,
          bernWeight (pBlk (Sum.inr (Sum.inr v))) (ePack (g, vl, vd, th) (Sum.inr (Sum.inr v)))) =
          ∏ t : Fin m₁, bernWeight (pThinHi t) (th t) := by
        unfold bernWeight; rw [Finset.prod_comm]; rfl
      rw [hW1, hW2, hW3, hW4]; ring
    rw [hPi, hW]
  rw [hSumEq, hBlk]
  unfold FinProbSpace.probOf bernProdSpace; dsimp only
  simp_rw [hQEq]

end NoThreeInLine.Closure

