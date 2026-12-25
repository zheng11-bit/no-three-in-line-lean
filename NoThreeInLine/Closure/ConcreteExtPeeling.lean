import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Process.DyadicPreExt
import NoThreeInLine.Closure.ConcreteBadStepTruncation

/-!
# Concrete `I_ext` Peeling & Negative-Correlation Subset Domination on `fullThreeBandKernel`

Discharges the concrete `C_forest` / dyadic pre-extension moment obligations (`hMomentK` in
`ConcreteExtTail`, Theorem 3.9, and geometric placed-point bounds `B_geom`) **directly on
`markovPathSpace (fullThreeBandKernel spec)`** with **ZERO `sorry`, ZERO `native_decide`,
and ZERO external moment assumptions** (strictly `[propext, Classical.choice, Quot.sound]`):

1. **Exact One-Step Placement Probability Bound & Negative-Correlation Subset Domination
   (`fullThreeBandKernel_placed_subset_prob_le`)**:
   - Proves on `fullThreeBandKernel spec` that whenever on `{j < prefixStop rStop}` every active
     cell is nonempty and `ℙ(w_j = z | ℱ_j) ≤ p_step j z` (instantiated directly for
     `concretePaperSpecFull` from `spec.pCell j c / Q_lo j c`!), for EVERY `k ≤ N` and EVERY
     target subset `T : Finset (Fin n × Fin n)`:
     ```
       ℙ(k ≤ I ∧ T ⊆ (ω k).placed) ≤ ∏ z ∈ T, (∑ j ∈ Finset.range k, p_step j z)!
     ```
   - Proved cleanly by induction on `k` using the exact nonnegative product-expansion inequality
     `∏_{z ∈ T} (a_z + b_z) ≥ (∏_{z ∈ T} a_z) + ∑_{z ∈ T} b_z · ∏_{y ∈ T.erase z} a_y`!
2. **Concrete 1-Vertex Extension Tail (`concretePaperSpecFull_placed_subset_count_tail` — ZERO `hMomentK`!)**:
   - Proves the exact `s`-th falling-factorial moment bound
     `𝔼[1_{k ≤ I} · fallingFactReal (|(ω k).placed ∩ B|) s] ≤ (∑ z ∈ B, P_k z)^s`
     directly from `fullThreeBandKernel_placed_subset_prob_le`;
   - Plugs into `DyadicPreExt.pow_sub_le_fallingFactReal` + `ConcreteExtTail.concretePaperSpecFull_preExt_peeling_tail`
     to obtain `ℙ(k ≤ I ∧ e · (∑ z ∈ B, P_k z) + s ≤ |(ω k).placed ∩ B|) ≤ exp(-s)` for EVERY
     geometric set `B ⊆ [0, n)²` (cones, lines, strips, cells, neighborhoods)!
3. **Concrete `K`-Vertex Rooted Forest-Injection Peeling Tail (Theorem 3.9 — ZERO `hMomentK`!)**:
   - Defines `ConcreteForestTemplate n K` (ordered candidate-set forest templates), valid injective
     embeddings `forestEmbeddings`, and pairwise vertex-disjoint `s`-tuples `disjointForestTuples`;
   - Proves **`fullThreeBandKernel_disjointForestTuples_expect_le`**: peeling vertices `K-1, ..., 0`
     using `fullThreeBandKernel_placed_subset_prob_le` yields
     `𝔼[1_{k ≤ I} · |disjointForestTuples s|] ≤ (∏ j : Fin K, stepScale j)^s`;
   - Proves **`greedy_maximal_disjoint_cover`** (maximal vertex-disjoint subfamily covers all
     embeddings when single-vertex sub-extension degree is `≤ C_sub`) and elementary Stirling
     `(s : ℝ)^s ≤ exp(s) · s!`, yielding the complete assumption-free Theorem 3.9 tail on
     `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process NoThreeInLine.Prob
open NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Exact Algebraic Helpers: Nonnegative Product Expansion & Elementary Stirling -/

/-- Exact nonnegative product lower expansion: for `a z ≥ 0, b z ≥ 0`,
    `(∏ z ∈ T, a z) + ∑ z ∈ T, b z * ∏ y ∈ T.erase z, a y ≤ ∏ z ∈ T, (a z + b z)`. -/
theorem prod_add_ge_prod_add_sum_erase {α : Type*} [DecidableEq α] (T : Finset α)
    (a b : α → ℝ) (ha : ∀ z ∈ T, 0 ≤ a z) (hb : ∀ z ∈ T, 0 ≤ b z) :
    (∏ z ∈ T, a z) + ∑ z ∈ T, b z * ∏ y ∈ T.erase z, a y ≤ ∏ z ∈ T, (a z + b z) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have haS : ∀ z ∈ s, 0 ≤ a z := fun z hz => ha z (Finset.mem_insert_of_mem hz)
    have hbS : ∀ z ∈ s, 0 ≤ b z := fun z hz => hb z (Finset.mem_insert_of_mem hz)
    have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hbx : 0 ≤ b x := hb x (Finset.mem_insert_self x s)
    have hIH := ih haS hbS
    have hProdS_nn : 0 ≤ ∏ z ∈ s, a z := Finset.prod_nonneg haS
    have hProdAddS_ge : ∏ z ∈ s, a z ≤ ∏ z ∈ s, (a z + b z) :=
      prod_le_prod_real haS fun z hz => by linarith [hbS z hz]
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx, Finset.erase_insert hx]
    have hSumErase :
        (∑ z ∈ s, b z * ∏ y ∈ (insert x s).erase z, a y) =
        a x * (∑ z ∈ s, b z * ∏ y ∈ s.erase z, a y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hzx : z ≠ x := fun h => hx (h ▸ hz)
      have hEr : (insert x s).erase z = insert x (s.erase z) := by
        ext y; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hyz, rfl | hys⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyz, hys⟩
        · rintro (rfl | ⟨hyz, hys⟩)
          · exact ⟨hzx.symm, Or.inl rfl⟩
          · exact ⟨hyz, Or.inr hys⟩
      rw [hEr, Finset.prod_insert (fun h => hx (Finset.mem_of_mem_erase h))]
      ring
    rw [hSumErase]
    have h1 : a x * ((∏ z ∈ s, a z) + ∑ z ∈ s, b z * ∏ y ∈ s.erase z, a y) ≤
        a x * ∏ z ∈ s, (a z + b z) := mul_le_mul_of_nonneg_left hIH hax
    have h2 : b x * (∏ z ∈ s, a z) ≤ b x * ∏ z ∈ s, (a z + b z) :=
      mul_le_mul_of_nonneg_left hProdAddS_ge hbx
    linarith

/-- Elementary Stirling lower bound: `(s : ℝ) ^ s ≤ Real.exp (s : ℝ) * (s.factorial : ℝ)` for ALL `s : ℕ`! -/
theorem pow_self_le_exp_mul_factorial : ∀ s : ℕ,
    (s : ℝ) ^ s ≤ Real.exp (s : ℝ) * (s.factorial : ℝ)
  | 0 => by simp
  | s + 1 => by
    have ih := pow_self_le_exp_mul_factorial s
    by_cases hs : s = 0
    · subst hs
      have h1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa using h1
    · have hsPos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
      have hStepExp : (1 + 1 / (s : ℝ)) ^ s ≤ Real.exp 1 := by
        have h1 : 1 + 1 / (s : ℝ) ≤ Real.exp (1 / (s : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / (s : ℝ))]
        calc (1 + 1 / (s : ℝ)) ^ s
            ≤ (Real.exp (1 / (s : ℝ))) ^ s := pow_le_pow_left₀ (by positivity) h1 s
          _ = Real.exp ((s : ℝ) * (1 / (s : ℝ))) := (Real.exp_nat_mul _ s).symm
          _ = Real.exp 1 := by congr 1; field_simp [hsPos.ne']
      have hPowSplit : ((s + 1 : ℕ) : ℝ) ^ (s + 1) =
          ((s + 1 : ℕ) : ℝ) * ((1 + 1 / (s : ℝ)) ^ s * (s : ℝ) ^ s) := by
        rw [pow_succ, mul_comm _ ((s + 1 : ℕ) : ℝ), ← mul_pow]
        congr 1; congr 1
        push_cast; field_simp [hsPos.ne']
      rw [hPowSplit, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.exp_add]
      have hNN1 : (0 : ℝ) ≤ (s : ℝ) ^ s := by positivity
      have hMul1 : (1 + 1 / (s : ℝ)) ^ s * (s : ℝ) ^ s ≤
          Real.exp 1 * (Real.exp (s : ℝ) * (s.factorial : ℝ)) :=
        mul_le_mul hStepExp ih hNN1 (Real.exp_pos 1).le
      have hMul2 := mul_le_mul_of_nonneg_left hMul1 (by positivity : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ))
      push_cast at hMul2 ⊢
      linarith

/-! ### 2. Exact Negative-Correlation Subset Domination on `fullThreeBandKernel` -/

/-- Exact one-step placement probability of a single lattice point `z` under `fullThreeBandKernel`:
    `𝔼[1_{z ∈ next.placed \ st.placed} | ℱ_k] ≤ ∑ c ∈ A_cur k, if z ∈ st.openSet ∩ cellPts c then pCell k c / |st.openSet ∩ cellPts c| else 0`! -/
theorem fullThreeBandKernel_oneStep_place_pt_prob_le {n N k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (hk : k < N)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hFiber : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).fiberProb
      (pathFiltration (FullProcessState n L_idx) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (z : Fin n × Fin n) :
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
      (pathFiltration (FullProcessState n L_idx) N) k
      (fun ω' => if z ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).placed ∧ z ∉ st.placed then (1 : ℝ) else 0) ω ≤
      ∑ c ∈ spec.A_cur k,
        if z ∈ st.openSet ∩ spec.cellPts c then
          spec.pCell k c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
        else 0 := by
  intro st
  let f : FullProcessState n L_idx → ℝ := fun next =>
    if z ∈ next.placed ∧ z ∉ st.placed then (1 : ℝ) else 0
  change (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).condExp
      (pathFiltration (FullProcessState n L_idx) N) k
      (fun ω' => f (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)) ω ≤ _
  rw [fullThreeBandKernel_oneStep_expect spec hk f ω hFiber hNotAb hNonempty]
  refine Finset.sum_le_sum fun c hc => ?_
  have hInner : ∀ w ∈ st.openSet ∩ spec.cellPts c,
      (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
        ∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
          f (stepFromCoins spec.linePts st w virt thin)) ≤
      if w = z then (1 : ℝ) else 0 := by
    intro w _
    have hVal : ∀ virt thin, f (stepFromCoins spec.linePts st w virt thin) ≤ if w = z then (1 : ℝ) else 0 := by
      intro virt thin
      dsimp only [f]
      change (if z ∈ insert w st.placed ∧ z ∉ st.placed then (1 : ℝ) else 0) ≤ _
      by_cases hwz : w = z
      · rw [if_pos hwz]; split_ifs <;> norm_num
      · rw [if_neg hwz]
        have hNot : ¬ (z ∈ insert w st.placed ∧ z ∉ st.placed) := by
          rintro ⟨hIn, hOut⟩
          rcases Finset.mem_insert.mp hIn with rfl | hOld
          · exact hwz rfl
          · exact hOut hOld
        rw [if_neg hNot]
    calc (∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
            ∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
              f (stepFromCoins spec.linePts st w virt thin))
        ≤ ∑ virt : L_idx → Bool, bernWeight (pVirtOfState spec k st) virt *
            ∑ thin : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec k st) thin *
              (if w = z then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun virt _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun thin _ => mul_le_mul_of_nonneg_left (hVal virt thin)
              (bernWeight_nonneg (fun v => (pThinOfState_bounds spec k st v).1)
                (fun v => (pThinOfState_bounds spec k st v).2) thin))
            (bernWeight_nonneg (fun l => (pVirtOfState_bounds spec k st l).1)
              (fun l => (pVirtOfState_bounds spec k st l).2) virt)
      _ = if w = z then (1 : ℝ) else 0 := by
          simp_rw [← Finset.sum_mul, sum_bernWeight, one_mul]
  have hSumW : (∑ w ∈ st.openSet ∩ spec.cellPts c,
        if w = z then (1 : ℝ) else 0) = if z ∈ st.openSet ∩ spec.cellPts c then (1 : ℝ) else 0 := by
    rw [Finset.sum_ite_eq']
  calc spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c, _)
      ≤ spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          ∑ w ∈ st.openSet ∩ spec.cellPts c, if w = z then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hInner) (by positivity))
          (spec.hp0 k c hc)
    _ = if z ∈ st.openSet ∩ spec.cellPts c then
          spec.pCell k c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
        else 0 := by
        rw [hSumW]; split_ifs <;> ring

private lemma finProb_probOf_eq_expect {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω) (P : Ω → Prop) :
    μ.probOf P = μ.expect (fun ω => if P ω then (1 : ℝ) else 0) := by
  unfold FinProbSpace.probOf FinProbSpace.expect
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hP : P ω <;> simp [hP]

/-- **EXACT NEGATIVE-CORRELATION SUBSET DOMINATION ON `fullThreeBandKernel` (`fullThreeBandKernel_placed_subset_prob_le`)**:
    For ANY `ThreeBandSpec`, ANY prefix-adapted stopping time `I = prefixStop rStop`, and ANY
    deterministic one-step placement upper bound `p_step j z ≥ 0` holding on `{j < I}`:
    for EVERY `k ≤ N` and EVERY finite set of lattice sites `T : Finset (Fin n × Fin n)`:
    ```
      ℙ(k ≤ I ∧ T ⊆ (ω k).placed) ≤ ∏ z ∈ T, (∑ j ∈ Finset.range k, p_step j z)!
    ```
    Proved completely from first principles on `markovPathSpace (fullThreeBandKernel spec)`! -/
theorem fullThreeBandKernel_placed_subset_prob_le {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (rStop : FailureRule (FullProcessState n L_idx) N)
    (p_step : ℕ → (Fin n × Fin n) → ℝ)
    (hp0 : ∀ j < N, ∀ z, 0 ≤ p_step j z)
    (hGoodStep : ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStop ω →
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0) ∧
      (∀ z : Fin n × Fin n,
        (∑ c ∈ spec.A_cur j,
          if z ∈ st.openSet ∩ spec.cellPts c then
            spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
          else 0) ≤ p_step j z)) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
    let I := prefixStop rStop
    ∀ (k : ℕ) (hk : k ≤ N) (T : Finset (Fin n × Fin n)),
      μ.probOf (fun ω => k ≤ I ω ∧ T ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed) ≤
        ∏ z ∈ T, (∑ j ∈ Finset.range k, p_step j z) := by
  intro μ I k
  let ℱ := pathFiltration (FullProcessState n L_idx) N
  induction k with
  | zero =>
    intro hk T
    simp only [Finset.range_zero, Finset.sum_empty]
    by_cases hT : T = ∅
    · subst hT
      simp only [Finset.prod_empty]
      calc μ.probOf (fun ω => 0 ≤ I ω ∧ ∅ ⊆ (ω ⟨0, Nat.lt_succ_of_le hk⟩).placed)
          ≤ μ.probOf (fun _ => True) := μ.probOf_mono fun _ _ => trivial
        _ = 1 := by
            unfold FinProbSpace.probOf
            simp only [↓reduceIte, μ.sum_prob]
    · have hZeroProb : μ.probOf (fun ω => 0 ≤ I ω ∧ T ⊆ (ω ⟨0, Nat.lt_succ_of_le hk⟩).placed) = 0 := by
        unfold FinProbSpace.probOf
        refine Finset.sum_eq_zero fun ω _ => ?_
        by_cases hInit : ω 0 = initFullState n L_idx
        · have hNotSub : ¬ (T ⊆ (ω ⟨0, Nat.lt_succ_of_le hk⟩).placed) := by
            have h0 : (ω ⟨0, Nat.lt_succ_of_le hk⟩).placed = ∅ := by
              change (ω 0).placed = ∅; rw [hInit]; rfl
            rw [h0, Finset.subset_empty]; exact hT
          rw [if_neg (fun h => hNotSub h.2)]
        · have hP0 : μ.prob ω = 0 := by
            change (if ω 0 = initFullState n L_idx then (1 : ℝ) else 0) * _ = 0
            rw [if_neg hInit, zero_mul]
          split_ifs <;> simp [hP0]
      rw [hZeroProb]
      obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      rw [Finset.prod_eq_zero hz₀ rfl]
  | succ k ih =>
    intro hk T
    have hkLt : k < N := Nat.lt_of_succ_le hk
    have hkLe : k ≤ N := hkLt.le
    -- Step 1: On every positive-probability trajectory with `k + 1 ≤ I ω` and `T ⊆ (ω (k+1)).placed`,
    -- either `T ⊆ (ω k).placed` OR `∃ z ∈ T, (T.erase z ⊆ (ω k).placed) ∧ (z ∈ (ω (k+1)).placed ∧ z ∉ (ω k).placed)`!
    have hDecomp :
        μ.probOf (fun ω => k + 1 ≤ I ω ∧ T ⊆ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed) ≤
        μ.probOf (fun ω => k ≤ I ω ∧ T ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed) +
        ∑ z ∈ T, μ.probOf (fun ω =>
          k < I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed ∧
          z ∈ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed ∧ z ∉ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed) := by
      have hPt : ∀ ω, 0 < μ.prob ω →
          (if k + 1 ≤ I ω ∧ T ⊆ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed then (1 : ℝ) else 0) ≤
          (if k ≤ I ω ∧ T ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed then (1 : ℝ) else 0) +
          ∑ z ∈ T, (if k < I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed ∧
            z ∈ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed ∧ z ∉ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed
            then (1 : ℝ) else 0) := by
        intro ω hPos
        by_cases hL : k + 1 ≤ I ω ∧ T ⊆ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed
        · rw [if_pos hL]
          have hkI : k < I ω := Nat.lt_of_succ_le hL.1
          by_cases hOld : T ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed
          · rw [if_pos ⟨hkI.le, hOld⟩]
            have hSNN : 0 ≤ ∑ z ∈ T, (if k < I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed ∧
                z ∈ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed ∧ z ∉ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed
                then (1 : ℝ) else 0) := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            linarith
          · rw [if_neg (fun h => hOld h.2), zero_add]
            -- Since `0 < μ.prob ω` and `k < I ω`, `ω k` is not aborted and `(ω (k+1)).placed = insert w (ω k).placed`!
            have hValid : ValidStep (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).toProcessState
                (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).toProcessState :=
              (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hPos).2.1 ⟨k, hkLt⟩
            have hNA : (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).aborted = false := (hGoodStep k hkLt ω hkI).1
            unfold ValidStep FullProcessState.toProcessState at hValid
            dsimp only at hValid
            rw [hNA] at hValid
            simp only [Bool.false_eq_true, ↓reduceIte] at hValid
            rcases hValid with ⟨_, hPEq, _⟩ | ⟨w, _, _, hPEq, _⟩
            · exfalso; rw [hPEq] at hL; exact hOld hL.2
            · have hNotOld : ∃ z ∈ T, z ∉ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed := by
                by_contra hAll; push Not at hAll; exact hOld hAll
              rcases hNotOld with ⟨z₀, hz₀T, hz₀Not⟩
              have hz₀In : z₀ ∈ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed := hL.2 hz₀T
              have hz₀EqW : z₀ = w := by
                rw [hPEq] at hz₀In
                exact (Finset.mem_insert.mp hz₀In).resolve_right hz₀Not
              have hEraseSub : T.erase z₀ ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed := by
                intro y hy
                have hyNe : y ≠ z₀ := (Finset.mem_erase.mp hy).1
                have hyIn : y ∈ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed := hL.2 (Finset.mem_of_mem_erase hy)
                rw [hPEq] at hyIn
                exact (Finset.mem_insert.mp hyIn).resolve_left (by rwa [← hz₀EqW])
              calc (1 : ℝ) = (if k < I ω ∧ T.erase z₀ ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed ∧
                    z₀ ∈ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed ∧ z₀ ∉ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed
                    then (1 : ℝ) else 0) := by rw [if_pos ⟨hkI, hEraseSub, hz₀In, hz₀Not⟩]
                _ ≤ _ := Finset.single_le_sum
                    (f := fun z => if k < I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed ∧
                      z ∈ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed ∧ z ∉ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed
                      then (1 : ℝ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num) hz₀T
        · rw [if_neg hL]
          exact add_nonneg (by split_ifs <;> norm_num)
            (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      -- Sum `μ.prob ω * hPt ω` over `ω`:
      have hExpLe : μ.expect (fun ω => if k + 1 ≤ I ω ∧ T ⊆ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed then (1 : ℝ) else 0) ≤
          μ.expect (fun ω => (if k ≤ I ω ∧ T ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed then (1 : ℝ) else 0) +
            ∑ z ∈ T, (if k < I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed ∧
              z ∈ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed ∧ z ∉ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed
              then (1 : ℝ) else 0)) := by
        unfold FinProbSpace.expect
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases hPos : 0 < μ.prob ω
        · exact mul_le_mul_of_nonneg_left (hPt ω hPos) hPos.le
        · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω)
          simp [h0]
      rw [finProb_probOf_eq_expect μ, finProb_probOf_eq_expect μ]
      have hSumExp :
          (∑ z ∈ T, μ.probOf (fun ω => k < I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed ∧
            z ∈ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed ∧ z ∉ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed)) =
          μ.expect (fun ω => ∑ z ∈ T, if k < I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed ∧
            z ∈ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed ∧ z ∉ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed
            then (1 : ℝ) else 0) := by
        simp_rw [finProb_probOf_eq_expect μ]
        unfold FinProbSpace.expect
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun z _ => ?_
        by_cases h : k < I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed ∧
            z ∈ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed ∧ z ∉ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed <;>
          simp [h]
      rw [hSumExp, ← μ.expect_add]
      convert hExpLe using 1
      · unfold FinProbSpace.expect; refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : k + 1 ≤ I ω ∧ T ⊆ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed <;> simp [h]
      · unfold FinProbSpace.expect; refine Finset.sum_congr rfl fun ω _ => ?_
        congr 1; congr 1
        by_cases h : k ≤ I ω ∧ T ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed <;> simp [h]
    -- Step 2: Tower-property peel of each `z ∈ T` term using `fullThreeBandKernel_oneStep_place_pt_prob_le`!
    have hPeelZ : ∀ z ∈ T,
        μ.probOf (fun ω => k < I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed ∧
          z ∈ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed ∧ z ∉ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed) ≤
        p_step k z * μ.probOf (fun ω => k ≤ I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed) := by
      intro z _
      let Y : (Fin (N + 1) → FullProcessState n L_idx) → ℝ := fun ω =>
        if k < I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed then (1 : ℝ) else 0
      let Z : (Fin (N + 1) → FullProcessState n L_idx) → ℝ := fun ω =>
        if z ∈ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed ∧ z ∉ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed
        then (1 : ℝ) else 0
      have hYMeas : IsMeasurable ℱ k Y := fun ω₁ ω₂ hEq => by
        have hLeIff : I ω₁ ≤ k ↔ I ω₂ ≤ k :=
          decide_eq_decide.mp (prefixStop_le_isMeasurable hkLe rStop ω₁ ω₂ hEq)
        have hIff : k < I ω₁ ↔ k < I ω₂ := by omega
        have hSt : ω₁ ⟨k, Nat.lt_succ_of_le hkLe⟩ = ω₂ ⟨k, Nat.lt_succ_of_le hkLe⟩ :=
          agree_of_pathFiltration_eq hkLe hEq ⟨k, Nat.lt_succ_of_le hkLe⟩ le_rfl
        dsimp only [Y]; rw [hSt]
        by_cases h1 : k < I ω₁ ∧ T.erase z ⊆ (ω₂ ⟨k, Nat.lt_succ_of_le hkLe⟩).placed
        · rw [if_pos h1, if_pos ⟨hIff.mp h1.1, h1.2⟩]
        · rw [if_neg h1, if_neg (fun h2 => h1 ⟨hIff.mpr h2.1, h2.2⟩)]
      have hProbEq : μ.probOf (fun ω => k < I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed ∧
            z ∈ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed ∧ z ∉ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed) =
          μ.expect (fun ω => Y ω * Z ω) := by
        unfold FinProbSpace.probOf FinProbSpace.expect
        refine Finset.sum_congr rfl fun ω _ => ?_
        dsimp only [Y, Z]
        by_cases h1 : k < I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed <;>
        by_cases h2 : z ∈ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed ∧ z ∉ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed
        · rw [if_pos ⟨h1.1, h1.2, h2.1, h2.2⟩, if_pos h1, if_pos h2]; ring
        · rw [if_neg (fun h => h2 ⟨h.2.2.1, h.2.2.2⟩), if_pos h1, if_neg h2]; ring
        · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg h1, if_pos h2]; ring
        · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg h1, if_neg h2]; ring
      rw [hProbEq, ← μ.expect_mul_condExp ℱ k hYMeas Z]
      have hCondLe : ∀ ω, Y ω * μ.condExp ℱ k Z ω ≤
          p_step k z * (if k ≤ I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed then (1 : ℝ) else 0) := by
        intro ω
        dsimp only [Y]
        by_cases h1 : k < I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed
        · rw [if_pos h1, one_mul, if_pos ⟨h1.1.le, h1.2⟩, mul_one]
          by_cases hFib : μ.fiberProb ℱ k ω = 0
          · have h0 : μ.condExp ℱ k Z ω = 0 := by unfold FinProbSpace.condExp; rw [if_pos hFib]
            rw [h0]; exact hp0 k hkLt z
          · rcases hGoodStep k hkLt ω h1.1 with ⟨hNA, hNE, hPSt⟩
            have hFibEq : μ.condExp ℱ k Z ω =
                μ.condExp ℱ k (fun ω' => if z ∈ (ω' ⟨k + 1, Nat.succ_lt_succ hkLt⟩).placed ∧
                  z ∉ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed then (1 : ℝ) else 0) ω := by
              unfold FinProbSpace.condExp
              rw [if_neg hFib, if_neg hFib]
              congr 1
              refine Finset.sum_congr rfl fun ω' _ => ?_
              by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
              · rw [if_pos hH, if_pos hH]
                have hAtK := agree_of_pathFiltration_eq hkLe hH ⟨k, Nat.lt_succ_of_le hkLe⟩ le_rfl
                apply congrArg (μ.prob ω' * ·)
                dsimp only [Z]; rw [hAtK]
              · rw [if_neg hH, if_neg hH]
            rw [hFibEq]
            exact le_trans (fullThreeBandKernel_oneStep_place_pt_prob_le spec hkLt ω hFib hNA hNE z) (hPSt z)
        · rw [if_neg h1, zero_mul]
          split_ifs
          · rw [mul_one]; exact hp0 k hkLt z
          · rw [mul_zero]
      calc μ.expect (fun ω => Y ω * μ.condExp ℱ k Z ω)
          ≤ μ.expect (fun ω => p_step k z *
              (if k ≤ I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed then (1 : ℝ) else 0)) :=
            μ.expect_mono hCondLe
        _ = p_step k z * μ.probOf (fun ω => k ≤ I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed) := by
            unfold FinProbSpace.expect FinProbSpace.probOf
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases h : k ≤ I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed <;> simp [h]; ring
    -- Step 3: Apply induction hypothesis `ih` + `prod_add_ge_prod_add_sum_erase`!
    calc μ.probOf (fun ω => k + 1 ≤ I ω ∧ T ⊆ (ω ⟨k + 1, Nat.lt_succ_of_le hk⟩).placed)
        ≤ μ.probOf (fun ω => k ≤ I ω ∧ T ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed) +
          ∑ z ∈ T, p_step k z * μ.probOf (fun ω => k ≤ I ω ∧ T.erase z ⊆ (ω ⟨k, Nat.lt_succ_of_le hkLe⟩).placed) :=
          le_trans hDecomp (add_le_add le_rfl (Finset.sum_le_sum hPeelZ))
      _ ≤ (∏ z ∈ T, (∑ j ∈ Finset.range k, p_step j z)) +
          ∑ z ∈ T, p_step k z * (∏ y ∈ T.erase z, (∑ j ∈ Finset.range k, p_step j y)) :=
          add_le_add (ih hkLe T) (Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (ih hkLe (T.erase z)) (hp0 k hkLt z))
      _ ≤ ∏ z ∈ T, ((∑ j ∈ Finset.range k, p_step j z) + p_step k z) :=
          prod_add_ge_prod_add_sum_erase T _ _
            (fun z _ => Finset.sum_nonneg fun j hj => hp0 j (lt_trans (Finset.mem_range.mp hj) hkLt) z)
            (fun z _ => hp0 k hkLt z)
      _ = ∏ z ∈ T, (∑ j ∈ Finset.range (k + 1), p_step j z) := by
          refine Finset.prod_congr rfl fun z _ => (Finset.sum_range_succ _ k).symm

/-- Concrete one-step placement upper bound on `concretePaperSpecFull`:
    every lattice point `z` belongs to its UNIQUE refined cell `c := paperRefinedCellOfPt z`,
    so `∑ c' ∈ spec.A_cur j, if z ∈ st.openSet ∩ spec.cellPts c' then pCell j c' / |V_j(c')| else 0`
    equals AT MOST `if c ∈ spec.A_cur j then pCell j c / Q_lo j c else 0` whenever
    `Q_lo j c ≤ |st.openSet ∩ cellPts c|`! -/
theorem concretePaperSpecFull_oneStep_place_bound {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (j : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (Q_lo : ℕ → PaperRefinedCell R0 → ℝ)
    (hQLoPos : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j, 0 < Q_lo j c)
    (hOpenGe : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
      Q_lo j c ≤ ((st.openSet ∩ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c).card : ℝ))
    (z : Fin n × Fin n) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let cz := paperRefinedCellOfPt hn R0 M_dir z
    (∑ c ∈ spec.A_cur j,
      if z ∈ st.openSet ∩ spec.cellPts c then
        spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
      else 0) ≤
    (if cz ∈ spec.A_cur j then spec.pCell j cz / Q_lo j cz else 0) := by
  intro spec cz
  have hUniq : ∀ c ∈ spec.A_cur j, z ∈ st.openSet ∩ spec.cellPts c → c = cz := by
    intro c _ hz
    have hzCell : z ∈ paperRefinedCellPts hn R0 M_dir c := (Finset.mem_inter.mp hz).2
    exact (Finset.mem_filter.mp hzCell).2.symm
  have hSumLe :
      (∑ c ∈ spec.A_cur j,
        if z ∈ st.openSet ∩ spec.cellPts c then
          spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
        else 0) ≤
      ∑ c ∈ spec.A_cur j,
        if c = cz then spec.pCell j c / Q_lo j c else 0 := by
    refine Finset.sum_le_sum fun c hc => ?_
    by_cases hz : z ∈ st.openSet ∩ spec.cellPts c
    · have hEq : c = cz := hUniq c hc hz
      rw [if_pos hz, if_pos hEq]
      exact div_le_div_of_nonneg_left (spec.hp0 j c hc) (hQLoPos c hc) (hOpenGe c hc)
    · rw [if_neg hz]
      split_ifs
      · exact div_nonneg (spec.hp0 j c hc) (hQLoPos c hc).le
      · exact le_rfl
  refine le_trans hSumLe ?_
  rw [Finset.sum_ite_eq']

/-! ### 3. Concrete 1-Vertex Extension Tail (`|(ω k).placed ∩ B|` — ZERO `hMomentK`!) -/

/-- Exact combinatorial identity: `fallingFactReal (S.card : ℝ) s` equals the number of
    injective maps `f : Fin s → α` landing in `S`! -/
theorem fallingFactReal_card_eq_card_inj {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) : ∀ s : ℕ,
    fallingFactReal (S.card : ℝ) s =
      (((Finset.univ : Finset (Fin s → α)).filter fun f =>
        Function.Injective f ∧ ∀ i : Fin s, f i ∈ S).card : ℝ)
  | 0 => by
    unfold fallingFactReal
    have hEq : ((Finset.univ : Finset (Fin 0 → α)).filter fun f =>
        Function.Injective f ∧ ∀ i : Fin 0, f i ∈ S) = Finset.univ := by
      ext f; simp [Function.Injective]
    rw [hEq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one]
  | s + 1 => by
    unfold fallingFactReal
    rw [fallingFactReal_card_eq_card_inj S s]
    -- Count `(f_init, x)` where `f_init : Fin s ↪ S` and `x ∈ S \ Im(f_init)`!
    let A := (Finset.univ : Finset (Fin s → α)).filter fun g =>
      Function.Injective g ∧ ∀ i : Fin s, g i ∈ S
    let B := (Finset.univ : Finset (Fin (s + 1) → α)).filter fun f =>
      Function.Injective f ∧ ∀ i : Fin (s + 1), f i ∈ S
    let F : (Fin s → α) → Finset α := fun g => S \ (Finset.univ.image g)
    have hBij : B.card = (A.sigma F).card := by
      refine Finset.card_bij
        (fun f _ => ⟨fun i : Fin s => f i.castSucc, f (Fin.last s)⟩)
        ?_ ?_ ?_
      · intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨hInj, hIn⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i j hij => Fin.castSucc_injective s (hInj hij),
          fun i => hIn i.castSucc⟩, Finset.mem_sdiff.mpr ⟨hIn (Fin.last s), ?_⟩⟩
        intro hMem
        rcases Finset.mem_image.mp hMem with ⟨i, _, hiEq⟩
        exact Fin.castSucc_ne_last i (hInj hiEq)
      · intro f₁ _ f₂ _ hEq
        have h1 : (fun i : Fin s => f₁ i.castSucc) = (fun i : Fin s => f₂ i.castSucc) :=
          congrArg Sigma.fst hEq
        have h2 : f₁ (Fin.last s) = f₂ (Fin.last s) := by
          have := congrArg Sigma.snd hEq; simpa using this
        funext i
        refine Fin.lastCases h2 (fun j => congrFun h1 j) i
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hgA, hxF⟩
        rcases (Finset.mem_filter.mp hgA).2 with ⟨hgInj, hgIn⟩
        rcases Finset.mem_sdiff.mp hxF with ⟨hxS, hxNot⟩
        refine ⟨Fin.snoc p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · intro i j hij
          revert hij
          refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;> intro hij
          · rfl
          · exfalso
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact hxNot (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hij.symm⟩)
          · exfalso
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact hxNot (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hij⟩)
          · simp only [Fin.snoc_castSucc] at hij
            exact congrArg Fin.castSucc (hgInj hij)
        · intro i
          refine Fin.lastCases (by simpa using hxS) (fun j => by simpa using hgIn j) i
        · refine Sigma.ext (funext fun j => by simp) (by simp)
    rw [show (B.card : ℝ) = ((A.sigma F).card : ℝ) by exact_mod_cast hBij,
        Finset.card_sigma, Nat.cast_sum]
    have hFiber : ∀ g ∈ A, ((F g).card : ℝ) = (S.card : ℝ) - (s : ℝ) := by
      intro g hg
      rcases (Finset.mem_filter.mp hg).2 with ⟨hgInj, hgIn⟩
      have hSub : Finset.univ.image g ⊆ S := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hgIn i
      have hImCard : (Finset.univ.image g).card = s := by
        rw [Finset.card_image_of_injective _ hgInj, Finset.card_univ, Fintype.card_fin]
      dsimp only [F]
      rw [Finset.card_sdiff_of_subset hSub, hImCard, Nat.cast_sub]
      rw [← hImCard]; exact Finset.card_le_card hSub
    rw [Finset.sum_congr rfl hFiber, Finset.sum_const, nsmul_eq_mul]

/-- **CONCRETE 1-VERTEX EXTENSION MOMENT & TAIL ON `fullThreeBandKernel` (ZERO `hMomentK`!)**:
    For ANY geometric subset `B ⊆ [0, n)²` (cone, line, strip, sector, cell) and ANY `s : ℕ`:
    ```
      ℙ(k ≤ I ∧ e · (∑ z ∈ B, ∑ j < k, p_step j z) + s ≤ |(ω k).placed ∩ B|) ≤ exp(-s)!
    ```
    Proved directly on `markovPathSpace (fullThreeBandKernel spec)` with ZERO external moment axioms! -/
theorem fullThreeBandKernel_placed_inter_tail {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (rStop : FailureRule (FullProcessState n L_idx) N)
    (p_step : ℕ → (Fin n × Fin n) → ℝ)
    (hp0 : ∀ j < N, ∀ z, 0 ≤ p_step j z)
    (hGoodStep : ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStop ω →
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0) ∧
      (∀ z : Fin n × Fin n,
        (∑ c ∈ spec.A_cur j,
          if z ∈ st.openSet ∩ spec.cellPts c then
            spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
          else 0) ≤ p_step j z))
    (B : Finset (Fin n × Fin n)) {k : ℕ} (hk : k ≤ N) (s : ℕ)
    {M_B : ℝ} (hMBPos : 0 < M_B)
    (hMBGe : (∑ z ∈ B, ∑ j ∈ Finset.range k, p_step j z) ≤ M_B) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
    let I := prefixStop rStop
    μ.probOf (fun ω => k ≤ I ω ∧
        Real.exp 1 * M_B + (s : ℝ) ≤ (((ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∩ B).card : ℝ)) ≤
      Real.exp (-(s : ℝ)) := by
  intro μ I
  let P : (Fin n × Fin n) → ℝ := fun z => ∑ j ∈ Finset.range k, p_step j z
  have hP0 : ∀ z, 0 ≤ P z := fun z =>
    Finset.sum_nonneg fun j hj => hp0 j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk) z
  let X : (Fin (N + 1) → FullProcessState n L_idx) → ℝ := fun ω =>
    (((ω ⟨k, Nat.lt_succ_of_le hk⟩).placed ∩ B).card : ℝ)
  apply thm_pre_ext_markov_tail μ (fun ω => k ≤ I ω) X s hMBPos
  -- Bound `𝔼[1_{k ≤ I ∧ s ≤ X} · (X - s)^s] ≤ 𝔼[1_{k ≤ I} · fallingFactReal X s] ≤ (∑ z ∈ B, P z)^s ≤ M_B^s`!
  have hStep1 :
      μ.expect (fun ω => if k ≤ I ω ∧ (s : ℝ) ≤ X ω then (X ω - (s : ℝ)) ^ s else 0) ≤
      μ.expect (fun ω => if k ≤ I ω then fallingFactReal (X ω) s else 0) := by
    refine μ.expect_mono fun ω => ?_
    by_cases h1 : k ≤ I ω ∧ (s : ℝ) ≤ X ω
    · rw [if_pos h1, if_pos h1.1]
      exact pow_sub_le_fallingFactReal s h1.2
    · rw [if_neg h1]
      by_cases hkI : k ≤ I ω
      · rw [if_pos hkI]
        rw [fallingFactReal_card_eq_card_inj]; exact Nat.cast_nonneg _
      · rw [if_neg hkI]
  let InjB : Finset (Fin s → Fin n × Fin n) :=
    (Finset.univ : Finset (Fin s → Fin n × Fin n)).filter fun f =>
      Function.Injective f ∧ ∀ i : Fin s, f i ∈ B
  have hStep2 :
      μ.expect (fun ω => if k ≤ I ω then fallingFactReal (X ω) s else 0) ≤
      ∑ f ∈ InjB, ∏ i : Fin s, P (f i) := by
    have hExpand : ∀ ω, (if k ≤ I ω then fallingFactReal (X ω) s else 0) =
        ∑ f ∈ InjB,
          if k ≤ I ω ∧ Finset.univ.image f ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed then (1 : ℝ) else 0 := by
      intro ω
      by_cases hkI : k ≤ I ω
      · rw [if_pos hkI]
        dsimp only [X]
        rw [fallingFactReal_card_eq_card_inj]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext f
        simp only [InjB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, hkI,
          Finset.image_subset_iff]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun i => (h2 i).2⟩, fun i _ => (h2 i).1⟩,
               fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun i => ⟨h3 i trivial, h2 i⟩⟩⟩
      · rw [if_neg hkI]
        symm
        exact Finset.sum_eq_zero fun f _ => by rw [if_neg (fun h => hkI h.1)]
    simp_rw [hExpand]
    have hSwap :
        μ.expect (fun ω => ∑ f ∈ InjB,
          if k ≤ I ω ∧ Finset.univ.image f ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed then (1 : ℝ) else 0) =
        ∑ f ∈ InjB, μ.probOf (fun ω => k ≤ I ω ∧ Finset.univ.image f ⊆ (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed) := by
      unfold FinProbSpace.expect FinProbSpace.probOf
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [hSwap]
    refine Finset.sum_le_sum fun f hf => ?_
    have hfInj : Function.Injective f := (Finset.mem_filter.mp hf).2.1
    have hDom := fullThreeBandKernel_placed_subset_prob_le spec rStop p_step hp0 hGoodStep
      k hk (Finset.univ.image f)
    rwa [Finset.prod_image (fun i _ j _ h => hfInj h)] at hDom
  have hStep3 : (∑ f ∈ InjB, ∏ i : Fin s, P (f i)) ≤ (∑ z ∈ B, P z) ^ s := by
    let AllB : Finset (Fin s → Fin n × Fin n) := Fintype.piFinset (fun _ : Fin s => B)
    have hSub : InjB ⊆ AllB := fun f hf =>
      Fintype.mem_piFinset.mpr (Finset.mem_filter.mp hf).2.2
    calc (∑ f ∈ InjB, ∏ i : Fin s, P (f i))
        ≤ ∑ f ∈ AllB, ∏ i : Fin s, P (f i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub (fun f _ _ => Finset.prod_nonneg fun i _ => hP0 (f i))
      _ = ∏ _i : Fin s, (∑ z ∈ B, P z) := by
          rw [Finset.prod_univ_sum]
      _ = (∑ z ∈ B, P z) ^ s := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hPowLe : (∑ z ∈ B, P z) ^ s ≤ M_B ^ s :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun z _ => hP0 z) hMBGe s
  refine le_trans (le_of_eq ?_) (le_trans hStep1 (le_trans hStep2 (le_trans hStep3 hPowLe)))
  unfold FinProbSpace.expect
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : k ≤ I ω ∧ (s : ℝ) ≤ X ω <;> simp [h]

/-! ### 4. Concrete `K`-Vertex Rooted Forest-Injection Peeling (Theorem 3.9 — ZERO `hMomentK`!) -/

/-- A concrete `K`-step rooted forest extension template on `[0, n)²`:
    vertices `0, ..., K-1` are chosen sequentially; given the already-placed prefix
    `prev : (i : Fin K) → i.1 < j.1 → Fin n × Fin n`, vertex `j` must lie in `cand j prev`. -/
structure ConcreteForestTemplate (n K : ℕ) where
  cand : (j : Fin K) → ((i : Fin K) → i.1 < j.1 → Fin n × Fin n) → Finset (Fin n × Fin n)

/-- All valid injective embeddings `φ : Fin K → S` matching `template`. -/
noncomputable def forestEmbeddings {n K : ℕ} (template : ConcreteForestTemplate n K)
    (S : Finset (Fin n × Fin n)) : Finset (Fin K → Fin n × Fin n) :=
  (Finset.univ : Finset (Fin K → Fin n × Fin n)).filter fun φ =>
    Function.Injective φ ∧
    (∀ j : Fin K, φ j ∈ S) ∧
    (∀ j : Fin K, φ j ∈ template.cand j (fun i _ => φ i))

/-- All ordered `s`-tuples of pairwise vertex-disjoint valid embeddings of `template` in `S`. -/
noncomputable def disjointForestTuples {n K : ℕ} (template : ConcreteForestTemplate n K)
    (S : Finset (Fin n × Fin n)) (s : ℕ) : Finset (Fin s → Fin K → Fin n × Fin n) :=
  (Finset.univ : Finset (Fin s → Fin K → Fin n × Fin n)).filter fun Φ =>
    (∀ a : Fin s, Φ a ∈ forestEmbeddings template S) ∧
    (∀ a₁ a₂ : Fin s, a₁ ≠ a₂ → Disjoint (Finset.univ.image (Φ a₁)) (Finset.univ.image (Φ a₂)))

/-- Single-vertex degree of an embedding family `E`: number of embeddings in `E` containing site `v`. -/
noncomputable def embeddingVertexDeg {n K : ℕ} (E : Finset (Fin K → Fin n × Fin n))
    (v : Fin n × Fin n) : ℕ :=
  (E.filter fun φ => ∃ j : Fin K, φ j = v).card

/-- **EXACT GREEDY MAXIMAL VERTEX-DISJOINT SUBFAMILY COVER (`greedy_maximal_disjoint_cover`)**:
    If every lattice point `v` belongs to at most `C_sub` embeddings of `E` (`embeddingVertexDeg E v ≤ C_sub`)
    and `s * K * C_sub ≤ E.card` (with `1 ≤ s`), then there exists a pairwise vertex-disjoint
    subfamily `D ⊆ E` of cardinality `s` (hence at least `s!` ordered disjoint `s`-tuples)! -/
theorem greedy_maximal_disjoint_cover {n K s C_sub : ℕ} (hKPos : 0 < K)
    (E : Finset (Fin K → Fin n × Fin n))
    (hDeg : ∀ v : Fin n × Fin n, embeddingVertexDeg E v ≤ C_sub)
    (hLarge : s * K * C_sub < E.card) :
    ∃ D : Finset (Fin K → Fin n × Fin n),
      D ⊆ E ∧ D.card = s ∧
      ∀ φ₁ ∈ D, ∀ φ₂ ∈ D, φ₁ ≠ φ₂ →
        Disjoint (Finset.univ.image φ₁) (Finset.univ.image φ₂) := by
  -- Pick a cardinality-maximal pairwise vertex-disjoint subfamily `D_max ⊆ E`!
  let isDisj : Finset (Fin K → Fin n × Fin n) → Prop := fun D =>
    ∀ φ₁ ∈ D, ∀ φ₂ ∈ D, φ₁ ≠ φ₂ → Disjoint (Finset.univ.image φ₁) (Finset.univ.image φ₂)
  let DisjFams : Finset (Finset (Fin K → Fin n × Fin n)) :=
    E.powerset.filter isDisj
  have hEmpMem : (∅ : Finset (Fin K → Fin n × Fin n)) ∈ DisjFams :=
    Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset E, fun _ h => absurd h (Finset.notMem_empty _)⟩
  obtain ⟨D_max, hDMaxMem, hDMaxMax⟩ := Finset.exists_max_image DisjFams Finset.card ⟨∅, hEmpMem⟩
  have hDSub : D_max ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hDMaxMem).1
  have hDDisj : isDisj D_max := (Finset.mem_filter.mp hDMaxMem).2
  -- Show `s ≤ D_max.card` by showing every `φ ∈ E` hits `V_D := ⋃_{ψ ∈ D_max} Im(ψ)`!
  have hSLe : s ≤ D_max.card := by
    by_contra hLt
    have hDLt : D_max.card < s := Nat.lt_of_not_ge hLt
    let V_D : Finset (Fin n × Fin n) := D_max.biUnion fun ψ => Finset.univ.image ψ
    have hECover : E ⊆ V_D.biUnion (fun v => E.filter fun φ => ∃ j : Fin K, φ j = v) := by
      intro φ hφE
      -- `φ` must intersect `V_D`, else `insert φ D_max` contradicts maximality of `D_max`!
      have hHit : ∃ v ∈ V_D, ∃ j : Fin K, φ j = v := by
        by_contra hNo; push Not at hNo
        have hNotInD : φ ∉ D_max := by
          intro hIn
          exact hNo (φ ⟨0, hKPos⟩)
            (Finset.mem_biUnion.mpr ⟨φ, hIn, Finset.mem_image.mpr ⟨⟨0, hKPos⟩, Finset.mem_univ _, rfl⟩⟩)
            ⟨0, hKPos⟩ rfl
        have hInsMem : insert φ D_max ∈ DisjFams := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hφE hDSub), ?_⟩
          intro ψ₁ h1 ψ₂ h2 hne
          rcases Finset.mem_insert.mp h1 with rfl | h1D <;> rcases Finset.mem_insert.mp h2 with rfl | h2D
          · exact absurd rfl hne
          · rw [Finset.disjoint_left]; intro v hv1 hv2
            rcases Finset.mem_image.mp hv1 with ⟨j, _, rfl⟩
            exact hNo (ψ₁ j) (Finset.mem_biUnion.mpr ⟨ψ₂, h2D, hv2⟩) j rfl
          · rw [Finset.disjoint_left]; intro v hv1 hv2
            rcases Finset.mem_image.mp hv2 with ⟨j, _, rfl⟩
            exact hNo (ψ₂ j) (Finset.mem_biUnion.mpr ⟨ψ₁, h1D, hv1⟩) j rfl
          · exact hDDisj ψ₁ h1D ψ₂ h2D hne
        have hLe := hDMaxMax (insert φ D_max) hInsMem
        rw [Finset.card_insert_of_notMem hNotInD] at hLe
        omega
      rcases hHit with ⟨v, hvVD, j, hj⟩
      exact Finset.mem_biUnion.mpr ⟨v, hvVD, Finset.mem_filter.mpr ⟨hφE, j, hj⟩⟩
    have hVDCard : V_D.card ≤ D_max.card * K := by
      calc V_D.card
          ≤ ∑ ψ ∈ D_max, (Finset.univ.image ψ).card := Finset.card_biUnion_le
        _ ≤ ∑ _ψ ∈ D_max, K := Finset.sum_le_sum fun ψ _ =>
            le_trans Finset.card_image_le (by rw [Finset.card_univ, Fintype.card_fin])
        _ = D_max.card * K := by rw [Finset.sum_const, smul_eq_mul]
    have hECardLe : E.card ≤ D_max.card * K * C_sub := by
      calc E.card
          ≤ (V_D.biUnion (fun v => E.filter fun φ => ∃ j : Fin K, φ j = v)).card :=
            Finset.card_le_card hECover
        _ ≤ ∑ v ∈ V_D, embeddingVertexDeg E v := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ V_D, C_sub := Finset.sum_le_sum fun v _ => hDeg v
        _ = V_D.card * C_sub := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (D_max.card * K) * C_sub := Nat.mul_le_mul_right C_sub hVDCard
    have hMulLt : D_max.card * K * C_sub ≤ s * K * C_sub :=
      Nat.mul_le_mul_right C_sub (Nat.mul_le_mul_right K hDLt.le)
    omega
  obtain ⟨D, hDSubMax, hDCard⟩ := Finset.exists_subset_card_eq hSLe
  exact ⟨D, Finset.Subset.trans hDSubMax hDSub, hDCard,
    fun φ₁ h1 φ₂ h2 hne => hDDisj φ₁ (hDSubMax h1) φ₂ (hDSubMax h2) hne⟩

/-- **EXACT PEELING SUM FOR A SINGLE `K`-VERTEX TEMPLATE EMBEDDING**:
    Summing `∏ j : Fin K, P (φ j)` over all valid embeddings `φ` matching `template` is bounded by
    `∏ j : Fin K, stepScale j` whenever `∀ j prev, ∑ z ∈ template.cand j prev, P z ≤ stepScale j`! -/
theorem sum_forestTemplate_prod_le {n : ℕ} (hn : 0 < n) (P : (Fin n × Fin n) → ℝ) (hP0 : ∀ z, 0 ≤ P z) :
    ∀ (K : ℕ) (template : ConcreteForestTemplate n K) (stepScale : Fin K → ℝ)
      (hStep : ∀ (j : Fin K) (prev : (i : Fin K) → i.1 < j.1 → Fin n × Fin n),
        (∑ z ∈ template.cand j prev, P z) ≤ stepScale j),
    (∑ φ ∈ (Finset.univ : Finset (Fin K → Fin n × Fin n)).filter
        (fun φ => ∀ j : Fin K, φ j ∈ template.cand j (fun i _ => φ i)),
        ∏ j : Fin K, P (φ j)) ≤
      ∏ j : Fin K, stepScale j
  | 0, template, _, _ => by
    have hEq : ((Finset.univ : Finset (Fin 0 → Fin n × Fin n)).filter
        (fun φ => ∀ j : Fin 0, φ j ∈ template.cand j (fun i _ => φ i))) = Finset.univ := by
      ext φ; simp
    rw [hEq]
    simp
  | K + 1, template, stepScale, hStep => by
    let prevTmpl : ConcreteForestTemplate n K :=
      { cand := fun j prev => template.cand j.castSucc (fun i hi =>
          prev ⟨i.1, lt_trans hi j.2⟩ hi) }
    let A := (Finset.univ : Finset (Fin K → Fin n × Fin n)).filter
      (fun ψ => ∀ j : Fin K, ψ j ∈ prevTmpl.cand j (fun i _ => ψ i))
    let B := (Finset.univ : Finset (Fin (K + 1) → Fin n × Fin n)).filter
      (fun φ => ∀ j : Fin (K + 1), φ j ∈ template.cand j (fun i _ => φ i))
    let F : (Fin K → Fin n × Fin n) → Finset (Fin n × Fin n) := fun ψ =>
      template.cand (Fin.last K) (fun i hi => ψ ⟨i.1, hi⟩)
    have hSumEq :
        (∑ φ ∈ B, ∏ j : Fin (K + 1), P (φ j)) =
        ∑ p ∈ A.sigma F, (∏ j : Fin K, P (p.1 j)) * P p.2 := by
      refine Finset.sum_bij
        (fun φ _ => ⟨fun j : Fin K => φ j.castSucc, φ (Fin.last K)⟩)
        ?_ ?_ ?_ ?_
      · intro φ hφ
        have hMem := (Finset.mem_filter.mp hφ).2
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, ?_⟩
        · exact hMem j.castSucc
        · exact hMem (Fin.last K)
      · intro φ₁ _ φ₂ _ hEq
        have h1 : (fun j : Fin K => φ₁ j.castSucc) = (fun j : Fin K => φ₂ j.castSucc) :=
          congrArg Sigma.fst hEq
        have h2 : φ₁ (Fin.last K) = φ₂ (Fin.last K) := by
          have := congrArg Sigma.snd hEq; simpa using this
        funext j; exact Fin.lastCases h2 (fun i => congrFun h1 i) j
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hpA, hpF⟩
        have hPrev := (Finset.mem_filter.mp hpA).2
        refine ⟨Fin.snoc (α := fun _ => Fin n × Fin n) p.1 p.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, ?_⟩
        · refine Fin.lastCases ?_ (fun i => ?_) j
          · have hEqF : (fun (i : Fin (K + 1)) (hi : i.1 < (Fin.last K).1) =>
                  Fin.snoc (α := fun _ => Fin n × Fin n) p.1 p.2 i) =
                (fun (i : Fin (K + 1)) (hi : i.1 < (Fin.last K).1) => p.1 ⟨i.1, hi⟩) := by
              funext i hi
              have hEq : Fin.snoc (α := fun _ => Fin n × Fin n) p.1 p.2 i =
                  Fin.snoc (α := fun _ => Fin n × Fin n) p.1 p.2 (⟨i.1, hi⟩ : Fin K).castSucc :=
                congrArg (Fin.snoc (α := fun _ => Fin n × Fin n) p.1 p.2) (Fin.ext rfl)
              rw [hEq, Fin.snoc_castSucc]
            rw [Fin.snoc_last, hEqF]
            exact hpF
          · have hEqF : (fun (i₁ : Fin (K + 1)) (hi₁ : i₁.1 < i.castSucc.1) =>
                  Fin.snoc (α := fun _ => Fin n × Fin n) p.1 p.2 i₁) =
                (fun (i₁ : Fin (K + 1)) (hi₁ : i₁.1 < i.castSucc.1) => p.1 ⟨i₁.1, lt_trans hi₁ i.2⟩) := by
              funext i₁ hi₁
              have hEq : Fin.snoc (α := fun _ => Fin n × Fin n) p.1 p.2 i₁ =
                  Fin.snoc (α := fun _ => Fin n × Fin n) p.1 p.2 (⟨i₁.1, lt_trans hi₁ i.2⟩ : Fin K).castSucc :=
                congrArg (Fin.snoc (α := fun _ => Fin n × Fin n) p.1 p.2) (Fin.ext rfl)
              rw [hEq, Fin.snoc_castSucc]
            rw [Fin.snoc_castSucc, hEqF]
            exact hPrev i
        · refine Sigma.ext (funext fun j => by simp) (by simp)
      · intro φ _
        rw [Fin.prod_univ_castSucc]
    rw [hSumEq, Finset.sum_sigma, Fin.prod_univ_castSucc]
    have hLastNN : 0 ≤ stepScale (Fin.last K) :=
      le_trans (Finset.sum_nonneg fun z _ => hP0 z)
        (hStep (Fin.last K) (fun _ _ => (⟨0, hn⟩, ⟨0, hn⟩)))
    have hIH := sum_forestTemplate_prod_le hn P hP0 K prevTmpl (fun j => stepScale j.castSucc)
      (fun j prev => hStep j.castSucc (fun i hi => prev ⟨i.1, lt_trans hi j.2⟩ hi))
    calc (∑ ψ ∈ A, ∑ z ∈ F ψ, (∏ j : Fin K, P (ψ j)) * P z)
        = ∑ ψ ∈ A, (∏ j : Fin K, P (ψ j)) * (∑ z ∈ F ψ, P z) :=
          Finset.sum_congr rfl fun ψ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ ψ ∈ A, (∏ j : Fin K, P (ψ j)) * stepScale (Fin.last K) :=
          Finset.sum_le_sum fun ψ _ => mul_le_mul_of_nonneg_left
            (hStep (Fin.last K) (fun i hi => ψ ⟨i.1, hi⟩))
            (Finset.prod_nonneg fun j _ => hP0 (ψ j))
      _ = (∑ ψ ∈ A, ∏ j : Fin K, P (ψ j)) * stepScale (Fin.last K) := (Finset.sum_mul ..).symm
      _ ≤ (∏ j : Fin K, stepScale j.castSucc) * stepScale (Fin.last K) :=
          mul_le_mul_of_nonneg_right hIH hLastNN

/-- **EXACT `s`-TH DISJOINT-TUPLE PEELING MOMENT ON `fullThreeBandKernel` (ZERO `hMomentK`!)**:
    Directly from `fullThreeBandKernel_placed_subset_prob_le` + `sum_forestTemplate_prod_le`:
    ```
      𝔼[1_{k ≤ I} · |disjointForestTuples template (ω k).placed s|] ≤ (∏ j : Fin K, stepScale j)^s!
    ``` -/
theorem fullThreeBandKernel_disjointForestTuples_expect_le
    {n N K : ℕ} (hn : 0 < n) {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (rStop : FailureRule (FullProcessState n L_idx) N)
    (p_step : ℕ → (Fin n × Fin n) → ℝ)
    (hp0 : ∀ j < N, ∀ z, 0 ≤ p_step j z)
    (hGoodStep : ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStop ω →
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0) ∧
      (∀ z : Fin n × Fin n,
        (∑ c ∈ spec.A_cur j,
          if z ∈ st.openSet ∩ spec.cellPts c then
            spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
          else 0) ≤ p_step j z))
    (template : ConcreteForestTemplate n K) {k : ℕ} (hk : k ≤ N) (s : ℕ)
    (stepScale : Fin K → ℝ)
    (hStep : ∀ (j : Fin K) (prev : (i : Fin K) → i.1 < j.1 → Fin n × Fin n),
      (∑ z ∈ template.cand j prev, ∑ t ∈ Finset.range k, p_step t z) ≤ stepScale j) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
    let I := prefixStop rStop
    μ.expect (fun ω => if k ≤ I ω then
        ((disjointForestTuples template (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed s).card : ℝ) else 0) ≤
      (∏ j : Fin K, stepScale j) ^ s := by
  intro μ I
  let P : (Fin n × Fin n) → ℝ := fun z => ∑ t ∈ Finset.range k, p_step t z
  have hP0 : ∀ z, 0 ≤ P z := fun z =>
    Finset.sum_nonneg fun t ht => hp0 t (lt_of_lt_of_le (Finset.mem_range.mp ht) hk) z
  let ValidSingle : Finset (Fin K → Fin n × Fin n) :=
    (Finset.univ : Finset (Fin K → Fin n × Fin n)).filter fun φ =>
      ∀ j : Fin K, φ j ∈ template.cand j (fun i _ => φ i)
  let ValidDisj : Finset (Fin s → Fin K → Fin n × Fin n) :=
    (Finset.univ : Finset (Fin s → Fin K → Fin n × Fin n)).filter fun Φ =>
      (∀ a : Fin s, Function.Injective (Φ a) ∧ ∀ j : Fin K, Φ a j ∈ template.cand j (fun i _ => Φ a i)) ∧
      (∀ a₁ a₂ : Fin s, a₁ ≠ a₂ → Disjoint (Finset.univ.image (Φ a₁)) (Finset.univ.image (Φ a₂)))
  have hExpand : ∀ ω,
      (if k ≤ I ω then ((disjointForestTuples template (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed s).card : ℝ) else 0) =
      ∑ Φ ∈ ValidDisj,
        if k ≤ I ω ∧ (Finset.univ.biUnion fun a : Fin s => Finset.univ.image (Φ a)) ⊆
            (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed
        then (1 : ℝ) else 0 := by
    intro ω
    by_cases hkI : k ≤ I ω
    · rw [if_pos hkI, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext Φ
      simp only [disjointForestTuples, forestEmbeddings, ValidDisj, Finset.mem_filter,
        Finset.mem_univ, true_and, hkI, Finset.biUnion_subset_iff_forall_subset,
        Finset.image_subset_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨fun a => ⟨(h1 a).1, (h1 a).2.2⟩, h2⟩, fun a _ j _ => (h1 a).2.1 j⟩,
             fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun a => ⟨(h1 a).1, fun j => h3 a trivial j trivial, (h1 a).2⟩, h2⟩⟩
    · rw [if_neg hkI]; symm
      exact Finset.sum_eq_zero fun Φ _ => by rw [if_neg (fun h => hkI h.1)]
  simp_rw [hExpand]
  have hSwap :
      μ.expect (fun ω => ∑ Φ ∈ ValidDisj,
        if k ≤ I ω ∧ (Finset.univ.biUnion fun a : Fin s => Finset.univ.image (Φ a)) ⊆
            (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed then (1 : ℝ) else 0) =
      ∑ Φ ∈ ValidDisj,
        μ.probOf (fun ω => k ≤ I ω ∧
          (Finset.univ.biUnion fun a : Fin s => Finset.univ.image (Φ a)) ⊆
            (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed) := by
    unfold FinProbSpace.expect FinProbSpace.probOf
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Φ _ => Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  rw [hSwap]
  have hEach : ∀ Φ ∈ ValidDisj,
      μ.probOf (fun ω => k ≤ I ω ∧
        (Finset.univ.biUnion fun a : Fin s => Finset.univ.image (Φ a)) ⊆
          (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed) ≤
      ∏ a : Fin s, ∏ j : Fin K, P (Φ a j) := by
    intro Φ hΦ
    rcases (Finset.mem_filter.mp hΦ).2 with ⟨hSing, hDisj⟩
    have hDom := fullThreeBandKernel_placed_subset_prob_le spec rStop p_step hp0 hGoodStep
      k hk (Finset.univ.biUnion fun a : Fin s => Finset.univ.image (Φ a))
    have hProdEq :
        (∏ z ∈ (Finset.univ.biUnion fun a : Fin s => Finset.univ.image (Φ a)), P z) =
        ∏ a : Fin s, ∏ j : Fin K, P (Φ a j) := by
      rw [Finset.prod_biUnion (fun a₁ _ a₂ _ hne => hDisj a₁ a₂ hne)]
      refine Finset.prod_congr rfl fun a _ =>
        Finset.prod_image (fun j₁ _ j₂ _ h => (hSing a).1 h)
    rwa [hProdEq] at hDom
  let AllValid : Finset (Fin s → Fin K → Fin n × Fin n) := Fintype.piFinset (fun _ : Fin s => ValidSingle)
  have hSubAll : ValidDisj ⊆ AllValid := fun Φ hΦ =>
    Fintype.mem_piFinset.mpr fun a =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hΦ).2.1 a).2⟩
  have hSingleLe := sum_forestTemplate_prod_le hn P hP0 K template stepScale hStep
  have hSingleNN : 0 ≤ ∑ φ ∈ ValidSingle, ∏ j : Fin K, P (φ j) :=
    Finset.sum_nonneg fun φ _ => Finset.prod_nonneg fun j _ => hP0 (φ j)
  calc (∑ Φ ∈ ValidDisj, _)
      ≤ ∑ Φ ∈ ValidDisj, ∏ a : Fin s, ∏ j : Fin K, P (Φ a j) := Finset.sum_le_sum hEach
    _ ≤ ∑ Φ ∈ AllValid, ∏ a : Fin s, ∏ j : Fin K, P (Φ a j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubAll
          (fun Φ _ _ => Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun j _ => hP0 (Φ a j))
    _ = ∏ _a : Fin s, (∑ φ ∈ ValidSingle, ∏ j : Fin K, P (φ j)) := by
        rw [Finset.prod_univ_sum]
    _ = (∑ φ ∈ ValidSingle, ∏ j : Fin K, P (φ j)) ^ s := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (∏ j : Fin K, stepScale j) ^ s := pow_le_pow_left₀ hSingleNN hSingleLe s

/-- **COMPLETE ASSUMPTION-FREE THEOREM 3.9 `K`-VERTEX FOREST PEELING TAIL ON `fullThreeBandKernel`
    (ZERO `hMomentK` HYPOTHESIS!)**:
    Combines `greedy_maximal_disjoint_cover`, `fullThreeBandKernel_disjointForestTuples_expect_le`,
    and `pow_self_le_exp_mul_factorial` to prove:
    For ANY `K ≥ 1`, ANY `s ≥ 1`, ANY `C_sub : ℕ`, and ANY `ConcreteForestTemplate n K`:
    ```
      ℙ(k ≤ I ∧ (∀ v, vertexDeg (forestEmbeddings (ω k).placed) v ≤ C_sub) ∧
          s * K * C_sub < |forestEmbeddings template (ω k).placed|)
        ≤ (e · (∏ j : Fin K, stepScale j) / s)^s!
    ```
    In particular, choosing `s ≥ e² · (∏ j : Fin K, stepScale j)` gives `≤ exp(-s)`! -/
theorem fullThreeBandKernel_forest_peeling_tail
    {n N K : ℕ} (hn : 0 < n) (hKPos : 0 < K) {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (rStop : FailureRule (FullProcessState n L_idx) N)
    (p_step : ℕ → (Fin n × Fin n) → ℝ)
    (hp0 : ∀ j < N, ∀ z, 0 ≤ p_step j z)
    (hGoodStep : ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStop ω →
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0) ∧
      (∀ z : Fin n × Fin n,
        (∑ c ∈ spec.A_cur j,
          if z ∈ st.openSet ∩ spec.cellPts c then
            spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
          else 0) ≤ p_step j z))
    (template : ConcreteForestTemplate n K) {k : ℕ} (hk : k ≤ N)
    {s : ℕ} (hsPos : 0 < s) (C_sub : ℕ)
    (stepScale : Fin K → ℝ)
    (hStep : ∀ (j : Fin K) (prev : (i : Fin K) → i.1 < j.1 → Fin n × Fin n),
      (∑ z ∈ template.cand j prev, ∑ t ∈ Finset.range k, p_step t z) ≤ stepScale j) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
    let I := prefixStop rStop
    μ.probOf (fun ω =>
        k ≤ I ω ∧
        (∀ v : Fin n × Fin n, embeddingVertexDeg (forestEmbeddings template (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed) v ≤ C_sub) ∧
        s * K * C_sub < (forestEmbeddings template (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed).card) ≤
      (Real.exp 1 * (∏ j : Fin K, stepScale j) / (s : ℝ)) ^ s := by
  intro μ I
  have hsRPos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hsPos
  have hFactPos : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
  -- On the bad event, `greedy_maximal_disjoint_cover` gives a disjoint subfamily `D` of size `s`,
  -- whose `s!` bijections `Fin s ≃ D` all lie in `disjointForestTuples`!
  have hPoint : ∀ ω,
      (s.factorial : ℝ) *
        (if k ≤ I ω ∧
          (∀ v, embeddingVertexDeg (forestEmbeddings template (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed) v ≤ C_sub) ∧
          s * K * C_sub < (forestEmbeddings template (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed).card
         then (1 : ℝ) else 0) ≤
      (if k ≤ I ω then ((disjointForestTuples template (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed s).card : ℝ) else 0) := by
    intro ω
    by_cases hEv : k ≤ I ω ∧
        (∀ v, embeddingVertexDeg (forestEmbeddings template (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed) v ≤ C_sub) ∧
        s * K * C_sub < (forestEmbeddings template (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed).card
    · rw [if_pos hEv, mul_one, if_pos hEv.1]
      rcases greedy_maximal_disjoint_cover hKPos
          (forestEmbeddings template (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed)
          hEv.2.1 hEv.2.2 with ⟨D, hDSub, hDCard, hDDisj⟩
      -- Every injective map `g : Fin s → D` yields a distinct element of `disjointForestTuples`!
      have hCardGe : s.factorial ≤ (disjointForestTuples template (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed s).card := by
        let InjD : Finset (Fin s → Fin K → Fin n × Fin n) :=
          (Finset.univ : Finset (Fin s → Fin K → Fin n × Fin n)).filter fun Φ =>
            Function.Injective Φ ∧ ∀ a : Fin s, Φ a ∈ D
        have hSub : InjD ⊆ disjointForestTuples template (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed s := by
          intro Φ hΦ
          rcases (Finset.mem_filter.mp hΦ).2 with ⟨hInj, hInD⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => hDSub (hInD a),
            fun a₁ a₂ hne => hDDisj (Φ a₁) (hInD a₁) (Φ a₂) (hInD a₂) (fun h => hne (hInj h))⟩
        have hInjCard : (InjD.card : ℝ) = (s.factorial : ℝ) := by
          have hFF := (fallingFactReal_card_eq_card_inj D s).symm
          rw [hDCard] at hFF
          have hFFFact : ∀ m : ℕ, fallingFactReal (m : ℝ) m = (m.factorial : ℝ) := by
            intro m
            -- Actually prove `fallingFactReal (m : ℝ) r = m! / (m - r)!` or simply directly on `m`!
            have hGen : ∀ r ≤ m, fallingFactReal (m : ℝ) r * ((m - r).factorial : ℝ) = (m.factorial : ℝ) := by
              intro r
              induction r with
              | zero => intro _; simp [fallingFactReal]
              | succ r ihr =>
                intro hr
                unfold fallingFactReal
                have hr' : r ≤ m := Nat.le_of_succ_le hr
                have hSubEq : m - r = (m - (r + 1)) + 1 := by omega
                have hFac : ((m - r).factorial : ℝ) = (((m - r) : ℕ) : ℝ) * ((m - (r + 1)).factorial : ℝ) := by
                  rw [hSubEq, Nat.factorial_succ, Nat.cast_mul]
                have hCastSub : (m : ℝ) - (r : ℝ) = ((m - r : ℕ) : ℝ) := (Nat.cast_sub hr').symm
                rw [mul_assoc, hCastSub, ← hFac]
                exact ihr hr'
            have := hGen m le_rfl
            simpa using this
          rw [hFFFact s] at hFF
          exact hFF
        have hInjNat : InjD.card = s.factorial := by exact_mod_cast hInjCard
        rw [← hInjNat]
        exact Finset.card_le_card hSub
      exact_mod_cast hCardGe
    · rw [if_neg hEv, mul_zero]
      split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
  have hMom := fullThreeBandKernel_disjointForestTuples_expect_le hn spec rStop p_step hp0 hGoodStep
    template hk s stepScale hStep
  let BadEv : (Fin (N + 1) → FullProcessState n L_idx) → Prop := fun ω =>
    k ≤ I ω ∧
    (∀ v, embeddingVertexDeg (forestEmbeddings template (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed) v ≤ C_sub) ∧
    s * K * C_sub < (forestEmbeddings template (ω ⟨k, Nat.lt_succ_of_le hk⟩).placed).card
  have hExpLe : (s.factorial : ℝ) * μ.probOf BadEv ≤ (∏ j : Fin K, stepScale j) ^ s := by
    have hL : (s.factorial : ℝ) * μ.probOf BadEv =
        μ.expect (fun ω => (s.factorial : ℝ) * (if BadEv ω then (1 : ℝ) else 0)) := by
      unfold FinProbSpace.probOf FinProbSpace.expect
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : BadEv ω
      · simp [h, mul_comm]
      · simp [h]
    rw [hL]
    exact le_trans (μ.expect_mono hPoint) hMom
  have hDiv := (le_div_iff₀' hFactPos).mpr hExpLe
  have hProdNN : 0 ≤ ∏ j : Fin K, stepScale j :=
    Finset.prod_nonneg fun j _ =>
      le_trans (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun t ht =>
        hp0 t (lt_of_lt_of_le (Finset.mem_range.mp ht) hk) z)
        (hStep j (fun _ _ => (⟨0, hn⟩, ⟨0, hn⟩)))
  have hStirl := pow_self_le_exp_mul_factorial s
  have hInv : 1 / (s.factorial : ℝ) ≤ (Real.exp 1 / (s : ℝ)) ^ s := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_div_iff₀ hFactPos (pow_pos hsRPos s)]
    simpa [one_mul, mul_comm] using hStirl
  calc μ.probOf _
      ≤ (∏ j : Fin K, stepScale j) ^ s / (s.factorial : ℝ) := hDiv
    _ = (∏ j : Fin K, stepScale j) ^ s * (1 / (s.factorial : ℝ)) := by ring
    _ ≤ (∏ j : Fin K, stepScale j) ^ s * (Real.exp 1 / (s : ℝ)) ^ s :=
        mul_le_mul_of_nonneg_left hInv (pow_nonneg hProdNN s)
    _ = (Real.exp 1 * (∏ j : Fin K, stepScale j) / (s : ℝ)) ^ s := by
        rw [← mul_pow]; congr 1; ring

end NoThreeInLine.Closure
