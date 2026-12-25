import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import NoThreeInLine.Defs
import NoThreeInLine.Process.ThreeBandProcess
import NoThreeInLine.Closure.StoppingTimes
import NoThreeInLine.Closure.MainTheorem

/-!
# Concrete `M = 400` Lattice Process Instantiation & Proved No-Abort Bridge (`ConcreteM400Witness`)

Takes the next concrete step toward eliminating abstract witness parameters in `PaperMainTarget`:
1. **Concrete `400 × 400` Macro-Cell Partition (`M400Cell`, `m400CellPts`)**: partitions `[0, n)²`
   into pairwise-disjoint macro-grid cells `(400 * x / n, 400 * y / n)` (`m400CellPts_disjoint`,
   `m400CellPts_cover`);
2. **Concrete Finite Band-1 Line Index (`Band1LineIdx n R0`)**: canonically oriented primitive
   directions `1 ≤ r_∞(d) ≤ R0` paired with lattice intercepts `ξ ∈ [-2 R0 n, 2 R0 n]`, with
   proved `Fintype` instance and collinearity (`band1Line_collinear`);
3. **Concrete Normalized Cell-Weight Specification (`mkM400LatticeSpec`)**: builds a genuine
   `ThreeBandSpec n M400Cell (Band1LineIdx n R0)` via `mkLatticeThreeBandSpec` with proved
   nonnegativity (`hp0`) and sum-to-one (`hpSum`);
4. **Proved Support-Level No-Abort Theorem (`fullThreeBandKernel_noAbort_of_I_emptyActive`)**:
   proves directly from `fullThreeBandTrans` that along EVERY positive-probability trajectory of
   `fullThreeBandKernel`, if every active cell `c ∈ A_cur k` stays nonempty (`I_emptyActive > N`),
   then the process CANNOT abort (`(ω (Fin.last N)).aborted = false`)! This eliminates `hNoAbort`
   as an external assumption from the realization interface;
5. **Exact Remaining Tail Obligations (`ConcreteM400TailObligations`)**: reduces `PaperMainTarget`
   (and Theorem 1.4's `1 - o(1)` completion probability) solely to the concrete four first-failure
   tail probabilities on the `M = 400` three-band lattice Markov kernel.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Process NoThreeInLine.Prob

/-! ### 1. Concrete `400 × 400` Macro-Cell Partition of `[0, n)²` -/

/-- Concrete `400 × 400` macro-cell index matching `cert_M400_g2.5.txt`. -/
abbrev M400Cell := Fin 400 × Fin 400

/-- Concrete lattice-point set `[0, n)² ∩ n C` assigned to macro-cell `c = (u, v) ∈ Fin 400 × Fin 400`. -/
def m400CellPts (n : ℕ) (c : M400Cell) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => 400 * p.1.1 / n = c.1.1 ∧ 400 * p.2.1 / n = c.2.1

/-- Distinct `M = 400` macro-cells are pairwise disjoint subsets of `[0, n)²`. -/
theorem m400CellPts_disjoint (n : ℕ) {c₁ c₂ : M400Cell} (hne : c₁ ≠ c₂) :
    Disjoint (m400CellPts n c₁) (m400CellPts n c₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  have h₁ := (Finset.mem_filter.mp hp₁).2
  have h₂ := (Finset.mem_filter.mp hp₂).2
  apply hne
  exact Prod.ext (Fin.ext (h₁.1.symm.trans h₂.1)) (Fin.ext (h₁.2.symm.trans h₂.2))

/-- For every `n ≥ 1`, every lattice point `p ∈ [0, n)²` belongs to a unique `M = 400` macro-cell. -/
theorem m400CellPts_cover {n : ℕ} (hn : 0 < n) (p : Fin n × Fin n) :
    ∃! c : M400Cell, p ∈ m400CellPts n c := by
  have hxLt : 400 * p.1.1 / n < 400 :=
    (Nat.div_lt_iff_lt_mul hn).mpr (by have := p.1.2; omega)
  have hyLt : 400 * p.2.1 / n < 400 :=
    (Nat.div_lt_iff_lt_mul hn).mpr (by have := p.2.2; omega)
  refine ⟨(⟨400 * p.1.1 / n, hxLt⟩, ⟨400 * p.2.1 / n, hyLt⟩), ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl, rfl⟩
  · intro c hc
    have hEq := (Finset.mem_filter.mp hc).2
    exact Prod.ext (Fin.ext hEq.1.symm) (Fin.ext hEq.2.symm)

/-! ### 2. Concrete Finite Band-1 Lattice Line Index (`Band1LineIdx n R0`) -/

/-- Canonical primitive Band-1 direction predicate: `1 ≤ r_∞(d) ≤ R0`, `gcd(|d₁|, |d₂|) = 1`,
    and canonical half-plane orientation `d₁ > 0 ∨ (d₁ = 0 ∧ d₂ > 0)`. -/
def isBand1Dir (R0 : ℕ) (d : ℤ × ℤ) : Prop :=
  IsPrimitiveVec d ∧ 1 ≤ rInfVec d ∧ rInfVec d ≤ R0 ∧ (0 < d.1 ∨ (d.1 = 0 ∧ 0 < d.2))

/-- Concrete finite index set of all Band-1 lattice lines meeting `[0, n)²` at height cutoff `R0`. -/
noncomputable def band1LineFinset (n R0 : ℕ) : Finset ((ℤ × ℤ) × ℤ) :=
  let rI : ℤ := (R0 : ℤ)
  let bI : ℤ := 2 * (R0 : ℤ) * (n : ℤ)
  (((Finset.Icc (-rI) rI ×ˢ Finset.Icc (-rI) rI).filter (isBand1Dir R0)) ×ˢ Finset.Icc (-bI) bI)

/-- Concrete Band-1 line index type with automatic `Fintype` instance. -/
abbrev Band1LineIdx (n R0 : ℕ) := { x // x ∈ band1LineFinset n R0 }

/-- Primitive direction vector of a concrete Band-1 line index. -/
def Band1LineIdx.dir {n R0 : ℕ} (l : Band1LineIdx n R0) : ℤ × ℤ := l.1.1

/-- Lattice intercept `ξ = d₁ y - d₂ x` of a concrete Band-1 line index. -/
def Band1LineIdx.intercept {n R0 : ℕ} (l : Band1LineIdx n R0) : ℤ := l.1.2

lemma Band1LineIdx.dir_ne_zero {n R0 : ℕ} (l : Band1LineIdx n R0) : l.dir ≠ (0, 0) := by
  have hMem := l.2
  unfold band1LineFinset at hMem
  have hDir : isBand1Dir R0 l.1.1 :=
    (Finset.mem_filter.mp (Finset.mem_product.mp hMem).1).2
  intro h0
  rcases hDir.2.2.2 with h1 | ⟨_, h2⟩
  · change l.1.1 = (0, 0) at h0
    rw [h0] at h1; omega
  · change l.1.1 = (0, 0) at h0
    rw [h0] at h2; omega

/-- Any three points on the lattice line indexed by `l : Band1LineIdx n R0` are genuinely `Collinear`. -/
theorem band1Line_collinear {n R0 : ℕ} (l : Band1LineIdx n R0)
    {p q r : Fin n × Fin n}
    (hp : p ∈ latticeLinePts l.dir l.intercept)
    (hq : q ∈ latticeLinePts l.dir l.intercept)
    (hr : r ∈ latticeLinePts l.dir l.intercept) :
    Collinear (toZ p) (toZ q) (toZ r) :=
  collinear_of_mem_latticeLinePts l.dir_ne_zero hp hq hr

/-! ### 3. Concrete `M = 400` Three-Band Lattice Specification Constructor -/

/-- Builds a concrete `ThreeBandSpec n M400Cell (Band1LineIdx n R0)` from nonnegative integer
    stage cell weights `cellWeight k c` with positive total weight over `A_cur k`, wiring
    `cellPts := m400CellPts n`, `linePts := latticeLinePts`, and `isBand2Triple := isLatticeBand2Triple R0 RB2`! -/
noncomputable def mkM400LatticeSpec (n R0 RB2 : ℕ)
    (A_cur : ℕ → Finset M400Cell)
    (cellWeight : ℕ → M400Cell → ℕ)
    (hWeightPos : ∀ k, 0 < ∑ c ∈ A_cur k, cellWeight k c)
    (targetRate : ℕ → Band1LineIdx n R0 → ℝ)
    (livePts : ℕ → Finset (Fin n × Fin n))
    (hLowMax : ℕ → ℝ) (pSub : ℕ → (Fin n × Fin n) → ℝ) :
    ThreeBandSpec n M400Cell (Band1LineIdx n R0) :=
  mkLatticeThreeBandSpec n R0 RB2
    A_cur
    (fun k c => (cellWeight k c : ℝ) / ((∑ c' ∈ A_cur k, cellWeight k c' : ℕ) : ℝ))
    (fun k c _ => by positivity)
    (fun k => by
      have hPos : (0 : ℝ) < ((∑ c' ∈ A_cur k, cellWeight k c' : ℕ) : ℝ) := by
        exact_mod_cast hWeightPos k
      rw [← Finset.sum_div]
      have hCast : (∑ c ∈ A_cur k, (cellWeight k c : ℝ)) =
          ((∑ c' ∈ A_cur k, cellWeight k c' : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hCast, div_self hPos.ne'])
    (m400CellPts n)
    Band1LineIdx.dir Band1LineIdx.intercept
    targetRate livePts hLowMax pSub

/-! ### 4. Proved Support-Level No-Abort Theorem on `fullThreeBandKernel` -/

/-- **One-Step Non-Abort Preservation (`fullThreeBandTrans_not_aborted_of_active_nonempty`)**:
    Whenever `st.aborted = false` and EVERY active cell `c ∈ spec.A_cur k` contains at least one
    open site (`(st.openSet ∩ spec.cellPts c).card ≠ 0`), EVERY positive-probability successor
    `next` under `fullThreeBandTrans spec k st next` satisfies `next.aborted = false`! -/
theorem fullThreeBandTrans_not_aborted_of_active_nonempty {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st next : FullProcessState n L_idx)
    (hNotAb : st.aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (hPos : 0 < fullThreeBandTrans spec k st next) :
    next.aborted = false := by
  unfold fullThreeBandTrans at hPos
  rw [hNotAb] at hPos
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
  have hNe0 : (st.openSet ∩ spec.cellPts c).card ≠ 0 := hNonempty c hc
  simp only [hNe0, ↓reduceIte] at hcPos
  obtain ⟨w, _, hwPos⟩ : ∃ w ∈ st.openSet ∩ spec.cellPts c,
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
    have hFacNN : 0 ≤ spec.pCell k c * (1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) :=
      mul_nonneg (spec.hp0 k c hc) (by positivity)
    have hLe0 : spec.pCell k c * ((1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
        ∑ w ∈ st.openSet ∩ spec.cellPts c,
          ∑ virtCoins : L_idx → Bool,
            bernWeight (pVirtOfState spec k st) virtCoins *
              ∑ thinCoins : (Fin n × Fin n) → Bool,
                bernWeight (pThinOfState spec k st) thinCoins *
                  (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then (1 : ℝ) else 0)) ≤ 0 := by
      rw [← mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos hFacNN hSumW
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
    exact absurd hvPos (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hvNN hSumT))
  have hNextEq : next = stepFromCoins spec.linePts st w virtCoins thinCoins := by
    by_contra hne
    simp only [hne, ↓reduceIte, mul_zero] at htPos
    exact lt_irrefl 0 htPos
  rw [hNextEq]
  rfl

/-- Concrete first-empty-active-cell stopping time `I_emptyActive`: the first step `k < N`
    at which some active cell `c ∈ spec.A_cur k` has `0` open sites (or `N + 1` if none). -/
noncomputable def I_emptyActive {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (ω : Fin (N + 1) → FullProcessState n L_idx) : ℕ :=
  if h : ∃ k : Fin N, ∃ c ∈ spec.A_cur k.1, ((ω k.castSucc).openSet ∩ spec.cellPts c).card = 0 then
    ((Finset.univ.filter fun k : Fin N =>
        ∃ c ∈ spec.A_cur k.1, ((ω k.castSucc).openSet ∩ spec.cellPts c).card = 0).min'
      (by rcases h with ⟨k, hk⟩; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)).1
  else
    N + 1

lemma active_nonempty_of_lt_I_emptyActive {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hGt : N < I_emptyActive spec ω) :
    ∀ k : Fin N, ∀ c ∈ spec.A_cur k.1, ((ω k.castSucc).openSet ∩ spec.cellPts c).card ≠ 0 := by
  intro k c hc h0
  have hEx : ∃ k' : Fin N, ∃ c' ∈ spec.A_cur k'.1, ((ω k'.castSucc).openSet ∩ spec.cellPts c').card = 0 :=
    ⟨k, c, hc, h0⟩
  unfold I_emptyActive at hGt
  rw [dif_pos hEx] at hGt
  have hLtN : ((Finset.univ.filter fun k' : Fin N =>
      ∃ c' ∈ spec.A_cur k'.1, ((ω k'.castSucc).openSet ∩ spec.cellPts c').card = 0).min'
    (by rcases hEx with ⟨k', hk'⟩; exact ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ k', hk'⟩⟩)).1 < N :=
    Fin.isLt _
  omega

/-- **Proved Support-Level No-Abort Theorem (`fullThreeBandKernel_noAbort_of_I_emptyActive`)**:
    Along EVERY trajectory `ω` with strictly positive probability under `fullThreeBandKernel spec`,
    `N < I_emptyActive spec ω` unconditionally implies `(ω (Fin.last N)).aborted = false`! -/
theorem fullThreeBandKernel_noAbort_of_I_emptyActive {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hProbPos : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω)
    (hGt : N < I_emptyActive spec ω) :
    (ω (Fin.last N)).aborted = false := by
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
  have hNonempty := active_nonempty_of_lt_I_emptyActive spec ω hGt
  have hInd : ∀ (j : ℕ) (hj : j ≤ N), (ω ⟨j, Nat.lt_succ_of_le hj⟩).aborted = false := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := rfl
      rw [h0, hInit]; rfl
    | succ k ih =>
      intro hk
      have hkLt : k < N := Nat.lt_of_succ_le hk
      let kf : Fin N := ⟨k, hkLt⟩
      exact fullThreeBandTrans_not_aborted_of_active_nonempty spec k _ _
        (ih (Nat.le_of_lt hkLt)) (hNonempty kf) (hStepPos kf)
  exact hInd N le_rfl

/-- **Proved Abort-Probability Reduction (`prob_abort_le_prob_I_emptyActive`)**:
    On `fullThreeBandKernel spec`, the abort probability at step `N` is bounded unconditionally
    by `ℙ(I_emptyActive spec ≤ N)` — ZERO external `hNoAbort` hypothesis needed! -/
theorem prob_abort_le_prob_I_emptyActive {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N
    μ.probOf (fun ω => (ω (Fin.last N)).aborted = true) ≤
      μ.probOf (fun ω => I_emptyActive spec ω ≤ N) := by
  intro μ
  unfold FinProbSpace.probOf
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hAb : (ω (Fin.last N)).aborted = true
  · by_cases hPos : 0 < μ.prob ω
    · have hLe : I_emptyActive spec ω ≤ N := by
        by_contra hGt; push Not at hGt
        have hF := fullThreeBandKernel_noAbort_of_I_emptyActive spec ω hPos hGt
        rw [hF] at hAb; cases hAb
      simp [hAb, hLe]
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω)
      simp [h0]
  · by_cases hLe : I_emptyActive spec ω ≤ N
    · simpa [hAb, hLe] using μ.prob_nonneg ω
    · simp [hAb, hLe]

/-! ### 5. Exact Remaining Tail Obligations on the Concrete `M = 400` Lattice Kernel -/

/-- **Concrete `M = 400` Four-Tail Obligation Interface (`ConcreteM400TailObligations`)**:
    Fixes the concrete cell type `M400Cell = Fin 400 × Fin 400`, concrete cell partition
    `m400CellPts`, concrete finite Band-1 line index `Band1LineIdx n R0`, concrete lattice-line
    and Band-2 predicates via `mkM400LatticeSpec`, and **eliminates `hNoAbort`** via the proved
    theorem `prob_abort_le_prob_I_emptyActive`! The ONLY remaining proof obligations to obtain
    an unconditional Lean kernel proof of `PaperMainTarget` are:
    1. Instantiating the concrete `M = 400` stage weights & rates (`A_cur, cellWeight, targetRate, ...`);
    2. Defining the four stopping times `(I_ext, I_glo, I_con, I_stk)` with `I_glo ≤ I_emptyActive`;
    3. Proving that the four first-failure tail probabilities sum to `o(1)` as `n → ∞`. -/
structure ConcreteM400TailObligations where
  R0 : ℕ
  RB2 : ℕ → ℕ
  A_cur : ∀ n : ℕ, ℕ → Finset M400Cell
  cellWeight : ∀ n : ℕ, ℕ → M400Cell → ℕ
  hWeightPos : ∀ n k, 0 < ∑ c ∈ A_cur n k, cellWeight n k c
  targetRate : ∀ n : ℕ, ℕ → Band1LineIdx n R0 → ℝ
  livePts : ∀ n : ℕ, ℕ → Finset (Fin n × Fin n)
  hLowMax : ∀ n : ℕ, ℕ → ℝ
  pSub : ∀ n : ℕ, ℕ → (Fin n × Fin n) → ℝ
  I_ext : ∀ (n : ℕ), (Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (Band1LineIdx n R0)) → ℕ
  I_glo : ∀ (n : ℕ), (Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (Band1LineIdx n R0)) → ℕ
  I_con : ∀ (n : ℕ), (Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (Band1LineIdx n R0)) → ℕ
  I_stk : ∀ (n : ℕ), (Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (Band1LineIdx n R0)) → ℕ
  /-- `I_glo` triggers no later than the first step where an active cell loses its last open site. -/
  hGloCoversEmpty : ∀ (n : ℕ) (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (Band1LineIdx n R0)),
    I_glo n ω ≤ I_emptyActive
      (mkM400LatticeSpec n R0 (RB2 n) (A_cur n) (cellWeight n) (hWeightPos n)
        (targetRate n) (livePts n) (hLowMax n) (pSub n)) ω
  /-- The four first-failure tail probabilities on the concrete `M = 400` kernel tend to `0` as `n → ∞`. -/
  hTailsTendsto :
    ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n ≥ N_ε,
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := mkM400LatticeSpec n R0 (RB2 n) (A_cur n) (cellWeight n) (hWeightPos n)
        (targetRate n) (livePts n) (hLowMax n) (pSub n)
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (Band1LineIdx n R0)) N
      let I := globalStop (I_ext n) (I_glo n) (I_con n) (I_stk n)
      μ.probOf (fun ω => I_ext n ω ≤ N ∧ I_ext n ω = I ω) +
      μ.probOf (fun ω => I_glo n ω ≤ N ∧ I_glo n ω = I ω) +
      μ.probOf (fun ω => I_con n ω ≤ N ∧ I_con n ω = I ω) +
      μ.probOf (fun ω => I_stk n ω ≤ N ∧ I_stk n ω = I ω) < ε

/-- **Theorem 1.4 (`1 - o(1)` Completion Probability on Concrete `M = 400` Lattice Kernel)**:
    Eliminates `hNoAbort` completely via `prob_abort_le_prob_I_emptyActive`! -/
theorem thm_realization_prob_one_of_concreteM400 (W : ConcreteM400TailObligations) :
    ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n ≥ N_ε,
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := mkM400LatticeSpec n W.R0 (W.RB2 n) (W.A_cur n) (W.cellWeight n) (W.hWeightPos n)
        (W.targetRate n) (W.livePts n) (W.hLowMax n) (W.pSub n)
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (Band1LineIdx n W.R0)) N
      1 - ε < 1 - μ.probOf (fun ω => (ω (Fin.last N)).aborted = true) := by
  intro ε hε
  obtain ⟨N_ε, hN_ε⟩ := W.hTailsTendsto ε hε
  refine ⟨N_ε, fun n hn => ?_⟩
  set N := Nat.floor (certMass * (n : ℝ))
  let spec := mkM400LatticeSpec n W.R0 (W.RB2 n) (W.A_cur n) (W.cellWeight n) (W.hWeightPos n)
    (W.targetRate n) (W.livePts n) (W.hLowMax n) (W.pSub n)
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (Band1LineIdx n W.R0)) N
  have hAbLeEmpty := prob_abort_le_prob_I_emptyActive (N := N) spec
  have hEmptyLeI : μ.probOf (fun ω => I_emptyActive spec ω ≤ N) ≤
      μ.probOf (fun ω => globalStop (W.I_ext n) (W.I_glo n) (W.I_con n) (W.I_stk n) ω ≤ N) := by
    apply μ.probOf_mono
    intro ω hE
    exact le_trans (globalStop_le_glo (W.I_ext n) (W.I_glo n) (W.I_con n) (W.I_stk n) ω)
      (le_trans (W.hGloCoversEmpty n ω) hE)
  have hUnion := prob_globalStop_le_union μ (W.I_ext n) (W.I_glo n) (W.I_con n) (W.I_stk n) N
  have hTail := hN_ε n hn
  linarith

/-- **Direct Reduction from `ConcreteM400TailObligations` to Verbatim `PaperMainTarget`**:
    Proves `PaperMainTarget` (`∃ N, ∀ n ≥ N, ∃ S, GeneralPosition S ∧ 150003 * n ≤ 100000 * S.card`)
    directly from the concrete `M = 400` three-band lattice process with ZERO `hNoAbort` assumption! -/
theorem paperMainTarget_of_concreteM400 (W : ConcreteM400TailObligations) :
    PaperMainTarget := by
  obtain ⟨N1, hN1⟩ := thm_realization_prob_one_of_concreteM400 W 1 zero_lt_one
  refine ⟨max N1 6000000, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn6 : 6000000 ≤ n := le_trans (le_max_right _ _) hn
  set N := Nat.floor (certMass * (n : ℝ))
  let spec := mkM400LatticeSpec n W.R0 (W.RB2 n) (W.A_cur n) (W.cellWeight n) (W.hWeightPos n)
    (W.targetRate n) (W.livePts n) (W.hLowMax n) (W.pSub n)
  have hProb := hN1 n hn1
  have hAbort : (markovPathSpace (fullThreeBandKernel spec) (initFullState n (Band1LineIdx n W.R0)) N).probOf
      (fun ω => (ω (Fin.last N)).aborted = true) < 1 := by linarith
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

/-! ### 6. Paper-Faithful Refined Macro-Polygon Partition (`PaperRefinedCell`) & Proved `I_glo ≤ I_emptyActive` -/

/-- Exact Section 4.1 canonical Band-1 primitive direction predicate (`sec4_process_odes.tex:41`):
    canonical representatives are `(1, 0)`, `(0, 1)`, and primitive `(q, p)` with `p > 0`, `q ≠ 0`,
    and `1 ≤ r_∞(q, p) ≤ R0`. -/
def isPaperBand1Dir (R0 : ℕ) (d : ℤ × ℤ) : Prop :=
  (1 ≤ R0 ∧ (d = (1, 0) ∨ d = (0, 1))) ∨
  (IsPrimitiveVec d ∧ 1 ≤ rInfVec d ∧ rInfVec d ≤ R0 ∧ 0 < d.2 ∧ d.1 ≠ 0)

/-- Finite index of exact Section 4.1 canonical Band-1 directions `D_{≤ R_0}`. -/
noncomputable def paperBand1DirFinset (R0 : ℕ) : Finset (ℤ × ℤ) :=
  let rI : ℤ := (R0 : ℤ)
  (Finset.Icc (-rI) rI ×ˢ Finset.Icc (-rI) rI).filter (isPaperBand1Dir R0)

abbrev PaperBand1DirIdx (R0 : ℕ) := { d : ℤ × ℤ // d ∈ paperBand1DirFinset R0 }

/-- Exact Section 4.1 unnormalized integer intercept functional `n * ξ_d(x/n, y/n)` (`sec4_process_odes.tex:43`):
    - `ξ_{(1,0)}(x, y) = y`;
    - `ξ_{(0,1)}(x, y) = x`;
    - `ξ_{(q,p)}(x, y) = p * x - q * y` (`p > 0, q ≠ 0`, NO division by `r_∞(d)`!). -/
def paperBand1InterceptInt (d : ℤ × ℤ) (x y : ℤ) : ℤ :=
  if d = (1, 0) then y
  else if d = (0, 1) then x
  else d.2 * x - d.1 * y

/-- Exact Section 2.1 / 4.1 Phase-1 horizontal slice assignment (`K_1 = 10000` horizontal slices of
    height `3 / 80000` on `y ∈ [0, 3/8)`): returns `some j` (`j : Fin 10000`) when `8 * y < 3 * n`,
    and `none` when `8 * y ≥ 3 * n` (`y / n ≥ 3 / 8`). -/
def phase1HorizSlice {n : ℕ} (hn : 0 < n) (p : Fin n × Fin n) : Option (Fin 10000) :=
  if h : 8 * p.2.1 < 3 * n then
    some ⟨(80000 * p.2.1) / (3 * n), by
      have h3n : 0 < 3 * n := by omega
      exact (Nat.div_lt_iff_lt_mul h3n).mpr (by omega)⟩
  else
    none

/-- **Paper-Faithful Refined Macro-Polygon Cell (`PaperRefinedCell R0`)**:
    Captures the EXACT common refinement of Section 4.1 / Definition 4.1 (distinguishing the paper's
    actual process from the coarse `Fin 400 × Fin 400` grid skeleton `M400Cell`):
    1. `coarseCell : Fin 400 × Fin 400` (the `M = 400` 594-stage Phase-2 grid);
    2. `phase1Slice : Option (Fin 10000)` (the `K_1 = 10000` Phase-1 HORIZONTAL slices of height
       `3 / 80000` on `y ∈ [0, 3/8)`, `none` on `y ≥ 3/8`);
    3. `band1Band : PaperBand1DirIdx R0 → ℤ` (exact Section 4.1 half-open intercept band
       `I_{d, b} = [b / M_dir, (b + 1) / M_dir)` via Euclidean floor `⌊M_dir * ξ_d(x/n, y/n)⌋`). -/
structure PaperRefinedCell (R0 : ℕ) where
  coarseCell : M400Cell
  phase1Slice : Option (Fin 10000)
  band1Band : PaperBand1DirIdx R0 → ℤ

/-- Assigns each lattice point `p ∈ [0, n)²` (`n ≥ 1`, `M_dir ∈ 80000 * ℕ`) to its unique Section 4.1 cell. -/
noncomputable def paperRefinedCellOfPt {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    (p : Fin n × Fin n) : PaperRefinedCell R0 where
  coarseCell :=
    (⟨400 * p.1.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr (by have := p.1.2; omega)⟩,
     ⟨400 * p.2.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr (by have := p.2.2; omega)⟩)
  phase1Slice := phase1HorizSlice hn p
  band1Band := fun d =>
    Int.ediv (paperBand1InterceptInt d.1 (p.1.1 : ℤ) (p.2.1 : ℤ) * (M_dir : ℤ)) (n : ℤ)

/-- Lattice-point set belonging to refined macro-polygon cell `c : PaperRefinedCell R0`. -/
noncomputable def paperRefinedCellPts {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    (c : PaperRefinedCell R0) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => paperRefinedCellOfPt hn R0 M_dir p = c

/-- Regression test matching Section 2.1 & 4.1 verbatim:
    1. At `n = 80000`, `(0, 0)` lies in Phase-1 horizontal slice `0` and `(0, 3)` lies in slice `1`;
    2. For `d = (2, 1)` at `(x, y) = (1, 0)` (normalized `(1/2, 0)` at `n = 2`), `ξ_{(2,1)} = 1/2`
       (`paperBand1InterceptInt (2, 1) 1 0 = 1`), `ξ_{(0,1)}(x,y) = x`, `ξ_{(1,0)}(x,y) = y`,
       and `ξ_{(1,1)}(x,y) = x - y`. -/
theorem paperRefined_section41_regression :
    let hn80k : 0 < (80000 : ℕ) := by decide
    phase1HorizSlice hn80k (⟨0, by decide⟩, ⟨0, by decide⟩) = some ⟨0, by decide⟩ ∧
    phase1HorizSlice hn80k (⟨0, by decide⟩, ⟨3, by decide⟩) = some ⟨1, by decide⟩ ∧
    paperBand1InterceptInt (2, 1) 1 0 = 1 ∧
    paperBand1InterceptInt (0, 1) 5 7 = 5 ∧
    paperBand1InterceptInt (1, 0) 5 7 = 7 ∧
    paperBand1InterceptInt (1, 1) 5 7 = -2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Distinct refined macro-polygon cells are pairwise disjoint. -/
theorem paperRefinedCellPts_disjoint {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    {c₁ c₂ : PaperRefinedCell R0} (hne : c₁ ≠ c₂) :
    Disjoint (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

/-- Every lattice point `p ∈ [0, n)²` belongs to a unique refined macro-polygon cell. -/
theorem paperRefinedCellPts_cover {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    (p : Fin n × Fin n) :
    ∃! c : PaperRefinedCell R0, p ∈ paperRefinedCellPts hn R0 M_dir c := by
  refine ⟨paperRefinedCellOfPt hn R0 M_dir p, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩
  · intro c hc
    exact (Finset.mem_filter.mp hc).2.symm

/-- Every refined macro-polygon cell is a strict refinement (subset) of its parent `M = 400` grid cell. -/
theorem paperRefinedCellPts_subset_m400 {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    (c : PaperRefinedCell R0) :
    paperRefinedCellPts hn R0 M_dir c ⊆ m400CellPts n c.coarseCell := by
  intro p hp
  have hEq : paperRefinedCellOfPt hn R0 M_dir p = c := (Finset.mem_filter.mp hp).2
  have hCoarse : (paperRefinedCellOfPt hn R0 M_dir p).coarseCell = c.coarseCell :=
    congrArg PaperRefinedCell.coarseCell hEq
  unfold m400CellPts
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_, ?_⟩
  · exact congrArg (fun x : M400Cell => x.1.1) hCoarse
  · exact congrArg (fun x : M400Cell => x.2.1) hCoarse

/-- Finite index set of exact Section 4.1 Band-1 lattice lines `(d, ξ_paper)` meeting `[0, n)²`
    at height cutoff `R0`, using canonical directions `paperBand1DirFinset R0` and unnormalized
    integer intercepts `ξ_paper = n * ξ_d(x/n, y/n) ∈ [-2 R0 n, 2 R0 n]`. -/
noncomputable def paperBand1LineFinset (n R0 : ℕ) : Finset ((ℤ × ℤ) × ℤ) :=
  let bI : ℤ := 2 * (R0 : ℤ) * (n : ℤ)
  paperBand1DirFinset R0 ×ˢ Finset.Icc (-bI) bI

/-- Exact Section 4.1 Band-1 line index type with automatic `Fintype` instance. -/
abbrev PaperBand1LineIdx (n R0 : ℕ) := { x // x ∈ paperBand1LineFinset n R0 }

/-- Canonical Section 4.1 primitive direction vector of a paper Band-1 line index. -/
def PaperBand1LineIdx.dir {n R0 : ℕ} (l : PaperBand1LineIdx n R0) : ℤ × ℤ := l.1.1

/-- Membership proof that `l.dir` lies in `paperBand1DirFinset R0`. -/
lemma PaperBand1LineIdx.dir_mem {n R0 : ℕ} (l : PaperBand1LineIdx n R0) :
    l.dir ∈ paperBand1DirFinset R0 :=
  (Finset.mem_product.mp l.2).1

/-- Canonical Section 4.1 direction packaged as `PaperBand1DirIdx R0`. -/
def PaperBand1LineIdx.dirIdx {n R0 : ℕ} (l : PaperBand1LineIdx n R0) : PaperBand1DirIdx R0 :=
  ⟨l.dir, l.dir_mem⟩

/-- Unnormalized Section 4.1 integer intercept `ξ_paper = n * ξ_d(x/n, y/n)`. -/
def PaperBand1LineIdx.paperIntercept {n R0 : ℕ} (l : PaperBand1LineIdx n R0) : ℤ := l.1.2

/-- Corresponding intercept `ξ_lat = d.1 * y - d.2 * x` for `latticeLinePts l.dir ξ_lat`:
    equals `+paperIntercept` for `d = (1, 0)` (where `d.1 * y - d.2 * x = y`) and `-paperIntercept`
    for `d = (0, 1)` (`-x`) and all diagonal/skew `(q, p)` with `p > 0, q ≠ 0` (`q y - p x = -(p x - q y)`). -/
def PaperBand1LineIdx.toLatticeIntercept {n R0 : ℕ} (l : PaperBand1LineIdx n R0) : ℤ :=
  if l.dir = (1, 0) then l.paperIntercept else -l.paperIntercept

lemma PaperBand1LineIdx.dir_ne_zero {n R0 : ℕ} (l : PaperBand1LineIdx n R0) : l.dir ≠ (0, 0) := by
  have hDir : isPaperBand1Dir R0 l.dir := (Finset.mem_filter.mp l.dir_mem).2
  intro h0
  rcases hDir with ⟨_, h10 | h01⟩ | ⟨_, _, _, hpPos, _⟩
  · rw [h0] at h10; cases h10
  · rw [h0] at h01; cases h01
  · rw [h0] at hpPos; omega

/-- Exact equivalence between membership in `latticeLinePts l.dir l.toLatticeIntercept` and the
    Section 4.1 unnormalized intercept equation `paperBand1InterceptInt l.dir x y = l.paperIntercept`. -/
theorem paperBand1Line_mem_iff {n R0 : ℕ} (l : PaperBand1LineIdx n R0) (p : Fin n × Fin n) :
    p ∈ latticeLinePts l.dir l.toLatticeIntercept ↔
      paperBand1InterceptInt l.dir (p.1 : ℤ) (p.2 : ℤ) = l.paperIntercept := by
  unfold latticeLinePts PaperBand1LineIdx.toLatticeIntercept paperBand1InterceptInt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h10 : l.dir = (1, 0)
  · simp [h10]
  · by_cases h01 : l.dir = (0, 1)
    · rw [if_neg h10, if_neg h10, h01, if_pos rfl]
      constructor <;> intro h <;> linarith
    · simp only [h10, h01, ↓reduceIte]
      constructor <;> intro h <;> linarith

/-- Any three lattice points on a Section 4.1 Band-1 line `l : PaperBand1LineIdx n R0` are `Collinear`. -/
theorem paperBand1Line_collinear {n R0 : ℕ} (l : PaperBand1LineIdx n R0)
    {p q r : Fin n × Fin n}
    (hp : p ∈ latticeLinePts l.dir l.toLatticeIntercept)
    (hq : q ∈ latticeLinePts l.dir l.toLatticeIntercept)
    (hr : r ∈ latticeLinePts l.dir l.toLatticeIntercept) :
    Collinear (toZ p) (toZ q) (toZ r) :=
  collinear_of_mem_latticeLinePts l.dir_ne_zero hp hq hr

/-- Exact alignment between Section 4.1 `PaperRefinedCell` intercept bands and `PaperBand1LineIdx`:
    if a lattice point `p` lies on Band-1 line `l` and belongs to refined cell `c`, then `c`'s
    intercept band in direction `l.dirIdx` is literally `⌊M_dir * l.paperIntercept / n⌋`. -/
theorem paperRefinedCellPts_band_eq_on_line {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    (l : PaperBand1LineIdx n R0) (c : PaperRefinedCell R0) {p : Fin n × Fin n}
    (hpLine : p ∈ latticeLinePts l.dir l.toLatticeIntercept)
    (hpCell : p ∈ paperRefinedCellPts hn R0 M_dir c) :
    c.band1Band l.dirIdx = Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ) := by
  have hEqCell : paperRefinedCellOfPt hn R0 M_dir p = c := (Finset.mem_filter.mp hpCell).2
  have hInt : paperBand1InterceptInt l.dir (p.1 : ℤ) (p.2 : ℤ) = l.paperIntercept :=
    (paperBand1Line_mem_iff l p).mp hpLine
  rw [← hEqCell]
  change Int.ediv (paperBand1InterceptInt l.dir (p.1.1 : ℤ) (p.2.1 : ℤ) * (M_dir : ℤ)) (n : ℤ) =
    Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
  rw [hInt]

/-- Concrete `ThreeBandSpec` constructor on the Section 4.1 refined polygon partition `PaperRefinedCell R0`
    and Section 4.1 canonical Band-1 line index `PaperBand1LineIdx n R0`. -/
noncomputable def mkPaperRefinedLatticeSpec {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (A_cur : ℕ → Finset (PaperRefinedCell R0))
    (cellWeight : ℕ → PaperRefinedCell R0 → ℕ)
    (hWeightPos : ∀ k, 0 < ∑ c ∈ A_cur k, cellWeight k c)
    (targetRate : ℕ → PaperBand1LineIdx n R0 → ℝ)
    (livePts : ℕ → Finset (Fin n × Fin n))
    (hLowMax : ℕ → ℝ)
    (pSub : ℕ → (Fin n × Fin n) → ℝ) :
    ThreeBandSpec n (PaperRefinedCell R0) (PaperBand1LineIdx n R0) :=
  mkLatticeThreeBandSpec n R0 RB2
    A_cur
    (fun k c => (cellWeight k c : ℝ) / ((∑ c' ∈ A_cur k, cellWeight k c' : ℕ) : ℝ))
    (fun k c _ => by positivity)
    (fun k => by
      have hPos : (0 : ℝ) < ((∑ c' ∈ A_cur k, cellWeight k c' : ℕ) : ℝ) := by
        exact_mod_cast hWeightPos k
      rw [← Finset.sum_div]
      have hCast : (∑ c ∈ A_cur k, (cellWeight k c : ℝ)) =
          ((∑ c' ∈ A_cur k, cellWeight k c' : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hCast, div_self hPos.ne'])
    (paperRefinedCellPts hn R0 M_dir)
    PaperBand1LineIdx.dir PaperBand1LineIdx.toLatticeIntercept
    targetRate livePts hLowMax pSub

/-- **Concrete Open-Count Lower-Bound Global Stopping Time (`I_glo_openLowerBound`)**:
    First step `k < N` where some active cell `c ∈ spec.A_cur k` drops below a positive lower
    envelope `q_lo k c > 0` (`((ω k).openSet ∩ spec.cellPts c).card < q_lo k c`), or `N + 1` if none. -/
noncomputable def I_glo_openLowerBound {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (q_lo : ℕ → C → ℝ)
    (ω : Fin (N + 1) → FullProcessState n L_idx) : ℕ :=
  let bad := (Finset.univ : Finset (Fin N)).filter fun k =>
    ∃ c ∈ spec.A_cur k.1, (((ω k.castSucc).openSet ∩ spec.cellPts c).card : ℝ) < q_lo k.1 c
  if h : bad.Nonempty then (bad.min' h).1 else N + 1

/-- **Proved Covering of Active-Cell Emptiness (`I_glo_openLowerBound_le_I_emptyActive`)**:
    Whenever every active cell has a strictly positive lower bound `0 < q_lo k c`, ANY trajectory
    where an active cell empties triggers `I_glo_openLowerBound` AT OR BEFORE `I_emptyActive`!
    This **eliminates `hGloCoversEmpty` as an external assumption**! -/
theorem I_glo_openLowerBound_le_I_emptyActive {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (q_lo : ℕ → C → ℝ)
    (hPos : ∀ k c, c ∈ spec.A_cur k → 0 < q_lo k c)
    (ω : Fin (N + 1) → FullProcessState n L_idx) :
    I_glo_openLowerBound spec q_lo ω ≤ I_emptyActive spec ω := by
  unfold I_glo_openLowerBound I_emptyActive
  dsimp only
  set badGlo := (Finset.univ : Finset (Fin N)).filter fun k =>
    ∃ c ∈ spec.A_cur k.1, (((ω k.castSucc).openSet ∩ spec.cellPts c).card : ℝ) < q_lo k.1 c
  set badEmp := (Finset.univ : Finset (Fin N)).filter fun k =>
    ∃ c ∈ spec.A_cur k.1, ((ω k.castSucc).openSet ∩ spec.cellPts c).card = 0
  have hSub : badEmp ⊆ badGlo := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨c, hcA, hZero⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, c, hcA, ?_⟩
    rw [hZero, Nat.cast_zero]
    exact hPos k.1 c hcA
  by_cases hG : badGlo.Nonempty
  · rw [dif_pos hG]
    by_cases hE : ∃ k : Fin N, ∃ c ∈ spec.A_cur k.1, ((ω k.castSucc).openSet ∩ spec.cellPts c).card = 0
    · rw [dif_pos hE]
      have hEmpMem : badEmp.Nonempty := by
        rcases hE with ⟨k, hk⟩
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      exact Fin.le_iff_val_le_val.mp (Finset.min'_le badGlo (badEmp.min' hEmpMem) (hSub (Finset.min'_mem badEmp hEmpMem)))
    · rw [dif_neg hE]
      exact Nat.le_succ_of_le (Nat.le_of_lt (badGlo.min' hG).2)
  · rw [dif_neg hG]
    have hNoE : ¬ ∃ k : Fin N, ∃ c ∈ spec.A_cur k.1, ((ω k.castSucc).openSet ∩ spec.cellPts c).card = 0 := by
      rintro ⟨k, hk⟩
      exact hG ⟨k, hSub (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)⟩
    rw [dif_neg hNoE]

/-- **Exact Minimal Remaining Obligations on the Section 4.1 Refined Process (`ConcretePaperProcessTailObligations`)**:
    Instantiates `PaperRefinedCell R0` (matching Section 2.1 horizontal Phase-1 slices + `M = 400`
    grid + Section 4.1 intercept bands) and **eliminates BOTH `hNoAbort` AND `hGloCoversEmpty`** via
    the proved theorems `prob_abort_le_prob_I_emptyActive` and `I_glo_openLowerBound_le_I_emptyActive`!
    Honest boundary: constructing a concrete inhabitant of this structure inside Lean still requires
    connecting the full 594-stage certificate schedule (`A_cur, cellWeight, targetRate, pSub, q_lo`)
    and formalizing the Sections 3–8 probabilistic tail proof (`hTailsTendsto`) directly on
    `fullThreeBandKernel`. -/
structure ConcretePaperProcessTailObligations where
  R0 : ℕ
  M_dir : ℕ
  RB2 : ℕ → ℕ
  A_cur : ∀ _n : ℕ, ℕ → Finset (PaperRefinedCell R0)
  cellWeight : ∀ _n : ℕ, ℕ → PaperRefinedCell R0 → ℕ
  hWeightPos : ∀ n k, 0 < ∑ c ∈ A_cur n k, cellWeight n k c
  targetRate : ∀ n : ℕ, ℕ → PaperBand1LineIdx n R0 → ℝ
  livePts : ∀ n : ℕ, ℕ → Finset (Fin n × Fin n)
  hLowMax : ∀ _n : ℕ, ℕ → ℝ
  pSub : ∀ n : ℕ, ℕ → (Fin n × Fin n) → ℝ
  q_lo : ∀ _n : ℕ, ℕ → PaperRefinedCell R0 → ℝ
  hqLoPos : ∀ n k c, c ∈ A_cur n k → 0 < q_lo n k c
  I_ext : ∀ (n : ℕ), (Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℕ
  I_glo_extra : ∀ (n : ℕ), (Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℕ
  I_con : ∀ (n : ℕ), (Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℕ
  I_stk : ∀ (n : ℕ), (Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℕ
  hTailsTendsto :
    ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n ≥ N_ε, (hn : 0 < n) →
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := mkPaperRefinedLatticeSpec hn R0 M_dir (RB2 n) (A_cur n) (cellWeight n) (hWeightPos n)
        (targetRate n) (livePts n) (hLowMax n) (pSub n)
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let I_glo := fun ω => min (I_glo_openLowerBound spec (q_lo n) ω) (I_glo_extra n ω)
      let I := globalStop (I_ext n) I_glo (I_con n) (I_stk n)
      μ.probOf (fun ω => I_ext n ω ≤ N ∧ I_ext n ω = I ω) +
      μ.probOf (fun ω => I_glo ω ≤ N ∧ I_glo ω = I ω) +
      μ.probOf (fun ω => I_con n ω ≤ N ∧ I_con n ω = I ω) +
      μ.probOf (fun ω => I_stk n ω ≤ N ∧ I_stk n ω = I ω) < ε

/-- **Theorem 1.4 (`1 - o(1)` Completion Probability on the Section 4.1 Refined Process)**:
    Uses ZERO external `hNoAbort` AND ZERO external `hGloCoversEmpty` assumptions! -/
theorem thm_realization_prob_one_of_paperRefined (W : ConcretePaperProcessTailObligations) :
    ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n ≥ N_ε, (hn : 0 < n) →
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := mkPaperRefinedLatticeSpec hn W.R0 W.M_dir (W.RB2 n) (W.A_cur n) (W.cellWeight n) (W.hWeightPos n)
        (W.targetRate n) (W.livePts n) (W.hLowMax n) (W.pSub n)
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n W.R0)) N
      1 - ε < 1 - μ.probOf (fun ω => (ω (Fin.last N)).aborted = true) := by
  intro ε hε
  obtain ⟨N_ε, hN_ε⟩ := W.hTailsTendsto ε hε
  refine ⟨N_ε, fun n hn hnPos => ?_⟩
  set N := Nat.floor (certMass * (n : ℝ))
  let spec := mkPaperRefinedLatticeSpec hnPos W.R0 W.M_dir (W.RB2 n) (W.A_cur n) (W.cellWeight n) (W.hWeightPos n)
    (W.targetRate n) (W.livePts n) (W.hLowMax n) (W.pSub n)
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n W.R0)) N
  let I_glo := fun ω => min (I_glo_openLowerBound spec (W.q_lo n) ω) (W.I_glo_extra n ω)
  have hAbLeEmpty := prob_abort_le_prob_I_emptyActive (N := N) spec
  have hEmptyLeI : μ.probOf (fun ω => I_emptyActive spec ω ≤ N) ≤
      μ.probOf (fun ω => globalStop (W.I_ext n) I_glo (W.I_con n) (W.I_stk n) ω ≤ N) := by
    apply μ.probOf_mono
    intro ω hE
    have hSpecA : ∀ k c, c ∈ spec.A_cur k → 0 < W.q_lo n k c := fun k c hc => W.hqLoPos n k c hc
    have hGloLe : I_glo ω ≤ I_emptyActive spec ω :=
      le_trans (min_le_left _ _) (I_glo_openLowerBound_le_I_emptyActive spec (W.q_lo n) hSpecA ω)
    exact le_trans (globalStop_le_glo (W.I_ext n) I_glo (W.I_con n) (W.I_stk n) ω)
      (le_trans hGloLe hE)
  have hUnion := prob_globalStop_le_union μ (W.I_ext n) I_glo (W.I_con n) (W.I_stk n) N
  have hTail := hN_ε n hn hnPos
  linarith

/-- **Direct Reduction from Section 4.1 Refined Process Obligations to Verbatim `PaperMainTarget`**! -/
theorem paperMainTarget_of_paperRefined (W : ConcretePaperProcessTailObligations) :
    PaperMainTarget := by
  obtain ⟨N1, hN1⟩ := thm_realization_prob_one_of_paperRefined W 1 zero_lt_one
  refine ⟨max N1 6000000, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn6 : 6000000 ≤ n := le_trans (le_max_right _ _) hn
  have hnPos : 0 < n := by omega
  set N := Nat.floor (certMass * (n : ℝ))
  let spec := mkPaperRefinedLatticeSpec hnPos W.R0 W.M_dir (W.RB2 n) (W.A_cur n) (W.cellWeight n) (W.hWeightPos n)
    (W.targetRate n) (W.livePts n) (W.hLowMax n) (W.pSub n)
  have hProb := hN1 n hn1 hnPos
  have hAbort : (markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n W.R0)) N).probOf
      (fun ω => (ω (Fin.last N)).aborted = true) < 1 := by linarith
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
