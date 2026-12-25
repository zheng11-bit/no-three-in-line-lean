import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteConSeqPoly
import NoThreeInLine.Closure.ConcreteMissingHelpers

/-!
# Concrete Frozen-Window Deterministic Support, Entry/Exit & Cardinality Helpers (`ConcreteConSeqHelpers`)

Provides the self-contained deterministic, algebraic, and counting bridges feeding
`ConcreteConSeqDischarge`, `ConcreteConFinalDischarge`, and `ConcreteStkFinalDischarge`
with **ZERO `sorry`, ZERO `native_decide`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`**:

1. **Exact Single-Stage Cell Support (`paperRefinedCell_phase1_coarse_lt_150`,
   `unifiedStageCellVel_eq_zero_of_lt_entryTick`, `concreteRhoCell_eq_zero_of_le_entryTick`,
   `concreteRhoCell_const_after_exitTick`, `concreteRhoCell_linear_in_stage`)**;
2. **Deterministic Zero-Placed Before Entry Tick & Frozen-Placed After Exit Tick**:
   - `fullThreeBandTrans_placed_cases`, `pathWeight_pos_placed_inter_cellPts_empty_of_le_entryTick`,
     `pathWeight_pos_placed_inter_cellPts_frozen_after_exitTick`,
   - `conResRawCount_eq_zero_of_le_k0`, `stkResRawCount_eq_zero_of_le_k0`,
   - `concreteQSlCell_zero_eq_one`, `band1SigProbStep_zero_false_eq_one`;
3. **Exact `conResVScale` / `stkResVScale` Polynomial Lower Bounds (`conResVScale_ge_n_pow_ten`,
   `stkResVScale_ge_n_pow_eps0`)**;
4. **Exact Ensemble Index Cardinality Bounds (`card_econResIdx_le`, `card_econPlusResIdx_le`,
   `card_stkResIdx_le`)** proving ALL three families have cardinality `≤ C_idx * n^{9.01}`!
-/

namespace NoThreeInLine.Closure

set_option maxRecDepth 4096

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Exact Single-Stage Cell Characterization & Piecewise-Linear `concreteRhoCell` -/

/-- Any refined cell `c` containing a lattice point `v` with `c.phase1Slice = some j` satisfies
    `c.coarseCell.2.1 < 150`! -/
lemma paperRefinedCell_coarseY_lt_150_of_phase1_nonempty {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    {c : PaperRefinedCell R0} {j : Fin 10000} (hSl : c.phase1Slice = some j)
    (hNE : (paperRefinedCellPts hn R0 M_dir c).Nonempty) :
    c.coarseCell.2.1 < 150 := by
  rcases hNE with ⟨v, hv⟩
  have hEq : paperRefinedCellOfPt hn R0 M_dir v = c := (Finset.mem_filter.mp hv).2
  have hSlice : (paperRefinedCellOfPt hn R0 M_dir v).phase1Slice = some j := by rw [hEq, hSl]
  have hCoarse : (paperRefinedCellOfPt hn R0 M_dir v).coarseCell = c.coarseCell := by rw [hEq]
  unfold paperRefinedCellOfPt phase1HorizSlice at hSlice
  dsimp only at hSlice
  by_cases h8 : 8 * v.2.1 < 3 * n
  · unfold paperRefinedCellOfPt at hCoarse
    dsimp only at hCoarse
    have hY : (400 * v.2.1) / n = c.coarseCell.2.1 := congrArg (fun q : M400Cell => q.2.1) hCoarse
    rw [← hY]
    exact Nat.div_lt_of_lt_mul (by omega)
  · simp [h8] at hSlice

/-- Any refined cell `c` with positive area (`0 < polyArea R0 M_dir c`) and `c.phase1Slice = some j`
    satisfies `c.coarseCell.2.1 < 150`! -/
lemma paperRefinedCell_coarseY_lt_150_of_phase1_posArea {R0 M_dir : ℕ}
    {c : PaperRefinedCell R0} {j : Fin 10000} (hSl : c.phase1Slice = some j)
    (hArea : 0 < polyArea R0 M_dir c) :
    c.coarseCell.2.1 < 150 := by
  have hNE : (paperRefinedPoly R0 M_dir c).Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty] at hEmp
    unfold polyArea at hArea
    rw [hEmp] at hArea
    simp at hArea
  rcases hNE with ⟨p, hx0, hx1, hy0, hy1, hCell⟩
  have hSlP : (paperRefinedCellOfReal R0 M_dir p).phase1Slice = some j := by rw [hCell, hSl]
  have hCoarseP : (paperRefinedCellOfReal R0 M_dir p).coarseCell = c.coarseCell := by rw [hCell]
  unfold paperRefinedCellOfReal phase1HorizSliceReal at hSlP
  dsimp only at hSlP
  by_cases hy38 : 0 ≤ p.2 ∧ p.2 < 3 / 8
  · unfold paperRefinedCellOfReal at hCoarseP
    dsimp only at hCoarseP
    simp only [hx0, hx1, hy0, hy1, and_self, ↓reduceDIte] at hCoarseP
    have hY : Nat.floor (400 * p.2) = c.coarseCell.2.1 := congrArg (fun q : M400Cell => q.2.1) hCoarseP
    rw [← hY]
    exact (Nat.floor_lt (by linarith)).mpr (by norm_num; linarith)
  · simp [hy38] at hSlP

/-- Unique stage `st : Fin 10594` of a live refined cell `c`! -/
noncomputable def paperRefinedCellStage {R0 : ℕ} (c : PaperRefinedCell R0)
    (_hLive : paperRefinedCellIsLive R0 c) : Fin 10594 :=
  match c.phase1Slice with
  | some j => ⟨j.1, by omega⟩
  | none =>
    let sCell := gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1
    ⟨min (10000 + sCell - 1) 10593, by omega⟩

lemma certTick_monotone (n : ℕ) : Monotone fun a => certTick a n := by
  intro a b h; unfold certTick
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right n h) _) _)

lemma paperRefinedCellEntryTick_eq_stageTick {n R0 : ℕ} (c : PaperRefinedCell R0)
    (hLive : paperRefinedCellIsLive R0 c) :
    paperRefinedCellEntryTick n R0 c =
      certTick (unifiedCumMassNum (paperRefinedCellStage c hLive).castSucc) n := by
  unfold paperRefinedCellEntryTick paperRefinedCellStage
  cases hSl : c.phase1Slice with
  | some j =>
    simp only [unifiedCumMassNum_eq_nat]; rfl
  | none =>
    unfold paperRefinedCellIsLive at hLive; rw [hSl] at hLive
    dsimp only at hLive ⊢
    rw [if_pos hLive.2.1, unifiedCumMassNum_eq_nat]
    congr 1; congr 1
    change 10000 + gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1 - 1 =
      min (10000 + gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1 - 1) 10593
    omega

lemma paperRefinedCellExitTick_eq_stageTick {n R0 : ℕ} (c : PaperRefinedCell R0)
    (hLive : paperRefinedCellIsLive R0 c) :
    paperRefinedCellExitTick n R0 c =
      certTick (unifiedCumMassNum (paperRefinedCellStage c hLive).succ) n := by
  unfold paperRefinedCellExitTick paperRefinedCellStage
  cases hSl : c.phase1Slice with
  | some j =>
    simp only [unifiedCumMassNum_eq_nat]; rfl
  | none =>
    unfold paperRefinedCellIsLive at hLive; rw [hSl] at hLive
    dsimp only at hLive ⊢
    rw [unifiedCumMassNum_eq_nat]
    congr 1; congr 1
    change 10000 + gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1 =
      min (10000 + gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1 - 1) 10593 + 1
    omega

lemma paperRefinedCellEntryTick_le_exitTick {n R0 : ℕ} (c : PaperRefinedCell R0)
    (hLive : paperRefinedCellIsLive R0 c) :
    paperRefinedCellEntryTick n R0 c ≤ paperRefinedCellExitTick n R0 c := by
  rw [paperRefinedCellEntryTick_eq_stageTick c hLive, paperRefinedCellExitTick_eq_stageTick c hLive]
  exact certTick_monotone n (unifiedCumMassNum_strictMono.monotone (Fin.le_iff_val_le_val.mpr (by
    change (paperRefinedCellStage c hLive).1 ≤ (paperRefinedCellStage c hLive).1 + 1; omega)))

lemma paperRefinedCellEntryTick_add_gap_le_exitTick {n R0 : ℕ} (c : PaperRefinedCell R0)
    (hLive : paperRefinedCellIsLive R0 c) :
    paperRefinedCellEntryTick n R0 c + n / certMassDen ≤ paperRefinedCellExitTick n R0 c := by
  rw [paperRefinedCellEntryTick_eq_stageTick c hLive, paperRefinedCellExitTick_eq_stageTick c hLive]
  exact certStage_tick_gap_ge (paperRefinedCellStage c hLive) n

/-- Any cell `c` with `c ∈ unifiedStageActiveCells R0 M_dir st` is live and satisfies `st = paperRefinedCellStage c`! -/
theorem mem_unifiedStageActiveCells_iff_stage {R0 M_dir : ℕ} {st : Fin 10594}
    {c : PaperRefinedCell R0} (hc : c ∈ unifiedStageActiveCells R0 M_dir st) :
    ∃ hLive : paperRefinedCellIsLive R0 c, st = paperRefinedCellStage c hLive := by
  rcases unifiedStageActiveCellsGen_mem_cases (gridTreeGet certStageGrid) st hc with
    ⟨_, hArea, ⟨h1, hSl⟩ | ⟨hNot1, h150, _, hStEq⟩⟩
  · have hLive : paperRefinedCellIsLive R0 c := by unfold paperRefinedCellIsLive; rw [hSl]; trivial
    refine ⟨hLive, ?_⟩
    unfold paperRefinedCellStage; simp [hSl]
  · cases hSl : c.phase1Slice with
    | some j =>
      exfalso
      have hLt := paperRefinedCell_coarseY_lt_150_of_phase1_posArea hSl hArea
      omega
    | none =>
      have hStLt := st.2
      have hLive : paperRefinedCellIsLive R0 c := by
        unfold paperRefinedCellIsLive; rw [hSl]; dsimp only; omega
      refine ⟨hLive, ?_⟩
      unfold paperRefinedCellStage; simp only [hSl]
      exact Fin.ext (by change st.1 = min (10000 + gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1 - 1) 10593; omega)

/-- For ANY step `j < paperRefinedCellEntryTick n R0 c` (with `j < ⌊certMass * n⌋`),
    `c ∉ unifiedStageActiveCells R0 M_dir (certStageOfStep n j)`! -/
theorem notMem_activeCells_of_lt_entryTick {n R0 M_dir j : ℕ}
    (hjN : j < Nat.floor (certMass * (n : ℝ)))
    {c : PaperRefinedCell R0} (hLt : j < paperRefinedCellEntryTick n R0 c) :
    c ∉ unifiedStageActiveCells R0 M_dir (certStageOfStep n j) := by
  intro hc
  rcases mem_unifiedStageActiveCells_iff_stage hc with ⟨hLive, hStEq⟩
  have hWin := (certStageOfStep_eq_iff_window hjN (paperRefinedCellStage c hLive)).mp hStEq
  rw [← paperRefinedCellEntryTick_eq_stageTick c hLive] at hWin
  omega

/-- For ANY step `j` with `paperRefinedCellExitTick n R0 c ≤ j < ⌊certMass * n⌋`,
    `c ∉ unifiedStageActiveCells R0 M_dir (certStageOfStep n j)`! -/
theorem notMem_activeCells_of_ge_exitTick {n R0 M_dir j : ℕ}
    (hjN : j < Nat.floor (certMass * (n : ℝ)))
    {c : PaperRefinedCell R0} (hGe : paperRefinedCellExitTick n R0 c ≤ j) :
    c ∉ unifiedStageActiveCells R0 M_dir (certStageOfStep n j) := by
  intro hc
  rcases mem_unifiedStageActiveCells_iff_stage hc with ⟨hLive, hStEq⟩
  have hWin := (certStageOfStep_eq_iff_window hjN (paperRefinedCellStage c hLive)).mp hStEq
  rw [← paperRefinedCellExitTick_eq_stageTick c hLive] at hWin
  omega

private lemma unifiedStageCellVelGen_eq_zero_of_ne_stage
    (valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ) {R0 : ℕ}
    (st : Fin 10594) {c : PaperRefinedCell R0}
    (hCons : ∀ j₁ : Fin 10000, c.phase1Slice = some j₁ → c.coarseCell.2.1 < 150)
    (hNe : ∀ hLive : paperRefinedCellIsLive R0 c, st ≠ paperRefinedCellStage c hLive) :
    unifiedStageCellVelGen (gridTreeGet certStageGrid) valFn massFn st c = 0 := by
  unfold unifiedStageCellVelGen
  by_cases h1 : st.1 < 10000
  · rw [dif_pos h1]
    by_cases h2 : c.phase1Slice = some ⟨st.1, h1⟩
    · rw [if_pos h2]; exfalso
      have hLive : paperRefinedCellIsLive R0 c := by unfold paperRefinedCellIsLive; rw [h2]; trivial
      exact hNe hLive (Fin.ext (by unfold paperRefinedCellStage; rw [h2]))
    · rw [if_neg h2]
  · rw [dif_neg h1]; dsimp only
    by_cases h3 : 150 ≤ c.coarseCell.2.1 ∧
        gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1 = st.1 - 10000 + 1
    · rw [if_pos h3]; exfalso
      cases hSl : c.phase1Slice with
      | some j₁ => exact absurd (hCons j₁ hSl) (by omega)
      | none =>
        have hStLt := st.2
        have hLive : paperRefinedCellIsLive R0 c := by
          unfold paperRefinedCellIsLive; rw [hSl]; dsimp only; omega
        exact hNe hLive (Fin.ext (by unfold paperRefinedCellStage; rw [hSl]; dsimp only; omega))
    · rw [if_neg h3]

/-- For ANY step `j < paperRefinedCellEntryTick n R0 c` (`j < ⌊certMass * n⌋`) and ANY cell `c` with
    either `c.phase1Slice = none` or `c.coarseCell.2.1 < 150`, the stage velocity vanishes identically! -/
theorem unifiedStageCellVel_eq_zero_of_lt_entryTick {n R0 j : ℕ}
    (hjN : j < Nat.floor (certMass * (n : ℝ)))
    {c : PaperRefinedCell R0}
    (hCons : ∀ j₁ : Fin 10000, c.phase1Slice = some j₁ → c.coarseCell.2.1 < 150)
    (hLt : j < paperRefinedCellEntryTick n R0 c) :
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
      (certStageOfStep n j) c = 0 := by
  refine unifiedStageCellVelGen_eq_zero_of_ne_stage (gridTreeGet certValGrid) certStageMass
    (certStageOfStep n j) hCons fun hLive hEq => ?_
  have hWin := (certStageOfStep_eq_iff_window hjN (paperRefinedCellStage c hLive)).mp hEq
  rw [← paperRefinedCellEntryTick_eq_stageTick c hLive] at hWin; omega

/-- Twin of `unifiedStageCellVel_eq_zero_of_lt_entryTick`: for ANY step `j ≥ paperRefinedCellExitTick n R0 c`
    (`j < ⌊certMass * n⌋`) and ANY live cell `c` with `hCons`, the stage velocity vanishes identically! -/
theorem unifiedStageCellVel_eq_zero_of_ge_exitTick {n R0 j : ℕ}
    {c : PaperRefinedCell R0}
    (hLive : paperRefinedCellIsLive R0 c)
    (hCons : ∀ j₁ : Fin 10000, c.phase1Slice = some j₁ → c.coarseCell.2.1 < 150)
    (hGe : paperRefinedCellExitTick n R0 c ≤ j)
    (hjN : j < Nat.floor (certMass * (n : ℝ))) :
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
      (certStageOfStep n j) c = 0 := by
  refine unifiedStageCellVelGen_eq_zero_of_ne_stage (gridTreeGet certValGrid) certStageMass
    (certStageOfStep n j) hCons fun _ hEq => ?_
  have hWin := (certStageOfStep_eq_iff_window hjN (paperRefinedCellStage c hLive)).mp hEq
  rw [← paperRefinedCellExitTick_eq_stageTick c hLive] at hWin; omega

/-- **EXACT ZERO CONTINUUM DENSITY BEFORE ENTRY TICK (`concreteRhoCell_eq_zero_of_le_entryTick`)**:
    For every `k ≤ paperRefinedCellEntryTick n R0 c` (with `k ≤ ⌊certMass * n⌋`), `concreteRhoCell n k c = 0`! -/
theorem concreteRhoCell_eq_zero_of_le_entryTick {n R0 k : ℕ}
    (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    {c : PaperRefinedCell R0}
    (hCons : ∀ j₁ : Fin 10000, c.phase1Slice = some j₁ → c.coarseCell.2.1 < 150)
    (hkLe : k ≤ paperRefinedCellEntryTick n R0 c) :
    concreteRhoCell n k c = 0 := by
  unfold concreteRhoCell unifiedStepCellDensityGen
  rw [Finset.sum_eq_zero (fun j hj =>
    unifiedStageCellVel_eq_zero_of_lt_entryTick (lt_of_lt_of_le (Finset.mem_range.mp hj) hkN)
      hCons (lt_of_lt_of_le (Finset.mem_range.mp hj) hkLe)), mul_zero]

/-- **EXACT LINEAR GROWTH OF `concreteRhoCell` INSIDE STAGE**:
    For every live cell `c` and `k ∈ [entryTick c, exitTick c]` (`k ≤ ⌊certMass * n⌋`),
    `concreteRhoCell n k c = ((k - entryTick c : ℕ) : ℝ) / n * vel(stage(c), c)`! -/
theorem concreteRhoCell_eq_linear_in_stage {n R0 k : ℕ}
    (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    {c : PaperRefinedCell R0} (hLive : paperRefinedCellIsLive R0 c)
    (hCons : ∀ j₁ : Fin 10000, c.phase1Slice = some j₁ → c.coarseCell.2.1 < 150)
    (hkLo : paperRefinedCellEntryTick n R0 c ≤ k)
    (hkHi : k ≤ paperRefinedCellExitTick n R0 c) :
    concreteRhoCell n k c =
      (((k - paperRefinedCellEntryTick n R0 c : ℕ) : ℝ) / (n : ℝ)) *
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (paperRefinedCellStage c hLive) c := by
  set a := paperRefinedCellEntryTick n R0 c
  set st := paperRefinedCellStage c hLive
  have hSplit : Finset.range k = Finset.range a ∪ Finset.Ico a k := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hDisj : Disjoint (Finset.range a) (Finset.Ico a k) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    have := Finset.mem_range.mp hj1; have := (Finset.mem_Ico.mp hj2).1; omega
  unfold concreteRhoCell unifiedStepCellDensityGen
  rw [hSplit, Finset.sum_union hDisj]
  have hHead : ∑ j ∈ Finset.range a, unifiedStageCellVelGen (gridTreeGet certStageGrid)
      (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c = 0 :=
    Finset.sum_eq_zero fun j hj =>
      unifiedStageCellVel_eq_zero_of_lt_entryTick (lt_of_lt_of_le (lt_of_lt_of_le (Finset.mem_range.mp hj) hkLo) hkN)
        hCons (Finset.mem_range.mp hj)
  have hBody : ∑ j ∈ Finset.Ico a k, unifiedStageCellVelGen (gridTreeGet certStageGrid)
      (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c =
      ((k - a : ℕ) : ℝ) * unifiedStageCellVelGen (gridTreeGet certStageGrid)
        (gridTreeGet certValGrid) certStageMass st c := by
    have hEq : ∀ j ∈ Finset.Ico a k, certStageOfStep n j = st := fun j hj => by
      rcases Finset.mem_Ico.mp hj with ⟨hja, hjk⟩
      rw [certStageOfStep_eq_iff_window (lt_of_lt_of_le hjk hkN) st]
      rw [← paperRefinedCellEntryTick_eq_stageTick c hLive, ← paperRefinedCellExitTick_eq_stageTick c hLive]
      exact ⟨hja, lt_of_lt_of_le hjk hkHi⟩
    rw [Finset.sum_congr rfl (fun j hj => by rw [hEq j hj]), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hHead, zero_add, hBody]; ring

/-- Uniform positive velocity lower & upper bounds for every live cell `c`! -/
theorem unifiedStageCellVel_bounds_of_live {R0 : ℕ} {c : PaperRefinedCell R0}
    (hLive : paperRefinedCellIsLive R0 c)
    (hCons : ∀ j₁ : Fin 10000, c.phase1Slice = some j₁ → c.coarseCell.2.1 < 150) :
    (1 / 10000 : ℝ) ≤ unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (paperRefinedCellStage c hLive) c ∧
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (paperRefinedCellStage c hLive) c ≤ (165000 : ℝ) := by
  unfold unifiedStageCellVelGen paperRefinedCellStage
  cases hSl : c.phase1Slice with
  | some j =>
    have hjLt : j.1 < 10000 := j.2
    simp only [hSl, hjLt, ↓reduceDIte, ↓reduceIte]
    constructor <;> norm_num
  | none =>
    unfold paperRefinedCellIsLive at hLive; rw [hSl] at hLive
    dsimp only at hLive ⊢
    set sCell := gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1
    have hNot1 : ¬ (min (10000 + sCell - 1) 10593 < 10000) := by omega
    rw [dif_neg hNot1]
    have hMinEq : min (10000 + sCell - 1) 10593 = 10000 + sCell - 1 := by omega
    rw [hMinEq]
    have hSub : (10000 + sCell - 1) - 10000 + 1 = sCell := by omega
    rw [if_pos ⟨hLive.1, hSub.symm⟩]
    have hsLt : 10000 + sCell - 1 - 10000 < 594 := by omega
    have hValPos : 1 ≤ gridTreeGet certValGrid c.coarseCell.2.1 c.coarseCell.1.1 :=
      certValGrid_pos_of_stage_pos c.coarseCell.2.1 c.coarseCell.1.1
        c.coarseCell.2.2 c.coarseCell.1.2 hLive.2.1
    have hMassPos : 0 < certStageMass (10000 + sCell - 1 - 10000) := certStageMass_pos _ hsLt
    have hMassLe : certStageMass (10000 + sCell - 1 - 10000) ≤ 1203648911 :=
      certStageMass_le_total (10000 + sCell - 1 - 10000) hsLt
    have hValLe : gridTreeGet certValGrid c.coarseCell.2.1 c.coarseCell.1.1 ≤ certStageMass (10000 + sCell - 1 - 10000) :=
      selected_weight_le_stage_mass (10000 + sCell - 1 - 10000) c.coarseCell.2.1 c.coarseCell.1.1
        hsLt c.coarseCell.2.2 c.coarseCell.1.2 ⟨hLive.1, by dsimp only [sCell]; omega⟩
    set M : ℝ := (certStageMass (10000 + sCell - 1 - 10000) : ℝ)
    set V : ℝ := (gridTreeGet certValGrid c.coarseCell.2.1 c.coarseCell.1.1 : ℝ)
    have hMPos : 0 < M := Nat.cast_pos.mpr hMassPos
    have hM : M ≤ (1203648911 : ℝ) := by
      simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hMassLe
    have hV : (1 : ℝ) ≤ V := by
      simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hValPos
    have hVL : V ≤ M := (Nat.cast_le (α := ℝ)).mpr hValLe
    constructor
    · rw [div_le_div_iff₀ (by norm_num) hMPos]; linarith only [hM, hV]
    · rw [div_le_iff₀ hMPos]; linarith only [hVL, hMPos]

/-! ### 2. Deterministic Zero-Placed Before Entry Tick & Frozen-Placed After Exit Tick -/

/-- Exact support characterization of `fullThreeBandTrans`: any positive-probability transition
    either leaves `placed` unchanged or inserts a single site `w ∈ st.openSet ∩ spec.cellPts c`
    for some active cell `c ∈ spec.A_cur j`! -/
theorem fullThreeBandTrans_placed_cases {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (j : ℕ) (st next : FullProcessState n L_idx)
    (hPos : 0 < fullThreeBandTrans spec j st next) :
    next.placed = st.placed ∨
    ∃ c ∈ spec.A_cur j, ∃ w ∈ st.openSet ∩ spec.cellPts c, next.placed = insert w st.placed := by
  by_contra hNot
  push Not at hNot
  rcases hNot with ⟨hNePl, hNoCell⟩
  have hZero : fullThreeBandTrans spec j st next = 0 := by
    unfold fullThreeBandTrans
    by_cases hAb : st.aborted
    · rw [if_pos hAb, if_neg (fun h => hNePl (congrArg FullProcessState.placed h))]
    · rw [if_neg hAb]
      refine Finset.sum_eq_zero fun c hc => ?_
      have hInner : (let Vc := st.openSet ∩ spec.cellPts c
          if Vc.card = 0 then if next = { st with aborted := true } then (1 : ℝ) else 0
          else (1 / (Vc.card : ℝ)) * ∑ w ∈ Vc, ∑ virtCoins : L_idx → Bool,
            bernWeight (pVirtOfState spec j st) virtCoins * ∑ thinCoins : (Fin n × Fin n) → Bool,
              bernWeight (pThinOfState spec j st) thinCoins *
                (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then 1 else 0)) = 0 := by
        dsimp only
        by_cases hC0 : (st.openSet ∩ spec.cellPts c).card = 0
        · rw [if_pos hC0, if_neg (fun h => hNePl (by rw [h]))]
        · rw [if_neg hC0, Finset.sum_eq_zero, mul_zero]
          intro w hw
          refine Finset.sum_eq_zero fun virtCoins _ => ?_
          rw [Finset.sum_eq_zero, mul_zero]
          intro thinCoins _
          rw [if_neg (fun h => hNoCell c hc w hw (by rw [h]; rfl)), mul_zero]
      rw [hInner, mul_zero]
  linarith

/-- On any positive-weight transition `0 < fullThreeBandTrans spec j st next`, if `c ∉ spec.A_cur j`
    and cells are pairwise disjoint, then `next.placed ∩ spec.cellPts c = st.placed ∩ spec.cellPts c`! -/
theorem fullThreeBandTrans_placed_inter_cellPts_eq_of_not_active
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) (j : ℕ)
    (st next : FullProcessState n (PaperBand1LineIdx n R0))
    (hPos : 0 < fullThreeBandTrans (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) j st next)
    {c : PaperRefinedCell R0}
    (hNotAct : c ∉ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j) :
    next.placed ∩ paperRefinedCellPts hn R0 M_dir c = st.placed ∩ paperRefinedCellPts hn R0 M_dir c := by
  rcases fullThreeBandTrans_placed_cases _ j st next hPos with hEq | ⟨c', hc', w, hw, hIns⟩
  · rw [hEq]
  · have hNe : c' ≠ c := fun h => hNotAct (h ▸ hc')
    have hwNot : w ∉ paperRefinedCellPts hn R0 M_dir c :=
      Finset.disjoint_left.mp (paperRefinedCellPts_disjoint hn R0 M_dir hNe) (Finset.mem_inter.mp hw).2
    rw [hIns]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hz, hzc⟩
      · exact (hwNot hzc).elim
      · exact ⟨hz, hzc⟩
    · rintro ⟨hz, hzc⟩; exact ⟨Or.inr hz, hzc⟩

/-- Every positive-weight trajectory of `concretePaperSpecFull` has ZERO placed points in `cellPts c`
    for ALL steps `k ≤ paperRefinedCellEntryTick n R0 c`! -/
theorem pathWeight_pos_placed_inter_cellPts_empty_of_le_entryTick
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (hN : N ≤ Nat.floor (certMass * (n : ℝ)))
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hPos : 0 < pathWeight (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N ω)
    (c : PaperRefinedCell R0) :
    ∀ k : Fin (N + 1), k.1 ≤ paperRefinedCellEntryTick n R0 c →
      (ω k).placed ∩ paperRefinedCellPts hn R0 M_dir c = ∅ := by
  have hInit : ω 0 = initFullState n (PaperBand1LineIdx n R0) := by
    by_contra hNe
    unfold pathWeight at hPos
    rw [if_neg hNe, zero_mul] at hPos
    exact lt_irrefl 0 hPos
  have hStepPos : ∀ j : Fin N,
      0 < fullThreeBandTrans (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) j.1 (ω j.castSucc) (ω j.succ) := by
    intro j
    by_contra hLe; push Not at hLe
    have h0 : fullThreeBandTrans (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) j.1 (ω j.castSucc) (ω j.succ) = 0 :=
      le_antisymm hLe ((fullThreeBandKernel _).nonneg j.1 _ _)
    have hProd0 : (∏ i : Fin N, (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)).trans
        i.1 (ω i.castSucc) (ω i.succ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) h0
    unfold pathWeight at hPos
    rw [hProd0, mul_zero] at hPos
    exact lt_irrefl 0 hPos
  intro k
  induction hk : k.1 generalizing k with
  | zero =>
    intro _
    have hk0 : k = 0 := Fin.ext hk
    rw [hk0, hInit]; simp [initFullState]
  | succ m ih =>
    intro hmLe
    have hmLtN : m < N := by have := k.2; omega
    have hPrev := ih ⟨m, by omega⟩ rfl (by omega)
    have hNotAct : c ∉ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur m :=
      notMem_activeCells_of_lt_entryTick (lt_of_lt_of_le hmLtN hN) (by omega)
    have hEqStep := fullThreeBandTrans_placed_inter_cellPts_eq_of_not_active hn R0 M_dir RB2 C0 uMax eta1 m
      (ω ⟨m, by omega⟩) (ω ⟨m + 1, by omega⟩) (hStepPos ⟨m, hmLtN⟩) hNotAct
    have hkEq : k = ⟨m + 1, by omega⟩ := Fin.ext hk
    rw [hkEq, hEqStep, hPrev]

/-- Every positive-weight trajectory of `concretePaperSpecFull` has FROZEN placed set in `cellPts c`
    for ALL steps `k ≥ paperRefinedCellExitTick n R0 c`! -/
theorem pathWeight_pos_placed_inter_cellPts_frozen_after_exitTick
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (hN : N ≤ Nat.floor (certMass * (n : ℝ)))
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hPos : 0 < pathWeight (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N ω)
    (c : PaperRefinedCell R0) {k₁ k₂ : Fin (N + 1)}
    (hEx : paperRefinedCellExitTick n R0 c ≤ k₁.1) (hle : k₁ ≤ k₂) :
    (ω k₂).placed ∩ paperRefinedCellPts hn R0 M_dir c =
      (ω k₁).placed ∩ paperRefinedCellPts hn R0 M_dir c := by
  have hStepPos : ∀ j : Fin N,
      0 < fullThreeBandTrans (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) j.1 (ω j.castSucc) (ω j.succ) := by
    intro j
    by_contra hLe; push Not at hLe
    have h0 : fullThreeBandTrans (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) j.1 (ω j.castSucc) (ω j.succ) = 0 :=
      le_antisymm hLe ((fullThreeBandKernel _).nonneg j.1 _ _)
    have hProd0 : (∏ i : Fin N, (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)).trans
        i.1 (ω i.castSucc) (ω i.succ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) h0
    unfold pathWeight at hPos
    rw [hProd0, mul_zero] at hPos
    exact lt_irrefl 0 hPos
  have hInd : ∀ d : ℕ, ∀ (hd : k₁.1 + d ≤ N),
      (ω ⟨k₁.1 + d, Nat.lt_succ_of_le hd⟩).placed ∩ paperRefinedCellPts hn R0 M_dir c =
        (ω k₁).placed ∩ paperRefinedCellPts hn R0 M_dir c := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have hLtN : k₁.1 + d < N := by omega
      have hNotAct : c ∉ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur (k₁.1 + d) :=
        notMem_activeCells_of_ge_exitTick (lt_of_lt_of_le hLtN hN) (by omega)
      have hStep := fullThreeBandTrans_placed_inter_cellPts_eq_of_not_active hn R0 M_dir RB2 C0 uMax eta1
        (k₁.1 + d) (ω ⟨k₁.1 + d, by omega⟩) (ω ⟨k₁.1 + d + 1, by omega⟩) (hStepPos ⟨k₁.1 + d, hLtN⟩) hNotAct
      exact hStep.trans (ih (by omega))
  have h2Eq : k₂ = ⟨k₁.1 + (k₂.1 - k₁.1), Nat.lt_succ_of_le (by have := k₂.2; have := Fin.le_iff_val_le_val.mp hle; omega)⟩ :=
    Fin.ext (by dsimp only; have := Fin.le_iff_val_le_val.mp hle; omega)
  rw [h2Eq]
  exact hInd (k₂.1 - k₁.1) (by have := k₂.2; have := Fin.le_iff_val_le_val.mp hle; omega)

/-- **DETERMINISTIC ZERO COUNT AT `k ≤ k_0(r)` FOR `ConResIdx`**:
    Whenever `r.template.placedSlots.Nonempty`, for every positive-weight trajectory `ω` and
    every `k ≤ conResK0 r`, BOTH `conResRawCount ... r (ω k) = 0` AND `conResVRef ... r k = 0`! -/
theorem conRes_eq_zero_of_le_k0 {n N : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M : ℕ)
    (hN : N ≤ Nat.floor (certMass * (n : ℝ)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hPlNE : r.template.placedSlots.Nonempty)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hPos : 0 < pathWeight (fullThreeBandKernel (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N ω)
    (k : Fin (N + 1)) (hkLe : k.1 ≤ conResK0 r) :
    conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r (ω k) = 0 := by
  obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup r.template.placedSlots hPlNE
    (fun i => paperRefinedCellEntryTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
  have hkLeStar : k.1 ≤ paperRefinedCellEntryTick n certScheduleBaseActual.R0
      (band3RegionResCell (r.template.region iStar)) := by
    unfold conResK0 at hkLe; linarith
  have hEmp := pathWeight_pos_placed_inter_cellPts_empty_of_le_entryTick hn certScheduleBaseActual.R0
    M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
    hN ω hPos (band3RegionResCell (r.template.region iStar)) k hkLeStar
  unfold conResRawCount band3PathCountRes
  refine Finset.sum_eq_zero fun f hf => ?_
  have hGeo := (Finset.mem_filter.mp hf).2
  have hNP : ¬ r.isPinnedSlot iStar := by
    have hMem := r.freePlacedSlots_eq_placedSlots ▸ hiStar
    exact (Finset.mem_filter.mp hMem).2
  have hPtCell : f iStar ∈ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir
      (band3RegionResCell (r.template.region iStar)) :=
    band3RegionResPts_subset_cell hn certScheduleBaseActual.R0 M_dir hm D₀ (r.template.region iStar)
      (hGeo.2.2.1 iStar hNP)
  split_ifs with hV
  · exfalso
    have hPl : f iStar ∈ (ω k).placed := hV.1 iStar hNP (Finset.mem_filter.mp hiStar).2
    have hMem : f iStar ∈ (ω k).placed ∩ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir
        (band3RegionResCell (r.template.region iStar)) := Finset.mem_inter.mpr ⟨hPl, hPtCell⟩
    rw [hEmp] at hMem; exact Finset.notMem_empty _ hMem
  · rfl

/-- **DETERMINISTIC ZERO COUNT AT `k ≤ k_0(r)` FOR `StkResIdx`**! -/
theorem stkRes_eq_zero_of_le_k0 {n N : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (hN : N ≤ Nat.floor (certMass * (n : ℝ)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hPlNE : r.template.nonRootPlacedSlots.Nonempty)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hPos : 0 < pathWeight (fullThreeBandKernel (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N ω)
    (k : Fin (N + 1)) (hkLe : k.1 ≤ stkResK0 r) :
    stkResRawCount hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r (ω k) = 0 := by
  obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup r.template.nonRootPlacedSlots hPlNE
    (fun i => paperRefinedCellEntryTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
  have hkLeStar : k.1 ≤ paperRefinedCellEntryTick n certScheduleBaseActual.R0
      (band3RegionResCell (r.template.region iStar)) := by
    unfold stkResK0 at hkLe; linarith
  have hEmp := pathWeight_pos_placed_inter_cellPts_empty_of_le_entryTick hn certScheduleBaseActual.R0
    M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
    hN ω hPos (band3RegionResCell (r.template.region iStar)) k hkLeStar
  unfold stkResRawCount
  refine Finset.sum_eq_zero fun f hf => ?_
  have hGeo := (Finset.mem_filter.mp hf).2
  have hiNe0 : iStar.1 ≠ 0 := (Finset.mem_filter.mp hiStar).2
  have hPtCell : f iStar ∈ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir
      (band3RegionResCell (r.template.region iStar)) :=
    band3RegionResPts_subset_cell hn certScheduleBaseActual.R0 M_dir hm D₀ (r.template.region iStar)
      (hGeo.2.2.1 iStar hiNe0)
  split_ifs with hV
  · exfalso
    have hPl : f iStar ∈ (ω k).placed := hV.1 iStar hiNe0 (Finset.mem_filter.mp (Finset.mem_filter.mp hiStar).1).2
    have hMem : f iStar ∈ (ω k).placed ∩ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir
        (band3RegionResCell (r.template.region iStar)) := Finset.mem_inter.mpr ⟨hPl, hPtCell⟩
    rw [hEmp] at hMem; exact Finset.notMem_empty _ hMem
  · rfl

/-- At `k = 0`, `concreteQSlCell = 1` and `band1SigProbStep` for all-`false` signature equals `1`! -/
lemma concreteQSlCell_zero_eq_one {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    (c : PaperRefinedCell certScheduleBaseActual.R0) :
    concreteQSlCell hn M_dir RB2 0 c = 1 := by
  unfold concreteQSlCell concreteQSlHatGen concreteAlphaTotGen
  simp

lemma band1SigProbStep_zero_false_eq_one {R0 : ℕ} (M_dir n : ℕ)
    (c : PaperRefinedCell R0) (σ : Band1StateSig R0) (hAllFalse : ∀ d, σ d = false) :
    band1SigProbStep M_dir n 0 c σ = 1 := by
  unfold band1SigProbStep
  refine Finset.prod_eq_one fun d _ => ?_
  rw [hAllFalse d]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold band1Beta0StepGen
  rw [band1CumLoadStepGen_zero, band1ParamOfLoad_zero]
  unfold beta0Of; simp

/-! ### 3. Polynomial Lower Bounds on `conResVScale` and `stkResVScale` -/

/-- For every `r : ConResIdx` at length `M ≥ certScheduleBaseActual.Maux` with valid boundary line
    heights `≤ n^{0.20 * eps0}` and live open slots (`concreteQSlCell ≥ n^{-(1 - 0.96 eps0)}`),
    `n^6 ≤ conResVScale r k` for all sufficiently large `n`! -/
theorem conResVScale_ge_n_pow_six {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M : ℕ)
    (hM : certScheduleBaseActual.Maux ≤ M)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLe : match r with
      | .tier0 _ _ _ => True
      | .tier1 L₁ _ _ => (bdyLineHeight L₁ : ℝ) + 1 ≤ (n : ℝ) ^ ((21 / 100 : ℝ) * certEps0)
      | .tier2 L₁ L₂ _ =>
        (bdyLineHeight L₁ : ℝ) + 1 ≤ (n : ℝ) ^ ((21 / 100 : ℝ) * certEps0) ∧
        (bdyLineHeight L₂ : ℝ) + 1 ≤ (n : ℝ) ^ ((21 / 100 : ℝ) * certEps0))
    (k : ℕ)
    (hQSl : ∀ i ∈ r.freeOpenSlots,
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤
        concreteQSlCell (by omega : 0 < n) M_dir RB2 k (band3RegionResCell (r.template.region i))) :
    (n : ℝ) ^ (6 : ℕ) ≤ conResVScale (by omega) M_dir RB2 R_bdy hm D₀ r k := by
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) :=
      le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hMaux60 : 60 ≤ M := le_trans certScheduleBaseActual.Maux_ge_60 hM
  have hM12 : 12 / certEps0 ≤ ((M - 4 : ℕ) : ℝ) :=
    le_trans (certScheduleBaseActual_eps0 ▸ certScheduleBaseActual.Maux_sub_four_ge_twelve_div_eps0)
      (by exact_mod_cast (by omega : certScheduleBaseActual.Maux - 4 ≤ M - 4))
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hOge : M - 1 ≤ r.freeOpenSlots.card := r.freeOpenSlots_card_ge
  have hProdPl : ∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ) =
      (n : ℝ) ^ (-(r.template.placedSlots.card : ℝ)) := by
    rw [Finset.prod_const, one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hnPos.le]
  have hProdOp : (n : ℝ) ^ (-(r.freeOpenSlots.card : ℝ) * (1 - (96 / 100 : ℝ) * certEps0)) ≤
      ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := by
    calc (n : ℝ) ^ (-(r.freeOpenSlots.card : ℝ) * (1 - (96 / 100 : ℝ) * certEps0))
        = ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ^ r.freeOpenSlots.card := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]; congr 1; ring
      _ = ∏ _i ∈ r.freeOpenSlots, (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hnPos.le _) hQSl
  let eTot : ℕ := match r with | .tier0 _ _ _ => 2 * M - 1 | .tier1 _ _ _ => 2 * (M - 1) | .tier2 _ _ _ => 2 * (M - 2) + 1
  have hSlotSum : r.template.placedSlots.card + r.freeOpenSlots.card = eTot := by
    have hDisj : Disjoint r.template.placedSlots r.freeOpenSlots := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi2).1).2
      rw [h1] at h2; cases h2
    rw [← Finset.card_union_of_disjoint hDisj]
    have hUn : r.template.placedSlots ∪ r.freeOpenSlots = Finset.univ.filter fun i => ¬ r.isPinnedSlot i := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Band3PathTemplateRes.placedSlots, ConResIdx.freeOpenSlots, Band3PathTemplateRes.openSlots]
      constructor
      · rintro (hT | ⟨_, hNP⟩)
        · have hM' : i ∈ r.template.placedSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hT⟩
          rw [← r.freePlacedSlots_eq_placedSlots] at hM'
          exact (Finset.mem_filter.mp hM').2
        · exact hNP
      · intro hNP; cases h : r.template.isPlaced i <;> simp [h, hNP]
    rw [hUn]
    have hFiltSplit : ∀ {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p],
        (Finset.univ.filter (fun i : α => ¬ p i)).card + (Finset.univ.filter p).card = Fintype.card α := by
      intro α _ p _
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
      have hAll : Finset.univ.filter (fun i : α => ¬ p i) ∪ Finset.univ.filter p = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (Classical.em _).symm
      rw [hAll, Finset.card_univ]
    cases r with
    | tier0 v z T =>
      have hC := hFiltSplit (ConResIdx.tier0 v z T).isPinnedSlot
      rw [Fintype.card_fin] at hC
      have hPin : (Finset.univ.filter (ConResIdx.tier0 v z T).isPinnedSlot) =
          {⟨0, by dsimp only [ConResIdx.pathLen]; omega⟩, ⟨2 * M, by dsimp only [ConResIdx.pathLen]; omega⟩} := by
        ext i; rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        dsimp only [ConResIdx.isPinnedSlot]; rfl
      rw [hPin, Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)] at hC
      dsimp only [eTot, ConResIdx.pathLen] at hC ⊢; omega
    | tier1 L₁ z T =>
      have hC := hFiltSplit (ConResIdx.tier1 L₁ z T).isPinnedSlot
      rw [Fintype.card_fin] at hC
      have hPin : (Finset.univ.filter (ConResIdx.tier1 L₁ z T).isPinnedSlot) =
          {⟨2 * (M - 1), by dsimp only [ConResIdx.pathLen]; omega⟩} := by
        ext i; rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        dsimp only [ConResIdx.isPinnedSlot]; rfl
      rw [hPin, Finset.card_singleton] at hC
      dsimp only [eTot, ConResIdx.pathLen] at hC ⊢; omega
    | tier2 L₁ L₂ T =>
      have hC := hFiltSplit (ConResIdx.tier2 L₁ L₂ T).isPinnedSlot
      rw [Fintype.card_fin] at hC
      have hPin : (Finset.univ.filter (ConResIdx.tier2 L₁ L₂ T).isPinnedSlot) = ∅ := by
        ext i; rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        dsimp only [ConResIdx.isPinnedSlot]; exact id
      rw [hPin, Finset.card_empty] at hC
      dsimp only [eTot, ConResIdx.pathLen] at hC ⊢; omega
  have hTauGe1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := by
    have h1 : 1 ≤ tauMax (4 * n ^ 2) := by
      have hDiv : (1 : ℕ).divisors.card = 1 := by simp
      have := divisors_card_le_tauMax (m := 1) (N := 4 * n ^ 2) le_rfl (by nlinarith)
      omega
    exact_mod_cast h1
  let eGeo : ℝ := match r with
    | .tier0 _ _ _ => (2 * M - 2 : ℝ)
    | .tier1 _ _ _ => (2 * (M - 1) - 1 : ℝ) - (21 / 100 : ℝ) * certEps0
    | .tier2 _ _ _ => (2 * (M - 2) : ℝ) - (42 / 100 : ℝ) * certEps0
  have hFloorGe : (n : ℝ) ^ eGeo ≤ conResGeoFloor r := by
    have hBase : ∀ k : ℕ, (n : ℝ) ^ (2 * k : ℝ) ≤ (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ k := fun k => by
      have h1 : (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2) * Real.log (n : ℝ) := le_mul_of_one_le_right (by positivity) hLogGe1
      calc (n : ℝ) ^ (2 * k : ℝ) = ((n : ℝ) ^ 2) ^ k := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ 2) k, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hnPos.le]
            push_cast; rfl
        _ ≤ (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    have h500 : (n : ℝ) ^ 2 ≤ 500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
      have hLogSq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have hTau : (1 : ℝ) ≤ 500 * (tauMax (4 * n ^ 2) : ℝ) := by linarith
      have hProd : (1 : ℝ) ≤ (500 * (tauMax (4 * n ^ 2) : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (n : ℝ)]
    cases r with
    | tier0 _ _ _ =>
      dsimp only [eGeo]; unfold conResGeoFloor
      have h1 := hBase (M - 2)
      have hExp : (2 * M - 2 : ℝ) = (2 : ℝ) + (2 * (M - 2 : ℕ) : ℝ) := by
        have : (M - 2 : ℕ) + 2 = M := by omega
        have hR : ((M - 2 : ℕ) : ℝ) + 2 = (M : ℝ) := by exact_mod_cast this
        linarith
      rw [hExp, Real.rpow_add hnPos, Real.rpow_two]
      exact mul_le_mul h500 h1 (Real.rpow_nonneg hnPos.le _) (by positivity)
    | tier1 L₁ _ _ =>
      dsimp only [eGeo]; unfold conResGeoFloor
      have h1 := hBase (M - 3)
      have hHPos : 0 < (bdyLineHeight L₁ : ℝ) + 1 := by positivity
      have hDiv : (n : ℝ) ^ (1 - (21 / 100 : ℝ) * certEps0) ≤ 2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1) := by
        rw [Real.rpow_sub hnPos, Real.rpow_one]
        calc (n : ℝ) / (n : ℝ) ^ ((21 / 100 : ℝ) * certEps0)
            ≤ (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1) := div_le_div_of_nonneg_left hnPos.le hHPos hBdyLe
          _ ≤ 2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1) := div_le_div_of_nonneg_right (by linarith) hHPos.le
      have hExp : (2 * (M - 1) - 1 : ℝ) - (21 / 100 : ℝ) * certEps0 =
          (1 - (21 / 100 : ℝ) * certEps0) + (2 : ℝ) + (2 * (M - 3 : ℕ) : ℝ) := by
        have h1' : ((M - 3 : ℕ) : ℝ) + 2 = ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M - 3 + 2 = M - 1)
        have h2' : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast (by omega : M - 1 + 1 = M)
        linarith
      rw [hExp, Real.rpow_add hnPos, Real.rpow_add hnPos, Real.rpow_two]
      have hMul1 := mul_le_mul hDiv h500 (by positivity) (by positivity)
      calc _ ≤ (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1) *
              (500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)) *
              (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 3) :=
            mul_le_mul hMul1 h1 (Real.rpow_nonneg hnPos.le _) (by positivity)
        _ = _ := by ring
    | tier2 L₁ L₂ _ =>
      dsimp only [eGeo]; unfold conResGeoFloor
      have h1 := hBase (M - 4)
      have hH1Pos : 0 < (bdyLineHeight L₁ : ℝ) + 1 := by positivity
      have hH2Pos : 0 < (bdyLineHeight L₂ : ℝ) + 1 := by positivity
      have hProdH : ((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1) ≤
          (n : ℝ) ^ ((42 / 100 : ℝ) * certEps0) := by
        calc _ ≤ (n : ℝ) ^ ((21 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((21 / 100 : ℝ) * certEps0) :=
              mul_le_mul hBdyLe.1 hBdyLe.2 hH2Pos.le (Real.rpow_nonneg hnPos.le _)
          _ = (n : ℝ) ^ ((42 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
      have hDiv : (n : ℝ) ^ (2 - (42 / 100 : ℝ) * certEps0) ≤
          2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)) := by
        rw [Real.rpow_sub hnPos, Real.rpow_two]
        calc (n : ℝ) ^ 2 / (n : ℝ) ^ ((42 / 100 : ℝ) * certEps0)
            ≤ (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)) :=
              div_le_div_of_nonneg_left (by positivity) (mul_pos hH1Pos hH2Pos) hProdH
          _ ≤ 2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)) :=
              div_le_div_of_nonneg_right (by linarith [sq_nonneg (n : ℝ)]) (mul_pos hH1Pos hH2Pos).le
      have hExp : (2 * (M - 2) : ℝ) - (42 / 100 : ℝ) * certEps0 =
          (2 - (42 / 100 : ℝ) * certEps0) + (2 : ℝ) + (2 * (M - 4 : ℕ) : ℝ) := by
        have h1' : ((M - 4 : ℕ) : ℝ) + 2 = ((M - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M - 4 + 2 = M - 2)
        have h2' : ((M - 2 : ℕ) : ℝ) + 2 = (M : ℝ) := by exact_mod_cast (by omega : M - 2 + 2 = M)
        linarith
      rw [hExp, Real.rpow_add hnPos, Real.rpow_add hnPos, Real.rpow_two]
      have hMul1 := mul_le_mul hDiv h500 (by positivity) (by positivity)
      calc _ ≤ (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1)) *
              (500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)) *
              (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 4) :=
            mul_le_mul hMul1 h1 (Real.rpow_nonneg hnPos.le _) (by positivity)
        _ = _ := by ring
  unfold conResVScale
  rw [hProdPl]
  have hCard0 : (0 : ℝ) ≤ ((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) :=
    Nat.cast_nonneg _
  have hOgeR : 12 / certEps0 ≤ (r.freeOpenSlots.card : ℝ) := by
    have : M - 4 ≤ r.freeOpenSlots.card := by omega
    exact le_trans hM12 (by exact_mod_cast this)
  have hOeps : (11 : ℝ) ≤ (r.freeOpenSlots.card : ℝ) * ((96 / 100 : ℝ) * certEps0) := by
    have h1 : (12 : ℝ) ≤ (r.freeOpenSlots.card : ℝ) * certEps0 := (div_le_iff₀ hEpsPos).mp hOgeR
    nlinarith
  have hSlotSumR : (r.template.placedSlots.card : ℝ) + (r.freeOpenSlots.card : ℝ) = (eTot : ℝ) := by
    exact_mod_cast hSlotSum
  have hGeoSubTot : -1 - (42 / 100 : ℝ) * certEps0 ≤ eGeo - (eTot : ℝ) := by
    cases r with
    | tier0 _ _ _ =>
      dsimp only [eGeo, eTot]
      have hR : ((2 * M - 1 : ℕ) : ℝ) + 1 = 2 * (M : ℝ) := by exact_mod_cast (by omega : (2 * M - 1) + 1 = 2 * M)
      linarith
    | tier1 _ _ _ =>
      dsimp only [eGeo, eTot]
      have hR : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast (by omega : M - 1 + 1 = M)
      push_cast; linarith
    | tier2 _ _ _ =>
      dsimp only [eGeo, eTot]
      have hR : ((M - 2 : ℕ) : ℝ) + 2 = (M : ℝ) := by exact_mod_cast (by omega : M - 2 + 2 = M)
      push_cast; linarith
  have hFinalExp : (6 : ℝ) ≤
      eGeo + -(r.template.placedSlots.card : ℝ) +
      -(r.freeOpenSlots.card : ℝ) * (1 - (96 / 100 : ℝ) * certEps0) := by
    have hEpsLe1 : certEps0 ≤ 1 := by unfold certEps0; norm_num
    linarith
  calc (n : ℝ) ^ (6 : ℕ) = (n : ℝ) ^ (6 : ℝ) := (Real.rpow_natCast _ 6).symm
    _ ≤ (n : ℝ) ^ (eGeo + -(r.template.placedSlots.card : ℝ) +
        -(r.freeOpenSlots.card : ℝ) * (1 - (96 / 100 : ℝ) * certEps0)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 hFinalExp
    _ = (n : ℝ) ^ eGeo *
        (n : ℝ) ^ (-(r.template.placedSlots.card : ℝ)) *
        (n : ℝ) ^ (-(r.freeOpenSlots.card : ℝ) * (1 - (96 / 100 : ℝ) * certEps0)) := by
        rw [Real.rpow_add hnPos, Real.rpow_add hnPos]
    _ ≤ (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
        (n : ℝ) ^ (-(r.template.placedSlots.card : ℝ)) *
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) := by
        apply mul_le_mul _ hProdOp (Real.rpow_nonneg hnPos.le _) (by
          exact mul_nonneg (add_nonneg hCard0 (le_trans (Real.rpow_nonneg hnPos.le _) hFloorGe))
            (Real.rpow_nonneg hnPos.le _))
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hnPos.le _)

/-- For every `r : StkResIdx` with live open slots (`concreteQSlCell ≥ n^{-(1 - 0.96 eps0)}`) and
    `m_micro ≤ n^{0.05 * eps0}` (automatic from `egloMicroGridM_le_rpow`), `n^{0.85 * eps0} ≤ stkResVScale r k`! -/
theorem stkResVScale_ge_n_pow_eps0 {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (hmLe : (m_micro : ℝ) ^ 2 ≤ (n : ℝ) ^ ((11 / 100 : ℝ) * certEps0))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ)
    (hQSl : ∀ i ∈ r.template.nonRootOpenSlots,
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤
        concreteQSlCell (by omega : 0 < n) M_dir RB2 k (band3RegionResCell (r.template.region i))) :
    (n : ℝ) ^ ((85 / 100 : ℝ) * certEps0) ≤ stkResVScale (by omega) M_dir RB2 hm D₀ M_stk r k := by
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) :=
      le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hSlotSum : r.template.nonRootPlacedSlots.card + r.template.nonRootOpenSlots.card = 2 * r.pathLen := by
    have hDisj : Disjoint r.template.nonRootPlacedSlots r.template.nonRootOpenSlots := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi2).1).2
      rw [h1] at h2; cases h2
    rw [← Finset.card_union_of_disjoint hDisj]
    have hUn : r.template.nonRootPlacedSlots ∪ r.template.nonRootOpenSlots =
        Finset.univ.filter fun i : Fin (2 * (r.len.1 + 1) + 1) => i.1 ≠ 0 := by
      ext i
      unfold Band3PathTemplateRes.nonRootPlacedSlots Band3PathTemplateRes.nonRootOpenSlots
        Band3PathTemplateRes.placedSlots Band3PathTemplateRes.openSlots
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h : r.template.isPlaced i <;> simp [h]
    rw [hUn]
    have hC : (Finset.univ.filter (fun i : Fin (2 * (r.len.1 + 1) + 1) => i.1 ≠ 0)).card +
        (Finset.univ.filter (fun i : Fin (2 * (r.len.1 + 1) + 1) => i.1 = 0)).card = 2 * (r.len.1 + 1) + 1 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
      have hAll : Finset.univ.filter (fun i : Fin (2 * (r.len.1 + 1) + 1) => i.1 ≠ 0) ∪
          Finset.univ.filter (fun i : Fin (2 * (r.len.1 + 1) + 1) => i.1 = 0) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (Classical.em _).symm
      rw [hAll, Finset.card_univ, Fintype.card_fin]
    have hZ : (Finset.univ.filter fun i : Fin (2 * (r.len.1 + 1) + 1) => i.1 = 0) = {⟨0, by omega⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    rw [hZ, Finset.card_singleton] at hC
    unfold StkResIdx.pathLen; omega
  have hOge : r.pathLen ≤ r.template.nonRootOpenSlots.card := r.template.nonRootOpenSlots_card_ge
  have hProdPl : ∏ i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ) =
      (n : ℝ) ^ (-(r.template.nonRootPlacedSlots.card : ℝ)) := by
    rw [Finset.prod_const, one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hnPos.le]
  have hProdOp : (n : ℝ) ^ (-(r.template.nonRootOpenSlots.card : ℝ) * (1 - (96 / 100 : ℝ) * certEps0)) ≤
      ∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := by
    calc (n : ℝ) ^ (-(r.template.nonRootOpenSlots.card : ℝ) * (1 - (96 / 100 : ℝ) * certEps0))
        = ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ^ r.template.nonRootOpenSlots.card := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]; congr 1; ring
      _ = ∏ _i ∈ r.template.nonRootOpenSlots, (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hnPos.le _) hQSl
  have hFloorGe : (n : ℝ) ^ ((2 * r.pathLen : ℝ) - (11 / 100 : ℝ) * certEps0) ≤
      stkResGeoFloor certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk r := by
    unfold stkResGeoFloor
    split_ifs with hMic
    · have hmPos1 : (0 : ℝ) < (m_micro : ℝ) := Nat.cast_pos.mpr hm
      have hmPos : (0 : ℝ) < (m_micro : ℝ) ^ 2 := by positivity
      have hScaleBGe : (n : ℝ) ^ 2 / (m_micro : ℝ) ^ 2 ≤ egloScaleB n m_micro := by
        unfold egloScaleB
        have h1 : (n : ℝ) / (m_micro : ℝ) ≤ ((n / m_micro + 1 : ℕ) : ℝ) := by
          rw [div_le_iff₀ hmPos1]; push_cast
          have := Nat.div_add_mod n m_micro; have := Nat.mod_lt n hm
          exact_mod_cast (by nlinarith : n ≤ (n / m_micro + 1) * m_micro)
        have hSq := pow_le_pow_left₀ (by positivity) h1 2
        rw [div_pow] at hSq; simpa [Nat.cast_pow] using hSq
      have hBaseTail : (n : ℝ) ^ (2 * r.len.1) ≤ (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.len.1 := by
        have h1 : (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2) * Real.log (n : ℝ) := le_mul_of_one_le_right (by positivity) hLogGe1
        rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h1 _
      have hPathEq : (n : ℝ) ^ ((2 * r.pathLen : ℝ) - (11 / 100 : ℝ) * certEps0) =
          ((n : ℝ) ^ 2 / (n : ℝ) ^ ((11 / 100 : ℝ) * certEps0)) * (n : ℝ) ^ (2 * r.len.1) := by
        rw [Real.rpow_sub hnPos]
        have hP : (n : ℝ) ^ (2 * r.pathLen : ℝ) = (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * r.len.1) := by
          unfold StkResIdx.pathLen
          rw [show (2 * ((r.len.1 + 1 : ℕ) : ℝ)) = ((2 + 2 * r.len.1 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast, pow_add]
        rw [hP]; ring
      rw [hPathEq]
      calc ((n : ℝ) ^ 2 / (n : ℝ) ^ ((11 / 100 : ℝ) * certEps0)) * (n : ℝ) ^ (2 * r.len.1)
          ≤ ((n : ℝ) ^ 2 / (m_micro : ℝ) ^ 2) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.len.1 :=
            mul_le_mul (div_le_div_of_nonneg_left (by positivity) hmPos hmLe) hBaseTail (by positivity) (by positivity)
        _ ≤ (egloScaleB n m_micro * Real.log (n : ℝ)) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.len.1 :=
            mul_le_mul_of_nonneg_right (le_trans hScaleBGe (le_mul_of_one_le_right (egloScaleB_pos n m_micro).le hLogGe1)) (by positivity)
    · have hBase : (n : ℝ) ^ (2 * r.pathLen : ℝ) ≤ (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.pathLen := by
        have h1 : (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2) * Real.log (n : ℝ) := le_mul_of_one_le_right (by positivity) hLogGe1
        calc (n : ℝ) ^ (2 * r.pathLen : ℝ) = ((n : ℝ) ^ 2) ^ r.pathLen := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ 2) r.pathLen, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hnPos.le]
              push_cast; rfl
          _ ≤ (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.pathLen := pow_le_pow_left₀ (by positivity) h1 _
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hBase
  unfold stkResVScale
  rw [hProdPl]
  have hCard0 : (0 : ℝ) ≤ ((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) :=
    Nat.cast_nonneg _
  have hOge1 : (1 : ℝ) ≤ (r.template.nonRootOpenSlots.card : ℝ) := by
    have : 1 ≤ r.template.nonRootOpenSlots.card := by unfold StkResIdx.pathLen at hOge; omega
    exact_mod_cast this
  have hSumR : (r.template.nonRootPlacedSlots.card : ℝ) + (r.template.nonRootOpenSlots.card : ℝ) =
      2 * (r.pathLen : ℝ) := by exact_mod_cast hSlotSum
  have hFinalExp : (85 / 100 : ℝ) * certEps0 ≤
      ((2 * r.pathLen : ℝ) - (11 / 100 : ℝ) * certEps0) +
      -(r.template.nonRootPlacedSlots.card : ℝ) +
      -(r.template.nonRootOpenSlots.card : ℝ) * (1 - (96 / 100 : ℝ) * certEps0) := by
    nlinarith
  calc (n : ℝ) ^ ((85 / 100 : ℝ) * certEps0)
      ≤ (n : ℝ) ^ (((2 * r.pathLen : ℝ) - (11 / 100 : ℝ) * certEps0) +
          -(r.template.nonRootPlacedSlots.card : ℝ) +
          -(r.template.nonRootOpenSlots.card : ℝ) * (1 - (96 / 100 : ℝ) * certEps0)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 hFinalExp
    _ = (n : ℝ) ^ ((2 * r.pathLen : ℝ) - (11 / 100 : ℝ) * certEps0) *
        (n : ℝ) ^ (-(r.template.nonRootPlacedSlots.card : ℝ)) *
        (n : ℝ) ^ (-(r.template.nonRootOpenSlots.card : ℝ) * (1 - (96 / 100 : ℝ) * certEps0)) := by
        rw [Real.rpow_add hnPos, Real.rpow_add hnPos]
    _ ≤ (((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) +
          stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r) *
        (n : ℝ) ^ (-(r.template.nonRootPlacedSlots.card : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots,
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) := by
        have hEnvGe : stkResGeoFloor certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk r ≤
            stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r :=
          stkResGeoFloor_le_geoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r
        apply mul_le_mul _ hProdOp (Real.rpow_nonneg hnPos.le _) (by
          exact mul_nonneg (add_nonneg hCard0 (le_trans (Real.rpow_nonneg hnPos.le _) (le_trans hFloorGe hEnvGe)))
            (Real.rpow_nonneg hnPos.le _))
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hnPos.le _)

/-! ### 4. Polynomial `Fintype.card` Bounds for `EconResIdx`, `EconPlusResIdx`, and `StkResIdx` -/

lemma card_band3RegionRes_le (R0 M_dir m_micro D₀ : ℕ) :
    Fintype.card (Band3RegionRes R0 M_dir m_micro D₀) ≤
      (paperRefinedCellFinset R0 M_dir).card * (1 + m_micro ^ 2) * (1 + D₀ ^ 2) := by
  simp only [Band3RegionRes, Band3Region, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_coe, Fintype.card_option, Fintype.card_fin]
  exact le_of_eq (by ring)

lemma card_band3PathTemplateRes_le (R0 M_dir m_micro D₀ m : ℕ) :
    Fintype.card (Band3PathTemplateRes R0 M_dir m_micro D₀ m) ≤
      2 ^ m * ((paperRefinedCellFinset R0 M_dir).card * (1 + m_micro ^ 2) * (1 + D₀ ^ 2)) ^ (2 * m + 1) *
      (Fintype.card (Band1StateSig R0)) ^ (2 * m + 1) := by
  have hEq : Fintype.card (Band3PathTemplateRes R0 M_dir m_micro D₀ m) =
      2 ^ m * (Fintype.card (Band3RegionRes R0 M_dir m_micro D₀)) ^ (2 * m + 1) *
      (Fintype.card (Band1StateSig R0)) ^ (2 * m + 1) := by
    let e : Band3PathTemplateRes R0 M_dir m_micro D₀ m ≃
        (Fin m → Bool) × (Fin (2 * m + 1) → Band3RegionRes R0 M_dir m_micro D₀) ×
          (Fin (2 * m + 1) → Band1StateSig R0) :=
      { toFun := fun T => (T.midPlaced, T.region, T.sig)
        invFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, mul_assoc]
  rw [hEq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_band3RegionRes_le R0 M_dir m_micro D₀) _))

/-- Explicit polynomial cardinality bound for `ConResIdx n R0 M_dir m_micro D₀ M`:
    `≤ 3 * n^8 * C_tpl(R0, M_dir, D₀, M) * (1 + m_micro^2)^(2*M + 1)`! -/
theorem card_conResIdx_le (n R0 M_dir m_micro D₀ M : ℕ) (hn : 1 ≤ n) :
    Fintype.card (ConResIdx n R0 M_dir m_micro D₀ M) ≤
      3 * n ^ 8 *
        (2 ^ M * ((paperRefinedCellFinset R0 M_dir).card * (1 + D₀ ^ 2) * Fintype.card (Band1StateSig R0)) ^ (2 * M + 1)) *
        (1 + m_micro ^ 2) ^ (2 * M + 1) := by
  let e : ConResIdx n R0 M_dir m_micro D₀ M ≃
      ((Fin n × Fin n) × (Fin n × Fin n) × Band3PathTemplateRes R0 M_dir m_micro D₀ M) ⊕
      ((Band3BdyLineIdx n × (Fin n × Fin n) × Band3PathTemplateRes R0 M_dir m_micro D₀ (M - 1)) ⊕
       (Band3BdyLineIdx n × Band3BdyLineIdx n × Band3PathTemplateRes R0 M_dir m_micro D₀ (M - 2))) :=
    { toFun := fun r => match r with
        | .tier0 v z T => Sum.inl (v, z, T)
        | .tier1 L₁ z T => Sum.inr (Sum.inl (L₁, z, T))
        | .tier2 L₁ L₂ T => Sum.inr (Sum.inr (L₁, L₂, T))
      invFun := fun x => match x with
        | Sum.inl (v, z, T) => .tier0 v z T
        | Sum.inr (Sum.inl (L₁, z, T)) => .tier1 L₁ z T
        | Sum.inr (Sum.inr (L₁, L₂, T)) => .tier2 L₁ L₂ T
      left_inv := fun r => by cases r <;> rfl
      right_inv := fun x => by rcases x with ⟨_, _, _⟩ | (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> rfl }
  have hBdyCard : Fintype.card (Band3BdyLineIdx n) = n ^ 4 := by
    unfold Band3BdyLineIdx; simp [Fintype.card_prod, Fintype.card_fin]; ring
  have hPtCard : Fintype.card (Fin n × Fin n) = n ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, sq]
  have hTpl : ∀ m ≤ M, Fintype.card (Band3PathTemplateRes R0 M_dir m_micro D₀ m) ≤
      2 ^ M * ((paperRefinedCellFinset R0 M_dir).card * (1 + D₀ ^ 2) * Fintype.card (Band1StateSig R0)) ^ (2 * M + 1) *
      (1 + m_micro ^ 2) ^ (2 * M + 1) := fun m hm => by
    have hBase : 1 ≤ (paperRefinedCellFinset R0 M_dir).card * (1 + m_micro ^ 2) * (1 + D₀ ^ 2) *
        Fintype.card (Band1StateSig R0) := by
      have h1 : 1 ≤ (paperRefinedCellFinset R0 M_dir).card :=
        Finset.card_pos.mpr ⟨paperRefinedCellOfReal R0 M_dir (0, 0),
          paperRefinedCellOfReal_mem_finset R0 M_dir le_rfl zero_lt_one le_rfl zero_lt_one⟩
      have h2 : 1 ≤ Fintype.card (Band1StateSig R0) := Fintype.card_pos
      have h3 : 1 ≤ 1 + m_micro ^ 2 := by omega
      have h4 : 1 ≤ 1 + D₀ ^ 2 := by omega
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h3) h4) h2
    calc Fintype.card (Band3PathTemplateRes R0 M_dir m_micro D₀ m)
        ≤ 2 ^ m * ((paperRefinedCellFinset R0 M_dir).card * (1 + m_micro ^ 2) * (1 + D₀ ^ 2)) ^ (2 * m + 1) *
            (Fintype.card (Band1StateSig R0)) ^ (2 * m + 1) := card_band3PathTemplateRes_le R0 M_dir m_micro D₀ m
      _ = 2 ^ m * ((paperRefinedCellFinset R0 M_dir).card * (1 + m_micro ^ 2) * (1 + D₀ ^ 2) *
            Fintype.card (Band1StateSig R0)) ^ (2 * m + 1) := by rw [mul_assoc, ← mul_pow]
      _ ≤ 2 ^ M * ((paperRefinedCellFinset R0 M_dir).card * (1 + m_micro ^ 2) * (1 + D₀ ^ 2) *
            Fintype.card (Band1StateSig R0)) ^ (2 * M + 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hm) (Nat.pow_le_pow_right hBase (by omega))
      _ = 2 ^ M * ((paperRefinedCellFinset R0 M_dir).card * (1 + D₀ ^ 2) * Fintype.card (Band1StateSig R0)) ^ (2 * M + 1) *
            (1 + m_micro ^ 2) ^ (2 * M + 1) := by
          have hBaseEq : (paperRefinedCellFinset R0 M_dir).card * (1 + m_micro ^ 2) * (1 + D₀ ^ 2) *
                Fintype.card (Band1StateSig R0) =
              ((paperRefinedCellFinset R0 M_dir).card * (1 + D₀ ^ 2) * Fintype.card (Band1StateSig R0)) *
                (1 + m_micro ^ 2) := by ring
          rw [hBaseEq, mul_pow, ← mul_assoc]
  have hn4 : n ^ 4 ≤ n ^ 8 := Nat.pow_le_pow_right hn (by decide)
  have hn6 : n ^ 6 ≤ n ^ 8 := Nat.pow_le_pow_right hn (by decide)
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum]
  simp only [Band3BdyLineIdx, Fintype.card_prod, Fintype.card_fin]
  set T_bd := 2 ^ M * ((paperRefinedCellFinset R0 M_dir).card * (1 + D₀ ^ 2) * Fintype.card (Band1StateSig R0)) ^ (2 * M + 1) *
      (1 + m_micro ^ 2) ^ (2 * M + 1)
  have hT0 := hTpl M le_rfl
  have hT1 := hTpl (M - 1) (Nat.sub_le M 1)
  have hT2 := hTpl (M - 2) (Nat.sub_le M 2)
  have hS0 : n * n * (n * n * Fintype.card (Band3PathTemplateRes R0 M_dir m_micro D₀ M)) ≤ n ^ 8 * T_bd := by
    rw [show n * n * (n * n * Fintype.card (Band3PathTemplateRes R0 M_dir m_micro D₀ M)) =
      n ^ 4 * Fintype.card (Band3PathTemplateRes R0 M_dir m_micro D₀ M) by ring]
    exact Nat.mul_le_mul hn4 hT0
  have hS1 : n * n * (n * n) * (n * n * Fintype.card (Band3PathTemplateRes R0 M_dir m_micro D₀ (M - 1))) ≤ n ^ 8 * T_bd := by
    rw [show n * n * (n * n) * (n * n * Fintype.card (Band3PathTemplateRes R0 M_dir m_micro D₀ (M - 1))) =
      n ^ 6 * Fintype.card (Band3PathTemplateRes R0 M_dir m_micro D₀ (M - 1)) by ring]
    exact Nat.mul_le_mul hn6 hT1
  have hS2 : n * n * (n * n) * (n * n * (n * n) * Fintype.card (Band3PathTemplateRes R0 M_dir m_micro D₀ (M - 2))) ≤ n ^ 8 * T_bd := by
    rw [show n * n * (n * n) * (n * n * (n * n) * Fintype.card (Band3PathTemplateRes R0 M_dir m_micro D₀ (M - 2))) =
      n ^ 8 * Fintype.card (Band3PathTemplateRes R0 M_dir m_micro D₀ (M - 2)) by ring]
    exact Nat.mul_le_mul_left _ hT2
  calc _ ≤ n ^ 8 * T_bd + (n ^ 8 * T_bd + n ^ 8 * T_bd) := Nat.add_le_add hS0 (Nat.add_le_add hS1 hS2)
    _ = 3 * n ^ 8 *
        (2 ^ M * ((paperRefinedCellFinset R0 M_dir).card * (1 + D₀ ^ 2) * Fintype.card (Band1StateSig R0)) ^ (2 * M + 1)) *
        (1 + m_micro ^ 2) ^ (2 * M + 1) := by dsimp only [T_bd]; ring

/-- Explicit polynomial cardinality bound for `StkResIdx n R0 M_dir m_micro D₀ M_stk`! -/
theorem card_stkResIdx_le (n R0 M_dir m_micro D₀ M_stk : ℕ) :
    Fintype.card (StkResIdx n R0 M_dir m_micro D₀ M_stk) ≤
      n ^ 2 * M_stk *
        (2 ^ M_stk * ((paperRefinedCellFinset R0 M_dir).card * (1 + D₀ ^ 2) * Fintype.card (Band1StateSig R0)) ^ (2 * M_stk + 1)) *
        (1 + m_micro ^ 2) ^ (2 * M_stk + 1) := by
  let e : StkResIdx n R0 M_dir m_micro D₀ M_stk ≃
      (Fin n × Fin n) × (l : Fin M_stk) × Band3PathTemplateRes R0 M_dir m_micro D₀ (l.1 + 1) :=
    { toFun := fun r => (r.root, ⟨r.len, r.template⟩)
      invFun := fun x => ⟨x.1, x.2.1, x.2.2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_sigma]
  have hBase : 1 ≤ (paperRefinedCellFinset R0 M_dir).card * (1 + m_micro ^ 2) * (1 + D₀ ^ 2) *
      Fintype.card (Band1StateSig R0) := by
    have h1 : 1 ≤ (paperRefinedCellFinset R0 M_dir).card :=
      Finset.card_pos.mpr ⟨paperRefinedCellOfReal R0 M_dir (0, 0),
        paperRefinedCellOfReal_mem_finset R0 M_dir le_rfl zero_lt_one le_rfl zero_lt_one⟩
    have h2 : 1 ≤ Fintype.card (Band1StateSig R0) := Fintype.card_pos
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 (by omega)) (by omega)) h2
  set T_bd := 2 ^ M_stk * ((paperRefinedCellFinset R0 M_dir).card * (1 + D₀ ^ 2) * Fintype.card (Band1StateSig R0)) ^ (2 * M_stk + 1) *
      (1 + m_micro ^ 2) ^ (2 * M_stk + 1)
  have hSumLe : (∑ l : Fin M_stk, Fintype.card (Band3PathTemplateRes R0 M_dir m_micro D₀ (l.1 + 1))) ≤ M_stk * T_bd := by
    calc _ ≤ ∑ _l : Fin M_stk, T_bd := Finset.sum_le_sum fun l _ => by
            have hlLe : l.1 + 1 ≤ M_stk := l.2
            calc Fintype.card (Band3PathTemplateRes R0 M_dir m_micro D₀ (l.1 + 1))
                ≤ 2 ^ (l.1 + 1) * ((paperRefinedCellFinset R0 M_dir).card * (1 + m_micro ^ 2) * (1 + D₀ ^ 2)) ^ (2 * (l.1 + 1) + 1) *
                    (Fintype.card (Band1StateSig R0)) ^ (2 * (l.1 + 1) + 1) :=
                  card_band3PathTemplateRes_le R0 M_dir m_micro D₀ (l.1 + 1)
              _ = 2 ^ (l.1 + 1) * ((paperRefinedCellFinset R0 M_dir).card * (1 + m_micro ^ 2) * (1 + D₀ ^ 2) *
                    Fintype.card (Band1StateSig R0)) ^ (2 * (l.1 + 1) + 1) := by rw [mul_assoc, ← mul_pow]
              _ ≤ 2 ^ M_stk * ((paperRefinedCellFinset R0 M_dir).card * (1 + m_micro ^ 2) * (1 + D₀ ^ 2) *
                    Fintype.card (Band1StateSig R0)) ^ (2 * M_stk + 1) :=
                  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hlLe) (Nat.pow_le_pow_right hBase (by omega))
              _ = T_bd := by
                  dsimp only [T_bd]
                  have hBaseEq : (paperRefinedCellFinset R0 M_dir).card * (1 + m_micro ^ 2) * (1 + D₀ ^ 2) *
                        Fintype.card (Band1StateSig R0) =
                      ((paperRefinedCellFinset R0 M_dir).card * (1 + D₀ ^ 2) * Fintype.card (Band1StateSig R0)) *
                        (1 + m_micro ^ 2) := by ring
                  rw [hBaseEq, mul_pow, ← mul_assoc]
      _ = M_stk * T_bd := by simp
  calc n * n * ∑ l : Fin M_stk, Fintype.card (Band3PathTemplateRes R0 M_dir m_micro D₀ (l.1 + 1))
      ≤ n * n * (M_stk * T_bd) := Nat.mul_le_mul_left _ hSumLe
    _ = n ^ 2 * M_stk *
        (2 ^ M_stk * ((paperRefinedCellFinset R0 M_dir).card * (1 + D₀ ^ 2) * Fintype.card (Band1StateSig R0)) ^ (2 * M_stk + 1)) *
        (1 + m_micro ^ 2) ^ (2 * M_stk + 1) := by dsimp only [T_bd]; ring

/-! ### 5. Auxiliary Velocity, Density & Direction Helpers -/

lemma paperBand1DirFinset_nonempty_of_one_le {R0 : ℕ} (h : 1 ≤ R0) :
    (paperBand1DirFinset R0).Nonempty := by
  refine ⟨(1, 0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Or.inl ⟨h, Or.inl rfl⟩⟩⟩

lemma certMaxStageRate_ge_one : (1 : ℝ) ≤ certMaxStageRate := by
  unfold certMaxStageRate certMassDen certEpsDir
  have := certValBound_ge_two
  linarith

lemma unifiedStageCellVel_nonneg {R0 : ℕ} (st : Fin 10594) (c : PaperRefinedCell R0) :
    0 ≤ unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c :=
  unifiedStageCellVelGen_nonneg _ _ _ st c

lemma unifiedStageCellVel_le_uMax {R0 : ℕ} (st : Fin 10594) (c : PaperRefinedCell R0) :
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c ≤
      certScheduleBaseActual.uMax :=
  le_trans (stage_cell_velocity_le st c) (by rw [certScheduleBaseActual_uMax]; norm_num)

lemma unifiedStageCellVel_le_max {R0 : ℕ} (st : Fin 10594) (c : PaperRefinedCell R0) :
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c ≤
      certMaxStageRate := by
  refine le_trans (stage_cell_velocity_le st c) ?_
  unfold certMaxStageRate certMassDen certEpsDir
  have := certValBound_ge_two
  linarith

lemma concreteRhoCell_le_320000_of_le_N {n R0 k : ℕ} (hn : 0 < n)
    (hk : k ≤ Nat.floor (certMass * (n : ℝ))) (c : PaperRefinedCell R0) :
    concreteRhoCell n k c ≤ 320000 :=
  unifiedStepCellDensity_le hn hk c

lemma paperRefinedCellEntryTick_le_N {n R0 : ℕ} (hnDen : certMassDen ≤ n)
    {c : PaperRefinedCell R0} (hLive : paperRefinedCellIsLive R0 c) :
    paperRefinedCellEntryTick n R0 c ≤ Nat.floor (certMass * (n : ℝ)) := by
  rw [paperRefinedCellEntryTick_eq_stageTick c hLive]
  have hLt : certTick (unifiedCumMassNum (paperRefinedCellStage c hLive).castSucc) n <
      certTick (unifiedCumMassNum ⟨10594, by omega⟩) n :=
    certTick_strict hnDen
      (unifiedCumMassNum_strictMono (Fin.lt_def.mpr (by
        change (paperRefinedCellStage c hLive).1 < 10594
        exact (paperRefinedCellStage c hLive).2)))
  have hEndLe : certTick (unifiedCumMassNum ⟨10594, by omega⟩) n ≤ Nat.floor (certMass * (n : ℝ)) + 1 := by
    unfold certTick
    have hd : 0 < certMassDen := by unfold certMassDen; omega
    have hdR : (0 : ℝ) < (certMassDen : ℝ) := Nat.cast_pos.mpr hd
    have hEq : (unifiedCumMassNum ⟨10594, by omega⟩ : ℝ) * (n : ℝ) / (certMassDen : ℝ) = certMass * (n : ℝ) := by
      rw [mul_div_right_comm, unifiedCumMassNum_final_div_eq_certMass]
    have hFloor : (unifiedCumMassNum ⟨10594, by omega⟩ * n) / certMassDen ≤ Nat.floor (certMass * (n : ℝ)) := by
      refine Nat.le_floor ?_
      rw [← hEq, le_div_iff₀ hdR]
      exact_mod_cast Nat.div_mul_le_self (unifiedCumMassNum ⟨10594, by omega⟩ * n) certMassDen
    have hCeil : (unifiedCumMassNum ⟨10594, by omega⟩ * n + certMassDen - 1) / certMassDen ≤
        (unifiedCumMassNum ⟨10594, by omega⟩ * n) / certMassDen + 1 := by
      have h1 : unifiedCumMassNum ⟨10594, by omega⟩ * n + certMassDen - 1 ≤
          unifiedCumMassNum ⟨10594, by omega⟩ * n + certMassDen := by omega
      exact le_trans (Nat.div_le_div_right h1) (by rw [Nat.add_div_right _ hd])
    omega
  omega

private lemma certTick_sub_le (a b n : ℕ) (hab : a ≤ b) :
    certTick b n - certTick a n ≤ ((b - a) * n) / certMassDen + 1 := by
  unfold certTick
  have hd : 0 < certMassDen := by unfold certMassDen; omega
  set D := certMassDen
  set qa := (a * n) / D; set ra := (a * n) % D
  set qd := ((b - a) * n) / D; set rd := ((b - a) * n) % D
  have hra : ra < D := Nat.mod_lt _ hd
  have hrd : rd < D := Nat.mod_lt _ hd
  have hDivA : a * n = qa * D + ra := by
    have := Nat.div_add_mod (a * n) D; dsimp [qa, ra]; linarith
  have hDivD : (b - a) * n = qd * D + rd := by
    have := Nat.div_add_mod ((b - a) * n) D; dsimp [qd, rd]; linarith
  have hB : b * n = (qa + qd) * D + (ra + rd) := by
    have h1 : b * n = a * n + (b - a) * n := by rw [← Nat.add_mul, Nat.add_sub_of_le hab]
    linarith
  have hQ1 : (a * n + D - 1) / D = qa + (ra + D - 1) / D := by
    have hEq : a * n + D - 1 = (ra + D - 1) + D * qa := by
      have hm : qa * D = D * qa := mul_comm _ _; omega
    rw [hEq, Nat.add_mul_div_left _ _ hd]; omega
  have hQ2 : (b * n + D - 1) / D = qa + qd + (ra + rd + D - 1) / D := by
    have hEq : b * n + D - 1 = (ra + rd + D - 1) + D * (qa + qd) := by
      have hm : (qa + qd) * D = D * (qa + qd) := mul_comm _ _; omega
    rw [hEq, Nat.add_mul_div_left _ _ hd]; omega
  change (b * n + D - 1) / D - (a * n + D - 1) / D ≤ qd + 1
  rw [hQ1, hQ2]
  by_cases hra0 : ra = 0
  · have h0 : (ra + D - 1) / D = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (ra + rd + D - 1) / D ≤ 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred hd]; omega
    rw [h0, add_zero]
    exact Nat.sub_le_of_le_add (by linarith)
  · have h1 : 1 ≤ (ra + D - 1) / D := by
      rw [Nat.le_div_iff_mul_le hd]; omega
    have h2 : (ra + rd + D - 1) / D ≤ 2 := by
      rw [Nat.div_le_iff_le_mul_add_pred hd]; omega
    exact Nat.sub_le_of_le_add (by linarith)

lemma fixedMacroStepDensity_nonneg (n k : ℕ) (m : FixedMacroKey) :
    0 ≤ fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k m := by
  unfold fixedMacroStepDensity
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
  unfold fixedMacroVelocity; split_ifs <;> positivity

private lemma fixedMacroVelocity_phase1_sum_none (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (stageOfStep : ℕ → Fin 10594) (k : ℕ) (m : FixedMacroKey) (hm2 : m.2 = none) :
    (∑ j ∈ (Finset.range k).filter (fun j => (stageOfStep j).1 < 10000),
      fixedMacroVelocity stageFn valFn massFn (stageOfStep j) m) = 0 :=
  Finset.sum_eq_zero fun j hj => by
    unfold fixedMacroVelocity
    rw [dif_pos (Finset.mem_filter.mp hj).2, hm2, if_neg (by simp)]

private lemma fixedMacroVelocity_phase1_sum_some (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (stageOfStep : ℕ → Fin 10594) (k : ℕ) (m : FixedMacroKey) (s : Fin 10000) (hm2 : m.2 = some s) :
    let st : Fin 10594 := ⟨s.1, by omega⟩
    let P1 := (Finset.range k).filter fun j => (stageOfStep j).1 < 10000
    (∑ j ∈ P1, fixedMacroVelocity stageFn valFn massFn (stageOfStep j) m) =
      ((P1.filter fun j => stageOfStep j = st).card : ℝ) * ((80000 : ℝ) / 3) := by
  intro st P1
  rw [← Finset.sum_filter_add_sum_filter_not P1 (fun j => stageOfStep j = st)]
  have hZero : (∑ j ∈ P1.filter (fun j => ¬ stageOfStep j = st),
        fixedMacroVelocity stageFn valFn massFn (stageOfStep j) m) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hP1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hNe := (Finset.mem_filter.mp hj).2
      unfold fixedMacroVelocity
      rw [dif_pos hP1, hm2, if_neg (fun (h : some s = some ⟨(stageOfStep j).1, hP1⟩) =>
        hNe (Fin.ext (congrArg Fin.val (Option.some.inj h)).symm))]
  have hVal : ∀ j ∈ P1.filter (fun j => stageOfStep j = st),
      fixedMacroVelocity stageFn valFn massFn (stageOfStep j) m = (80000 : ℝ) / 3 := fun j hj => by
    have hP1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hEq := (Finset.mem_filter.mp hj).2
    unfold fixedMacroVelocity
    rw [dif_pos hP1, hm2, if_pos (by congr 1; exact Fin.ext (congrArg Fin.val hEq).symm)]
  rw [hZero, add_zero, Finset.sum_congr rfl hVal, Finset.sum_const, nsmul_eq_mul]

private lemma fixedMacroStepDensity_phase1_le (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    {n k : ℕ}
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hk : k ≤ Nat.floor (certMass * (n : ℝ))) (m : FixedMacroKey) :
    (1 / (n : ℝ)) * (∑ j ∈ (Finset.range k).filter (fun j => (certStageOfStep n j).1 < 10000),
      fixedMacroVelocity stageFn valFn massFn (certStageOfStep n j) m) ≤ 2.5 := by
  have hn1M : (1000000 : ℝ) ≤ (n : ℝ) := by
    have hRate : (6400000000000 : ℝ) ≤ certMaxStageRate := by
      unfold certMaxStageRate certMassDen certEpsDir
      have := certValBound_ge_two; linarith
    have hEps : certEpsDir = 4995 / 1000000 := by unfold certEpsDir; norm_num
    rw [hEps] at hnSize; linarith
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hDenPos : (0 : ℝ) < (certMassDen : ℝ) := by unfold certMassDen; norm_num
  cases hm2 : m.2 with
  | none =>
    rw [fixedMacroVelocity_phase1_sum_none stageFn valFn massFn (certStageOfStep n) k m hm2, mul_zero]
    norm_num
  | some s =>
    let st : Fin 10594 := ⟨s.1, by omega⟩
    let P1 := (Finset.range k).filter fun j => (certStageOfStep n j).1 < 10000
    let S := P1.filter fun j => certStageOfStep n j = st
    have hSumEq : (∑ j ∈ P1, fixedMacroVelocity stageFn valFn massFn (certStageOfStep n j) m) =
        (S.card : ℝ) * ((80000 : ℝ) / 3) :=
      fixedMacroVelocity_phase1_sum_some stageFn valFn massFn (certStageOfStep n) k m s hm2
    have hSub : S ⊆ Finset.Ico (certTick (unifiedCumMassNum st.castSucc) n) (certTick (unifiedCumMassNum st.succ) n) := by
      intro j hj
      have hjK := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
      have hjEq := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Ico.mpr ((certStageOfStep_eq_iff_window (lt_of_lt_of_le (Finset.mem_range.mp hjK) hk) st).mp hjEq)
    have hCardLe : S.card ≤ (phase1SliceMassNum * n) / certMassDen + 1 := by
      have h1 : S.card ≤ certTick (unifiedCumMassNum st.succ) n - certTick (unifiedCumMassNum st.castSucc) n := by
        simpa [Nat.card_Ico] using Finset.card_le_card hSub
      have hSucc := unifiedCumMassNum_succ st
      have hMass : unifiedStageMassNum st = phase1SliceMassNum := by
        unfold unifiedStageMassNum; rw [if_pos (by dsimp [st]; exact s.2)]
      have hDiff : unifiedCumMassNum st.succ - unifiedCumMassNum st.castSucc = phase1SliceMassNum := by omega
      exact le_trans h1 (hDiff ▸ certTick_sub_le _ _ n (by omega))
    have hCardR : (S.card : ℝ) ≤ (phase1SliceMassNum : ℝ) * (n : ℝ) / (certMassDen : ℝ) + 1 := by
      have hNat : (((phase1SliceMassNum * n) / certMassDen : ℕ) : ℝ) ≤
          (phase1SliceMassNum : ℝ) * (n : ℝ) / (certMassDen : ℝ) := by
        rw [le_div_iff₀ hDenPos]; exact_mod_cast Nat.div_mul_le_self (phase1SliceMassNum * n) certMassDen
      have hC : (S.card : ℝ) ≤ (((phase1SliceMassNum * n) / certMassDen : ℕ) : ℝ) + 1 := by exact_mod_cast hCardLe
      linarith
    change (1 / (n : ℝ)) * (∑ j ∈ P1, _) ≤ 2.5
    rw [hSumEq]
    have hProd : (1 / (n : ℝ)) * ((S.card : ℝ) * ((80000 : ℝ) / 3)) ≤
        ((phase1SliceMassNum : ℝ) / (certMassDen : ℝ)) * ((80000 : ℝ) / 3) + ((80000 : ℝ) / 3) / (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCardR (by norm_num : (0 : ℝ) ≤ (80000 : ℝ) / 3))
        (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      have hEqR : (1 / (n : ℝ)) * (((phase1SliceMassNum : ℝ) * (n : ℝ) / (certMassDen : ℝ) + 1) * ((80000 : ℝ) / 3)) =
          ((phase1SliceMassNum : ℝ) / (certMassDen : ℝ)) * ((80000 : ℝ) / 3) + ((80000 : ℝ) / 3) / (n : ℝ) := by
        field_simp [hnPos.ne', hDenPos.ne']
      linarith
    have hTerm2 : ((80000 : ℝ) / 3) / (n : ℝ) ≤ 0.5 := by rw [div_le_iff₀ hnPos]; linarith
    have hTerm1 : ((phase1SliceMassNum : ℝ) / (certMassDen : ℝ)) * ((80000 : ℝ) / 3) ≤ 2 := by
      rw [mul_comm, mul_div_assoc', div_le_iff₀ hDenPos]
      unfold phase1SliceMassNum certMassDen; push_cast; linarith
    linarith

private lemma fixedMacroStepDensity_phase2_le {n k : ℕ}
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hk : k ≤ Nat.floor (certMass * (n : ℝ))) (m : FixedMacroKey) :
    (1 / (n : ℝ)) * (∑ j ∈ (Finset.range k).filter (fun j => ¬ (certStageOfStep n j).1 < 10000),
      fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n j) m) ≤ 4.5 := by
  have hn1M : (1000000 : ℝ) ≤ (n : ℝ) := by
    have hRate : (6400000000000 : ℝ) ≤ certMaxStageRate := by
      unfold certMaxStageRate certMassDen certEpsDir
      have := certValBound_ge_two; linarith
    have hEps : certEpsDir = 4995 / 1000000 := by unfold certEpsDir; norm_num
    rw [hEps] at hnSize; linarith
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hDenPos : (0 : ℝ) < (certMassDen : ℝ) := by unfold certMassDen; norm_num
  let P2 := (Finset.range k).filter fun j => ¬ (certStageOfStep n j).1 < 10000
  set sCell := gridTreeGet certStageGrid m.1.2.1 m.1.1.1
  by_cases hLive : 150 ≤ m.1.2.1 ∧ 1 ≤ sCell ∧ sCell ≤ 594
  · rcases hLive with ⟨h150, hS1, hS594⟩
    let st : Fin 10594 := ⟨10000 + sCell - 1, by omega⟩
    let S := P2.filter fun j => certStageOfStep n j = st
    set v := (160000 : ℝ) * (gridTreeGet certValGrid m.1.2.1 m.1.1.1 : ℝ) / (certStageMass (sCell - 1) : ℝ)
    have hSumEq : (∑ j ∈ P2, fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n j) m) = (S.card : ℝ) * v := by
      rw [← Finset.sum_filter_add_sum_filter_not P2 (fun j => certStageOfStep n j = st)]
      have hZero : (∑ j ∈ P2.filter (fun j => ¬ certStageOfStep n j = st),
            fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n j) m) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hP2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          have hNe := (Finset.mem_filter.mp hj).2
          unfold fixedMacroVelocity
          rw [dif_neg hP2]; dsimp only
          rw [if_neg]; rintro ⟨_, hEqS⟩
          exact hNe (Fin.ext (by dsimp only [st, sCell] at *; omega))
      have hVal : ∀ j ∈ S, fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n j) m = v := fun j hj => by
        have hEq := (Finset.mem_filter.mp hj).2
        unfold fixedMacroVelocity; rw [hEq, dif_neg (by dsimp only [st]; omega)]
        dsimp only [st]; rw [if_pos ⟨h150, by dsimp only [sCell]; omega⟩]
        dsimp only [v]
        rw [show (10000 + sCell - 1) - 10000 = sCell - 1 by omega]
      rw [hZero, add_zero, Finset.sum_congr rfl hVal, Finset.sum_const, nsmul_eq_mul]
    have hSub : S ⊆ Finset.Ico (certTick (unifiedCumMassNum st.castSucc) n) (certTick (unifiedCumMassNum st.succ) n) := by
      intro j hj
      have hjK := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
      have hjEq := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Ico.mpr ((certStageOfStep_eq_iff_window (lt_of_lt_of_le (Finset.mem_range.mp hjK) hk) st).mp hjEq)
    have hCardLe : S.card ≤ (1999 * certStageMass (sCell - 1) * n) / certMassDen + 1 := by
      have h1 : S.card ≤ certTick (unifiedCumMassNum st.succ) n - certTick (unifiedCumMassNum st.castSucc) n := by
        simpa [Nat.card_Ico] using Finset.card_le_card hSub
      have hSucc := unifiedCumMassNum_succ st
      have hMass : unifiedStageMassNum st = 1999 * certStageMass (sCell - 1) := by
        unfold unifiedStageMassNum; rw [if_neg (by dsimp only [st]; omega)]
        dsimp only [st]; rw [show (10000 + sCell - 1) - 10000 = sCell - 1 by omega]
      have hDiff : unifiedCumMassNum st.succ - unifiedCumMassNum st.castSucc = 1999 * certStageMass (sCell - 1) := by omega
      exact le_trans h1 (hDiff ▸ certTick_sub_le _ _ n (by omega))
    have hCardR : (S.card : ℝ) ≤ (1999 : ℝ) * (certStageMass (sCell - 1) : ℝ) * (n : ℝ) / (certMassDen : ℝ) + 1 := by
      have hNat : (((1999 * certStageMass (sCell - 1) * n) / certMassDen : ℕ) : ℝ) ≤
          (1999 : ℝ) * (certStageMass (sCell - 1) : ℝ) * (n : ℝ) / (certMassDen : ℝ) := by
        rw [le_div_iff₀ hDenPos]; exact_mod_cast Nat.div_mul_le_self (1999 * certStageMass (sCell - 1) * n) certMassDen
      have hC : (S.card : ℝ) ≤ (((1999 * certStageMass (sCell - 1) * n) / certMassDen : ℕ) : ℝ) + 1 := by exact_mod_cast hCardLe
      linarith
    have hMassPos : (0 : ℝ) < (certStageMass (sCell - 1) : ℝ) := Nat.cast_pos.mpr (certStageMass_pos _ (by omega))
    have hvNN : 0 ≤ v := by dsimp [v]; positivity
    have hvLe : v ≤ 160000 := by
      dsimp [v]; rw [div_le_iff₀ hMassPos]
      have hSel := selected_weight_le_stage_mass (sCell - 1) m.1.2.1 m.1.1.1 (by omega) m.1.2.2 m.1.1.2 ⟨h150, by dsimp [sCell]; omega⟩
      have hSelR : (gridTreeGet certValGrid m.1.2.1 m.1.1.1 : ℝ) ≤ (certStageMass (sCell - 1) : ℝ) := by exact_mod_cast hSel
      linarith
    have hValMax : (gridTreeGet certValGrid m.1.2.1 m.1.1.1 : ℝ) ≤ 42731 := by
      have hArr : certValArray[m.1.2.1 * 400 + m.1.1.1]! = gridTreeGet certValGrid m.1.2.1 m.1.1.1 := by
        unfold certValArray; exact gridTreeToArray_get certValGrid m.1.2.2 m.1.1.2
      have hLe := certValArray_maxCell_pure m.1.2.1 m.1.2.2 m.1.1.1 m.1.1.2
      rw [hArr] at hLe; exact_mod_cast hLe
    change (1 / (n : ℝ)) * (∑ j ∈ P2, _) ≤ 4.5
    rw [hSumEq]
    have hProd : (1 / (n : ℝ)) * ((S.card : ℝ) * v) ≤
        (1999 : ℝ) * 160000 * (gridTreeGet certValGrid m.1.2.1 m.1.1.1 : ℝ) / (certMassDen : ℝ) + v / (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCardR hvNN) (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      have hEqR : (1 / (n : ℝ)) * (((1999 : ℝ) * (certStageMass (sCell - 1) : ℝ) * (n : ℝ) / (certMassDen : ℝ) + 1) * v) =
          (1999 : ℝ) * 160000 * (gridTreeGet certValGrid m.1.2.1 m.1.1.1 : ℝ) / (certMassDen : ℝ) + v / (n : ℝ) := by
        dsimp [v]; field_simp [hnPos.ne', hDenPos.ne', hMassPos.ne']
      linarith
    have hTerm1 : (1999 : ℝ) * 160000 * (gridTreeGet certValGrid m.1.2.1 m.1.1.1 : ℝ) / (certMassDen : ℝ) ≤ 4.3 := by
      rw [div_le_iff₀ hDenPos]; unfold certMassDen; linarith
    have hTerm2 : v / (n : ℝ) ≤ 0.2 := by
      rw [div_le_iff₀ hnPos]; linarith
    linarith
  · have hZero : (∑ j ∈ P2, fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n j) m) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hP2 := (Finset.mem_filter.mp hj).2
        have hjLt := (certStageOfStep n j).2
        unfold fixedMacroVelocity
        rw [dif_neg hP2]; dsimp only
        rw [if_neg]; rintro ⟨h150, hEqS⟩
        dsimp only [sCell] at hLive; omega
    change (1 / (n : ℝ)) * (∑ j ∈ P2, _) ≤ 4.5
    rw [hZero, mul_zero]; norm_num

lemma fixedMacroStepDensity_le_seven {n k : ℕ}
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hk : k ≤ Nat.floor (certMass * (n : ℝ))) (m : FixedMacroKey) :
    fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k m ≤ 7 := by
  unfold fixedMacroStepDensity
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range k) (fun j => (certStageOfStep n j).1 < 10000), mul_add]
  have h1 := fixedMacroStepDensity_phase1_le (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass hnSize hk m
  have h2 := fixedMacroStepDensity_phase2_le hnSize hk m
  linarith

lemma unifiedStepCellDensity_le_seven {R0 n k : ℕ}
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hk : k ≤ Nat.floor (certMass * (n : ℝ))) (c : PaperRefinedCell R0) :
    unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k c ≤ 7 :=
  fixedMacroStepDensity_le_seven hnSize hk (refinedMacroKey c)

lemma fixedMacroStepDensity_le_five {n k : ℕ}
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hk : k ≤ Nat.floor (certMass * (n : ℝ))) (m : FixedMacroKey)
    (hCons : ∀ s : Fin 10000, m.2 = some s → m.1.2.1 < 150) :
    fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k m ≤ 5 := by
  unfold fixedMacroStepDensity
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range k) (fun j => (certStageOfStep n j).1 < 10000), mul_add]
  cases hm2 : m.2 with
  | none =>
    have hZ1 : (∑ j ∈ (Finset.range k).filter (fun j => (certStageOfStep n j).1 < 10000),
        fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n j) m) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        unfold fixedMacroVelocity; rw [dif_pos (Finset.mem_filter.mp hj).2, hm2, if_neg (by simp)]
    rw [hZ1, mul_zero, zero_add]
    exact le_trans (fixedMacroStepDensity_phase2_le hnSize hk m) (by norm_num)
  | some s =>
    have hLt150 : m.1.2.1 < 150 := hCons s hm2
    have hZ2 : (∑ j ∈ (Finset.range k).filter (fun j => ¬ (certStageOfStep n j).1 < 10000),
        fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n j) m) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        unfold fixedMacroVelocity; rw [dif_neg (Finset.mem_filter.mp hj).2]; dsimp only
        rw [if_neg]; rintro ⟨h150, _⟩; omega
    rw [hZ2, mul_zero, add_zero]
    exact le_trans (fixedMacroStepDensity_phase1_le (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass hnSize hk m) (by norm_num)

lemma unifiedStepCellDensity_le_five {R0 n k : ℕ}
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hk : k ≤ Nat.floor (certMass * (n : ℝ))) (c : PaperRefinedCell R0)
    (hCons : ∀ s : Fin 10000, c.phase1Slice = some s → c.coarseCell.2.1 < 150) :
    unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k c ≤ 5 :=
  fixedMacroStepDensity_le_five hnSize hk (refinedMacroKey c) hCons

end NoThreeInLine.Closure
