import NoThreeInLine.Closure.ConcretePaperProcess

/-!
# Fixed-Stage Window Cell-Selection Expectations (`ConcretePaperProcessWindow`)

Factored cleanly out of `ConcretePaperProcess.lean` (keeping the exact same namespace
`NoThreeInLine.Closure`, theorem names, statements, and proofs) so that downstream
fixed-stage window modules (`ConcreteConStageWindow`, `ConcreteConPowerWindow`,
`ConcreteConWindowReference`, `ConcreteConFrozenWindow`) compile cleanly while keeping
`ConcretePaperProcess.lean` cache-compatible with the preverified 75-module Linux build cache.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process

/-- On a window contained in one stage, the cell selection law is constant at every step. -/
theorem concretePaperSpecFull_stageWindow_cellExpect
    {n k₀ m : ℕ} (hn : 0 < n) (R₀ M_dir RB2 : ℕ) (C₀ uMax eta1 : ℝ)
    (stage : Fin 10594) (hStage : ∀ t : Fin m, certStageOfStep n (k₀ + t.1) = stage)
    (c : PaperRefinedCell R₀) :
    let spec := concretePaperSpecFull hn R₀ M_dir RB2 C₀ uMax eta1
    (∑ t : Fin m, if c ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c else 0) =
      if c ∈ unifiedStageActiveCells R₀ M_dir stage then
        (m : ℝ) * unifiedStagePCell R₀ M_dir stage c else 0 := by
  intro spec
  have hStep (t : Fin m) :
      (if c ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c else 0) =
        if c ∈ unifiedStageActiveCells R₀ M_dir stage then
          unifiedStagePCell R₀ M_dir stage c else 0 := by
    change (if c ∈ unifiedStageActiveCells R₀ M_dir (certStageOfStep n (k₀ + t.1)) then
      unifiedStagePCell R₀ M_dir (certStageOfStep n (k₀ + t.1)) c else 0) = _
    rw [hStage t]
  simp_rw [hStep]
  split_ifs <;> simp [Finset.sum_const, nsmul_eq_mul]

/-- Active cells have the required mean bounds once a stage-wise lower bound is fixed. -/
theorem concretePaperSpecFull_stageWindow_cellExpect_bounds
    {n k₀ m : ℕ} (hn : 0 < n) (R₀ M_dir RB2 : ℕ) (C₀ uMax eta1 : ℝ)
    (stage : Fin 10594) (hStage : ∀ t : Fin m, certStageOfStep n (k₀ + t.1) = stage)
    (c : PaperRefinedCell R₀) (hc : c ∈ unifiedStageActiveCells R₀ M_dir stage)
    {p_min : ℝ} (hMin : p_min ≤ unifiedStagePCell R₀ M_dir stage c) :
    let spec := concretePaperSpecFull hn R₀ M_dir RB2 C₀ uMax eta1
    let mean := ∑ t : Fin m, if c ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c else 0
    (m : ℝ) * p_min ≤ mean ∧ mean ≤ (m : ℝ) := by
  have hNorm := unifiedStagePCell_sum_one R₀ M_dir stage
  have hLeOne : unifiedStagePCell R₀ M_dir stage c ≤ 1 := by
    rw [← hNorm]
    exact Finset.single_le_sum (fun d _ => unifiedStagePCell_nonneg R₀ M_dir stage d) hc
  intro spec mean
  have hMean : mean = (m : ℝ) * unifiedStagePCell R₀ M_dir stage c := by
    simpa only [hc, ↓reduceIte] using
      (concretePaperSpecFull_stageWindow_cellExpect hn R₀ M_dir RB2 C₀ uMax eta1 stage hStage c)
  rw [hMean]
  refine ⟨mul_le_mul_of_nonneg_left hMin (Nat.cast_nonneg _), ?_⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hLeOne (Nat.cast_nonneg m)

/-- A window that is short relative to the open set has a small visit mean per open point. -/
theorem concretePaperSpecFull_stageWindow_cellExpect_div_le
    {n k₀ m : ℕ} (hn : 0 < n) (R₀ M_dir RB2 : ℕ) (C₀ uMax eta1 : ℝ)
    (stage : Fin 10594) (hStage : ∀ t : Fin m, certStageOfStep n (k₀ + t.1) = stage)
    (c : PaperRefinedCell R₀) (hc : c ∈ unifiedStageActiveCells R₀ M_dir stage)
    {openCount : ℕ} (hOpen : 0 < openCount) {p : ℝ}
    (hLength : (m : ℝ) ≤ p * (openCount : ℝ)) :
    let spec := concretePaperSpecFull hn R₀ M_dir RB2 C₀ uMax eta1
    (∑ t : Fin m, if c ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c else 0) /
      (openCount : ℝ) ≤ p := by
  have hMean := (concretePaperSpecFull_stageWindow_cellExpect_bounds hn R₀ M_dir RB2 C₀ uMax
    eta1 stage hStage c hc (unifiedStagePCell_nonneg R₀ M_dir stage c)).2
  exact (div_le_iff₀ (Nat.cast_pos.mpr hOpen)).mpr (hMean.trans hLength)

end NoThreeInLine.Closure
