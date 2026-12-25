import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import NoThreeInLine.Continuum.CertM400PureDirCap
import NoThreeInLine.Closure.ConcreteBand1ODETracking
import NoThreeInLine.Closure.ConcreteGloSharpQSl
import NoThreeInLine.Closure.ConcreteConStkTails

/-!
# Concrete Acyclic Parameters, Core Global Rules, and Deterministic Redundancy (`ConcreteFourRulesDef`)

Fixes the exact acyclic parameter package `certScheduleBaseActual` matching the real
`cert_M400_g2.5.txt` process (`uMax = 160000`, `rhoMax = 5`, `uMin = 1/10000`, `T = certMass`,
`eps0 = certEps0`, `epsDir = certEpsDir`), proves:
1. Active refined cells `c ∈ spec.A_cur k` are live (`paperRefinedCellIsLive`), satisfy
   `k ≤ paperRefinedCellExitTick n R0 c`, and carry strictly positive Lebesgue area bounded below
   by an `n`-independent `a_min > 0`;
2. Given ONLY `hPhase2Cert` (plus the already kernel-verified `certM400_all_directions_pure`),
   the reference open-site count obeys `c_qRef * n^{1 + 0.96 * certEps0} ≤ concreteQRef k c`
   and `2 ≤ concreteQRef k c` for all large `n` and all active cells `c ∈ spec.A_cur k`;
3. Exact lattice-chord upper bound on every refined cell and Band-1 line:
   `|(cellPts c ∩ linePts l)| ≤ lambdaLine (1_{poly(c)}) l.dir pt.1 pt.2 * n + 1`,
   summing across `A_cur k` to `≤ (band1BarLambda + 0.002 * certEpsDir) / n`;
4. Concrete core global tracking rules `ruleGloMacroOpenTrack` + `ruleGloBand1LineOpenTrack`
   (`ruleGloCore`) that **deterministically discharge ALL THREE** core obligations of
   `ConcretePaperFullFourTails`:
   - `hTrackImpliesNoEmpty` (`¬ ruleGloOpenLower spec concreteEmptyThresh`),
   - `hTrackImpliesSlack` (`¬ ruleGloBand1Slack spec`),
   - `hTrackImpliesTarget` (`¬ ruleGloTargetLeOne spec`)!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical MeasureTheory intervalIntegral NoThreeInLine NoThreeInLine.Continuum
open NoThreeInLine.Process NoThreeInLine.Geometry NoThreeInLine.Prob

/-! ### 1. Exact Acyclic Schedule Parameters Matching `cert_M400_g2.5.txt` -/

/-- Exact `ScheduleBase` whose `uMax = 165000` (with 3.1% multiplicative cushion above the proved
    `stage_cell_velocity_le` bound `160000`) and `rhoMax = 5` match `concretePaperSpecFull`. -/
noncomputable def certScheduleBaseActual : ScheduleBase where
  T := certMass
  rhoMax := 5
  uMin := 1 / 10000
  uMax := 165000
  eps0 := certEps0
  epsDir := certEpsDir
  psiT := certMass
  maxPsiDeriv := 2
  hT_pos := by unfold certMass; norm_num
  hT_lt2 := by unfold certMass; norm_num
  hrhoMax_pos := by norm_num
  huMin_pos := by norm_num
  huMax_ge1 := by norm_num
  huMin_le := by norm_num
  heps0_pos := by unfold certEps0; norm_num
  heps0_lt1 := by unfold certEps0; norm_num
  hepsDir_pos := by unfold certEpsDir; norm_num
  hepsDir_le1 := by unfold certEpsDir; norm_num
  hpsiT_pos := by unfold certMass; norm_num
  hmaxPsi_ge1 := by norm_num

lemma certScheduleBaseActual_T : certScheduleBaseActual.T = certMass := rfl
lemma certScheduleBaseActual_eps0 : certScheduleBaseActual.eps0 = certEps0 := rfl
lemma certScheduleBaseActual_epsDir : certScheduleBaseActual.epsDir = certEpsDir := rfl
lemma certScheduleBaseActual_uMax : certScheduleBaseActual.uMax = 165000 := rfl

lemma certScheduleBaseActual_band2_budget :
    20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax *
      certScheduleBaseActual.eta1 * certMass ≤ certEps0 / 100 := by
  have h := certScheduleBaseActual.band2_total_drift_le
  rw [certScheduleBaseActual_T, certScheduleBaseActual_eps0] at h
  linarith

/-! ### 2. Active-Cell Liveness, Positive Area Lower Bound, and `concreteQRef ≥ 2` -/

/-- If a refined cell `c` has `0 < polyArea R0 M_dir c` and `150 ≤ c.coarseCell.2.1`, then its
    `phase1Slice` must be `none` (since `y ≥ 150/400 = 3/8` everywhere on `paperRefinedPoly c`). -/
lemma phase1Slice_eq_none_of_pos_area_and_ge150 {R0 M_dir : ℕ} {c : PaperRefinedCell R0}
    (hArea : 0 < polyArea R0 M_dir c) (h150 : 150 ≤ c.coarseCell.2.1) :
    c.phase1Slice = none := by
  have hNE : (paperRefinedPoly R0 M_dir c).Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    unfold polyArea at hArea
    rw [hEmpty] at hArea
    simp at hArea
  rcases hNE with ⟨p, hp⟩
  have hCell := hp.2.2.2.2
  have hCoarse := congrArg PaperRefinedCell.coarseCell hCell
  have hSlice := congrArg PaperRefinedCell.phase1Slice hCell
  unfold paperRefinedCellOfReal at hCoarse hSlice
  dsimp only at hCoarse hSlice
  simp only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, and_self, ↓reduceDIte] at hCoarse
  have hyFl : Nat.floor (400 * p.2) = c.coarseCell.2.1 := congrArg (fun q : M400Cell => q.2.1) hCoarse
  have hyGe150 : (150 : ℝ) ≤ 400 * p.2 := by
    have h1 : (c.coarseCell.2.1 : ℝ) ≤ 400 * p.2 := by
      rw [← hyFl]; exact Nat.floor_le (by linarith [hp.2.2.1])
    have h2 : (150 : ℝ) ≤ (c.coarseCell.2.1 : ℝ) := by exact_mod_cast h150
    linarith
  have hNotLt : ¬ (p.2 < 3 / 8) := by linarith
  rw [← hSlice]
  unfold phase1HorizSliceReal
  rw [dif_neg (fun h => hNotLt h.2)]

/-- Polymorphic active-cell membership decoding (avoids unfolding `certStageGrid`). -/
lemma unifiedStageActiveCellsGen_mem_cases (stageFn : ℕ → ℕ → ℕ) {R0 M_dir : ℕ}
    (st : Fin 10594) {c : PaperRefinedCell R0}
    (hc : c ∈ unifiedStageActiveCellsGen stageFn R0 M_dir st) :
    c ∈ paperRefinedCellFinset R0 M_dir ∧
    0 < polyArea R0 M_dir c ∧
    ((∃ h1 : st.1 < 10000, c.phase1Slice = some ⟨st.1, h1⟩) ∨
     (¬ st.1 < 10000 ∧ c.phase1Slice = none ∧ 150 ≤ c.coarseCell.2.1 ∧
      stageFn c.coarseCell.2.1 c.coarseCell.1.1 = (st.1 - 10000) + 1)) := by
  unfold unifiedStageActiveCellsGen at hc
  by_cases h1 : st.1 < 10000
  · rw [dif_pos h1] at hc
    rcases Finset.mem_filter.mp hc with ⟨hSlMem, hArea⟩
    unfold phase1SliceCells at hSlMem
    rcases Finset.mem_filter.mp hSlMem with ⟨hFin, hSlEq⟩
    exact ⟨hFin, hArea, Or.inl ⟨h1, hSlEq⟩⟩
  · rw [dif_neg h1] at hc
    dsimp only at hc
    rcases Finset.mem_filter.mp hc with ⟨hFin, hArea, h150, hStEq⟩
    exact ⟨hFin, hArea, Or.inr ⟨h1, phase1Slice_eq_none_of_pos_area_and_ge150 hArea h150, h150, hStEq⟩⟩

private lemma paperRefinedCell_active_properties_aux {n R0 M_dir k : ℕ}
    (stageFn : ℕ → ℕ → ℕ) (cumNum : ℕ → ℕ) (st : Fin 10594)
    (hkLt : k < certTick (cumNum (st.1 + 1)) n)
    {c : PaperRefinedCell R0}
    (hc : c ∈ unifiedStageActiveCellsGen stageFn R0 M_dir st) :
    c ∈ paperRefinedCellFinset R0 M_dir ∧
    0 < polyArea R0 M_dir c ∧
    (match c.phase1Slice with
     | some _ => True
     | none => 150 ≤ c.coarseCell.2.1 ∧
               0 < stageFn c.coarseCell.2.1 c.coarseCell.1.1 ∧
               stageFn c.coarseCell.2.1 c.coarseCell.1.1 ≤ 594) ∧
    k ≤ (match c.phase1Slice with
         | some j => certTick (cumNum (j.1 + 1)) n
         | none => certTick (cumNum (10000 + stageFn c.coarseCell.2.1 c.coarseCell.1.1)) n) := by
  rcases unifiedStageActiveCellsGen_mem_cases stageFn st hc with
    ⟨hFin, hArea, ⟨h1, hSlEq⟩ | ⟨h1, hNone, h150, hStEq⟩⟩
  · refine ⟨hFin, hArea, ?_, ?_⟩
    · rw [hSlEq]; trivial
    · rw [hSlEq]; exact hkLt.le
  · have hsLt : st.1 - 10000 < 594 := by have := st.2; omega
    refine ⟨hFin, hArea, ?_, ?_⟩
    · rw [hNone, hStEq]; exact ⟨h150, by omega, by omega⟩
    · rw [hNone, hStEq]
      have hIdx : 10000 + (st.1 - 10000 + 1) = st.1 + 1 := by omega
      rw [hIdx]; exact hkLt.le

/-- Every active refined cell `c ∈ unifiedStageActiveCells R0 M_dir (certStageOfStep n k)` at any step
    `k < ⌊certMass * n⌋` lies in `paperRefinedCellFinset R0 M_dir`, has `0 < polyArea`, is live
    (`paperRefinedCellIsLive`), and satisfies `k ≤ paperRefinedCellExitTick n R0 c`! -/
theorem paperRefinedCell_active_properties {n R0 M_dir k : ℕ}
    (hk : k < Nat.floor (certMass * (n : ℝ)))
    {c : PaperRefinedCell R0}
    (hc : c ∈ unifiedStageActiveCells R0 M_dir (certStageOfStep n k)) :
    c ∈ paperRefinedCellFinset R0 M_dir ∧
    0 < polyArea R0 M_dir c ∧
    paperRefinedCellIsLive R0 c ∧
    k ≤ paperRefinedCellExitTick n R0 c := by
  have hkLt : k < certTick (unifiedCumMassNumNat ((certStageOfStep n k).1 + 1)) n := by
    have hWin := (certStageOfStep_window hk).2
    have hEq := unifiedCumMassNum_eq_nat (certStageOfStep n k).succ
    rw [Fin.val_succ] at hEq
    exact hEq ▸ hWin
  exact paperRefinedCell_active_properties_aux (gridTreeGet certStageGrid) unifiedCumMassNumNat
    (certStageOfStep n k) hkLt hc

/-- Uniform positive lower bound `a_min > 0` on `polyArea R0 M_dir c` across all positive-area cells
    in the finite (`n`-independent) refined partition `paperRefinedCellFinset R0 M_dir`. -/
theorem exists_min_pos_polyArea (R0 M_dir : ℕ) :
    ∃ a_min : ℝ, 0 < a_min ∧
      ∀ c ∈ paperRefinedCellFinset R0 M_dir, 0 < polyArea R0 M_dir c → a_min ≤ polyArea R0 M_dir c := by
  set S := (paperRefinedCellFinset R0 M_dir).filter (fun c => 0 < polyArea R0 M_dir c)
  by_cases hNE : S.Nonempty
  · refine ⟨S.inf' hNE (polyArea R0 M_dir), ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro c hc
      exact (Finset.mem_filter.mp hc).2
    · intro c hc hPos
      exact Finset.inf'_le (polyArea R0 M_dir) (Finset.mem_filter.mpr ⟨hc, hPos⟩)
  · refine ⟨1, zero_lt_one, fun c hc hPos => ?_⟩
    exact (hNE ⟨c, Finset.mem_filter.mpr ⟨hc, hPos⟩⟩).elim

/-- Lower bound on `paperRefinedCellPts` cardinality from `exists_N_areaAcc`:
    whenever `|polyArea * n² / |cellPts| - 1| ≤ ε` (`0 ≤ ε`), we have
    `polyArea * n² / (1 + ε) ≤ |cellPts|`. -/
lemma cellPts_card_ge_of_areaAcc {n R0 M_dir : ℕ} (hn : 0 < n) {c : PaperRefinedCell R0}
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hCardPos : (paperRefinedCellPts hn R0 M_dir c).card ≠ 0)
    (hAcc : |polyArea R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) - 1| ≤ ε) :
    polyArea R0 M_dir c * ((n : ℝ) ^ 2) / (1 + ε) ≤ ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
  have hCPos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hCardPos)
  have hHi : polyArea R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤ 1 + ε := by
    linarith [(abs_le.mp hAcc).2]
  have hMul : polyArea R0 M_dir c * ((n : ℝ) ^ 2) ≤ (1 + ε) * ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) :=
    (div_le_iff₀ hCPos).mp hHi
  exact (div_le_iff₀ (by linarith : (0 : ℝ) < 1 + ε)).mpr (by linarith)

/-- Every positive-area refined cell `c` is nonempty as a lattice point set for all sufficiently
    large `n` (via `paperRefinedCellPts_card_sub_polyArea_mul_sq_le`). -/
theorem exists_N_pos_area_cell_nonempty (R0 M_dir : ℕ) (hM : 0 < M_dir) :
    ∃ N_ne : ℕ, 1 ≤ N_ne ∧ ∀ n ≥ N_ne, ∀ (hn : 0 < n),
      ∀ c ∈ paperRefinedCellFinset R0 M_dir, 0 < polyArea R0 M_dir c →
        (paperRefinedCellPts hn R0 M_dir c).card ≠ 0 := by
  obtain ⟨a_min, haPos, haLe⟩ := exists_min_pos_polyArea R0 M_dir
  set C_err : ℝ := 10 * (3 + (Fintype.card (PaperBand1DirIdx R0) : ℝ))
  have hCerrNN : 0 ≤ C_err := by dsimp only [C_err]; positivity
  let N0 : ℕ := max 2 (Nat.ceil ((2 * C_err + 4) / a_min) + 1)
  refine ⟨N0, le_trans (by omega : 1 ≤ 2) (le_max_left _ _), fun n hnGe hn c hc hAreaPos => ?_⟩
  have hDiff := paperRefinedCellPts_card_sub_polyArea_mul_sq_le hn hM c
  have hLo : polyArea R0 M_dir c * ((n : ℝ) ^ 2) - C_err * (n : ℝ) ≤
      ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
    have hA := (abs_le.mp hDiff).1
    dsimp only [C_err]
    linarith
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hnGe
  have haC : a_min ≤ polyArea R0 M_dir c := haLe c hc hAreaPos
  have hnBig : (2 * C_err + 4) / a_min ≤ (n : ℝ) := by
    have h1 : Nat.ceil ((2 * C_err + 4) / a_min) ≤ n :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hnGe)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hProd : 2 * C_err + 4 ≤ a_min * (n : ℝ) := by
    have hM1 := (div_le_iff₀ haPos).mp hnBig
    linarith
  have hStep : (1 : ℝ) ≤ ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
    have h1 : a_min * ((n : ℝ) ^ 2) ≤ polyArea R0 M_dir c * ((n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right haC (sq_nonneg _)
    have h2 : (2 * C_err + 4) * (n : ℝ) ≤ a_min * ((n : ℝ) ^ 2) := by
      calc (2 * C_err + 4) * (n : ℝ) ≤ (a_min * (n : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hProd hnPos.le
        _ = a_min * ((n : ℝ) ^ 2) := by ring
    nlinarith
  intro hZero
  rw [hZero, Nat.cast_zero] at hStep
  linarith

/-- **Polynomial Lower Bound on `concreteQRef` Across All Active Cells (`exists_params_and_N_concreteQRef_lower`)**:
    Given ONLY `hPhase2Cert` (and the already pure-kernel verified `certM400_all_directions_pure`),
    constructs the exact `n`-independent `M_dir` (`80000 ∣ M_dir`, `2 * certBandOscConst ≤ certEpsDir * M_dir`,
    `M_osc ≤ M_dir`), `c_qRef > 0`, and `N_qRef` such that for all `n ≥ N_qRef`, EVERY step
    `k < ⌊certMass * n⌋`, and EVERY active cell `c ∈ spec.A_cur k`:
    - `c_qRef * n^{1 + 0.96 * certEps0} ≤ concreteQRef k c`, and
    - `2 ≤ concreteQRef k c`! -/
theorem exists_params_and_N_concreteQRef_lower
    (hPhase2Cert : ∀ s < 594, ∀ u < 400, ∀ v < 400,
      150 ≤ u → gridTreeGet certStageGrid u v = s + 1 →
      ∀ x y : ℝ, (u : ℝ) / 400 ≤ x → x < ((u : ℝ) + 1) / 400 →
                 (v : ℝ) / 400 ≤ y → y < ((v : ℝ) + 1) / 400 →
        alphaRho (rhoTildeStageActual s) x y < 1 - certEps0) :
    let p := certScheduleBaseActual
    ∃ M_dir : ℕ, 0 < M_dir ∧ 80000 ∣ M_dir ∧
      2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ) ∧
      ∃ c_qRef : ℝ, 0 < c_qRef ∧
        ∃ N_qRef : ℕ, 3 ≤ N_qRef ∧ ∀ n ≥ N_qRef, ∀ (hn : 0 < n),
          let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
          let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
          (∀ c ∈ paperRefinedCellFinset p.R0 M_dir, 0 < polyArea p.R0 M_dir c →
            (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0) ∧
          (∀ j ≤ Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n p.R0,
            spec.targetRate j l ≤ 1) ∧
          (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ c ∈ spec.A_cur k,
            c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
              concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c ∧
            2 ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c) := by
  intro p
  have hC0NN : 0 ≤ p.C0 := p.C0_pos.le
  have huMaxNN : 0 ≤ p.uMax := (lt_of_lt_of_le zero_lt_one p.huMax_ge1).le
  have heta0 : 0 ≤ p.eta1 := p.eta1_pos.le
  have heta1 : p.eta1 ≤ 1 := by linarith [p.eta1_lt_one_div_seven]
  have hLowBudget : 20 * p.C0 * p.uMax * p.eta1 * certMass ≤ certEps0 / 100 :=
    certScheduleBaseActual_band2_budget
  obtain ⟨M_osc, _, hQSlForM⟩ :=
    exists_params_sharp_qSl_lower hPhase2Cert hC0NN huMaxNN heta0 heta1 hLowBudget
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  let M_band : ℕ := Nat.ceil (2 * certBandOscConst / certEpsDir) + 1
  let M_dir : ℕ := 80000 * max 1 (max M_osc M_band)
  have hMPos : 0 < M_dir := by
    have : 1 ≤ max 1 (max M_osc M_band) := le_max_left _ _
    dsimp only [M_dir]; omega
  have hMDiv : 80000 ∣ M_dir := ⟨max 1 (max M_osc M_band), rfl⟩
  have hMGeOsc : M_osc ≤ M_dir := by
    have h1 : M_osc ≤ max 1 (max M_osc M_band) := le_trans (le_max_left _ _) (le_max_right _ _)
    dsimp only [M_dir]; omega
  have hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ) := by
    have h1 : M_band ≤ max 1 (max M_osc M_band) := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : M_band ≤ M_dir := by dsimp only [M_dir]; omega
    have h3 : 2 * certBandOscConst / certEpsDir ≤ (M_dir : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) h2)
    have hMul := (div_le_iff₀ hEpsDirPos).mp h3
    linarith
  obtain ⟨N_qSl, hNqSl3, hQSlBound⟩ := hQSlForM p.R0_pos hMGeOsc
  obtain ⟨N_ne, _, hNEBound⟩ := exists_N_pos_area_cell_nonempty p.R0 M_dir hMPos
  obtain ⟨N_area, hAreaBound⟩ := exists_N_areaAcc (R0 := p.R0) (M_dir := M_dir) hMPos (ε_area := 1 / 2) (by norm_num)
  obtain ⟨N_tgt, hTgtBound⟩ := exists_N_targetRate_le_one (R0 := p.R0) hMPos hMDiv
    (fun d hd x y => (certM400_all_directions_pure d hd x y).1) hMSize
  obtain ⟨a_min, haPos, haLe⟩ := exists_min_pos_polyArea p.R0 M_dir
  set D_card : ℕ := Fintype.card (PaperBand1DirIdx p.R0)
  set c_beta : ℝ := (0.225 * certEpsDir) ^ D_card
  have hcBetaPos : 0 < c_beta := pow_pos (by unfold certEpsDir; norm_num) D_card
  set c_qRef : ℝ := (a_min / (3 / 2 : ℝ)) * c_beta
  have hcQRefPos : 0 < c_qRef := by dsimp only [c_qRef]; positivity
  let N_sn : ℕ := Nat.ceil (((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir))
  let N_two : ℕ := Nat.ceil (2 / c_qRef) + 1
  let N_all : ℕ := max (max (max N_qSl N_ne) (max N_area N_tgt)) (max N_sn N_two)
  refine ⟨M_dir, hMPos, hMDiv, hMSize, c_qRef, hcQRefPos, N_all, ?_, ?_⟩
  · exact le_trans hNqSl3 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  · intro n hnGe hn
    have hnQSl : N_qSl ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hnGe)
    have hnNe : N_ne ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hnGe)
    have hnArea : N_area ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hnGe)
    have hnTgt : N_tgt ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hnGe)
    have hnSn : N_sn ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)
    have hnTwo : N_two ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
      have hCeil : ((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hnSn)
      have hMul := (div_le_iff₀ (by positivity : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir)).mp hCeil
      linarith
    refine ⟨fun c hc hA => hNEBound n hnNe hn c hc hA,
            fun j hj l => hTgtBound n hnTgt hn _ p.C0 p.uMax p.eta1 j hj l,
            fun k hk c hc => ?_⟩
    have hcProps := paperRefinedCell_active_properties hk hc
    have hCardNE : (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 :=
      hNEBound n hnNe hn c hcProps.1 hcProps.2.1
    have hAcc := (hAreaBound n hnArea hn c hcProps.1 hCardNE).2
    have hCardGe : (a_min / (3 / 2 : ℝ)) * ((n : ℝ) ^ 2) ≤ ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := by
      have h1 := cellPts_card_ge_of_areaAcc hn (by norm_num : (0 : ℝ) ≤ 1 / 2) hCardNE hAcc
      have h2 : a_min ≤ polyArea p.R0 M_dir c := haLe c hcProps.1 hcProps.2.1
      have h3 : (a_min / (3 / 2 : ℝ)) * ((n : ℝ) ^ 2) = a_min * ((n : ℝ) ^ 2) / (1 + 1 / 2) := by ring
      rw [h3]
      exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) (by norm_num)) h1
    have hProdBeta : c_beta ≤ ∏ d : PaperBand1DirIdx p.R0,
        band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          (certStageOfStep n) M_dir n k d.1 (c.band1Band d) := by
      have hCapAll : ∀ d : PaperBand1DirIdx p.R0,
          (0.225 * certEpsDir : ℝ) ≤
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d.1 (c.band1Band d) := by
        intro d
        unfold band1BetaTotStepGen
        apply betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _)
        have hEndCap := band1CumLoadStep_le_cap_of_dirCap hn hMPos hMDiv
          (fun d hd x y => (certM400_all_directions_pure d hd x y).1)
          hMSize hnSize d (c.band1Band d)
        have hMono : band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d.1 (c.band1Band d) ≤
            band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d.1 (c.band1Band d) := by
          unfold band1CumLoadStep band1CumLoadStepGen
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk.le)
              fun j _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le)
            (by positivity)
        have hEndCap' : band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d.1 (c.band1Band d) ≤
            2 - 0.45 * certEpsDir := by
          have h45 : (45 / 100 : ℝ) = (0.45 : ℝ) := by norm_num
          rwa [h45] at hEndCap
        exact le_trans hMono hEndCap'
      have hProd : (∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir : ℝ)) ≤
          ∏ d : PaperBand1DirIdx p.R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d.1 (c.band1Band d) :=
        Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; norm_num) (fun d _ => hCapAll d)
      rw [Finset.prod_const, Finset.card_univ] at hProd
      exact hProd
    have hQSl : Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir (Nat.floor ((n : ℝ) ^ p.eta1))
          p.C0 p.uMax p.eta1 k c :=
      hQSlBound n hnQSl hn c hcProps.2.2.1 k hk.le hcProps.2.2.2
    have hExpPow : Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) =
        ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) := by
      rw [Real.rpow_def_of_pos hnPos]
      congr 1; ring
    have hQRefEq : concreteQRef hn p.R0 M_dir (Nat.floor ((n : ℝ) ^ p.eta1)) p.C0 p.uMax p.eta1 k c =
        ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
        (∏ d : PaperBand1DirIdx p.R0,
          band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            (certStageOfStep n) M_dir n k d.1 (c.band1Band d)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir (Nat.floor ((n : ℝ) ^ p.eta1))
          p.C0 p.uMax p.eta1 k c := by
      unfold concreteQRef concreteQRefGen concreteQHatGen concreteQSlHatGen
      ring
    have hPowEq : ((n : ℝ) ^ 2) * ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) =
        (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnPos]
      congr 1; push_cast; ring
    have hMain : c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
        concreteQRef hn p.R0 M_dir (Nat.floor ((n : ℝ) ^ p.eta1)) p.C0 p.uMax p.eta1 k c := by
      rw [hQRefEq]
      have hMul1 : (a_min / (3 / 2 : ℝ)) * ((n : ℝ) ^ 2) * c_beta ≤
          ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
          (∏ d : PaperBand1DirIdx p.R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d.1 (c.band1Band d)) :=
        mul_le_mul hCardGe hProdBeta hcBetaPos.le (Nat.cast_nonneg _)
      have hMul2 := mul_le_mul hMul1 (hExpPow ▸ hQSl) (Real.rpow_nonneg hnPos.le _)
        (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le))
      calc c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
          = ((a_min / (3 / 2 : ℝ)) * ((n : ℝ) ^ 2) * c_beta) *
              ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) := by
              rw [← hPowEq]; dsimp only [c_qRef]; ring
        _ ≤ _ := hMul2
    refine ⟨hMain, ?_⟩
    have hPowGeN : (n : ℝ) ≤ (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one (n : ℝ)).symm
        _ ≤ (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) :=
            Real.rpow_le_rpow_of_exponent_le hnGe1 (by unfold certEps0; norm_num)
    have hNGeTwo : 2 / c_qRef ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnTwo)
    have h2Le : 2 ≤ c_qRef * (n : ℝ) := by
      have := (div_le_iff₀ hcQRefPos).mp hNGeTwo
      linarith
    exact le_trans h2Le (le_trans (mul_le_mul_of_nonneg_left hPowGeN hcQRefPos.le) hMain)

/-! ### 3. Exact Lattice-Line-Cell Intersection Bound & Band-1 Equalizer Slack Geometry -/

/-- Every Band-1 direction `d ∈ paperBand1DirFinset R0` is a primitive integer vector. -/
lemma isPrimitiveVec_of_mem_paperBand1DirFinset {R0 : ℕ} {d : ℤ × ℤ}
    (hd : d ∈ paperBand1DirFinset R0) : IsPrimitiveVec d := by
  have hDir := (Finset.mem_filter.mp hd).2
  unfold isPaperBand1Dir at hDir
  rcases hDir with ⟨_, h10 | h01⟩ | ⟨hPrim, _, _, _, _⟩
  · subst h10; unfold IsPrimitiveVec; simp
  · subst h01; unfold IsPrimitiveVec; simp
  · exact hPrim

/-- Exact line-intercept equation for `band1LineBasePt l` on any point `q ∈ latticeLinePts l.dir l.toLatticeIntercept`. -/
lemma band1Line_real_param_eq {n R0 : ℕ} (hn : 0 < n) (l : PaperBand1LineIdx n R0)
    {q : Fin n × Fin n} (hq : q ∈ latticeLinePts l.dir l.toLatticeIntercept) :
    let d := l.dir
    let pt := band1LineBasePt l
    let qx : ℝ := (q.1.1 : ℝ) / (n : ℝ)
    let qy : ℝ := (q.2.1 : ℝ) / (n : ℝ)
    ((d.2.natAbs ≤ d.1.natAbs) → qy = pt.2 + ((d.2 : ℝ) / (d.1 : ℝ)) * (qx - pt.1)) ∧
    ((d.1.natAbs < d.2.natAbs) → qx = pt.1 + ((d.1 : ℝ) / (d.2 : ℝ)) * (qy - pt.2)) := by
  intro d pt qx qy
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hInt : paperBand1InterceptInt d (q.1.1 : ℤ) (q.2.1 : ℤ) = l.paperIntercept :=
    (paperBand1Line_mem_iff l q).mp hq
  have hReal : paperBand1InterceptReal d qx qy = (l.paperIntercept : ℝ) / (n : ℝ) := by
    dsimp only [qx, qy]
    rw [paperBand1InterceptReal_div_nat, hInt]
  have hdMem : d ∈ paperBand1DirFinset R0 := l.dir_mem
  have hDir := (Finset.mem_filter.mp hdMem).2
  unfold isPaperBand1Dir at hDir
  constructor
  · intro hH
    rcases hDir with ⟨_, h10 | h01⟩ | ⟨_, _, _, hpPos, hqNe⟩
    · have hpt : pt = (0, (l.paperIntercept : ℝ) / (n : ℝ)) := by
        dsimp only [pt, band1LineBasePt, paperLineBasePtOfIntercept]; rw [if_pos h10]
      have hqy : qy = (l.paperIntercept : ℝ) / (n : ℝ) := by
        unfold paperBand1InterceptReal at hReal; rw [if_pos h10] at hReal; exact hReal
      rw [hpt, h10]; dsimp only; rw [hqy]; push_cast; ring
    · rw [h01] at hH; simp at hH
    · have hNe10 : d ≠ (1, 0) := by intro h; rw [h] at hpPos; omega
      have hNe01 : d ≠ (0, 1) := by intro h; rw [h] at hqNe; omega
      have hpt : pt = (((l.paperIntercept : ℝ) / (n : ℝ)) / (d.2 : ℝ), 0) := by
        dsimp only [pt, band1LineBasePt, paperLineBasePtOfIntercept]
        rw [if_neg hNe10, if_neg hNe01]
      unfold paperBand1InterceptReal at hReal
      rw [if_neg hNe10, if_neg hNe01] at hReal
      have hd1Ne : (d.1 : ℝ) ≠ 0 := by exact_mod_cast hqNe
      have hd2Ne : (d.2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : d.2 ≠ 0)
      have hRealN : (d.2 : ℝ) * qx * (n : ℝ) - (d.1 : ℝ) * qy * (n : ℝ) = (l.paperIntercept : ℝ) := by
        have hM := congrArg (· * (n : ℝ)) hReal
        rw [div_mul_cancel₀ _ hnPos.ne'] at hM
        linarith
      rw [hpt]; dsimp only
      field_simp [hd1Ne, hd2Ne, hnPos.ne']
      linarith
  · intro hV
    rcases hDir with ⟨_, h10 | h01⟩ | ⟨_, _, _, hpPos, hqNe⟩
    · rw [h10] at hV; simp at hV
    · have hNe10 : d ≠ (1, 0) := by rw [h01]; intro h; cases h
      have hpt : pt = ((l.paperIntercept : ℝ) / (n : ℝ), 0) := by
        change paperLineBasePtOfIntercept d ((l.paperIntercept : ℝ) / (n : ℝ)) = _
        unfold paperLineBasePtOfIntercept
        rw [if_neg hNe10, if_pos h01]
      have hqx : qx = (l.paperIntercept : ℝ) / (n : ℝ) := by
        unfold paperBand1InterceptReal at hReal
        rw [if_neg hNe10, if_pos h01] at hReal; exact hReal
      rw [hpt, h01]; dsimp only; rw [hqx]; push_cast; ring
    · have hNe10 : d ≠ (1, 0) := by intro h; rw [h] at hpPos; omega
      have hNe01 : d ≠ (0, 1) := by intro h; rw [h] at hqNe; omega
      have hpt : pt = (((l.paperIntercept : ℝ) / (n : ℝ)) / (d.2 : ℝ), 0) := by
        dsimp only [pt, band1LineBasePt, paperLineBasePtOfIntercept]
        rw [if_neg hNe10, if_neg hNe01]
      unfold paperBand1InterceptReal at hReal
      rw [if_neg hNe10, if_neg hNe01] at hReal
      have hd2Ne : (d.2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : d.2 ≠ 0)
      have hRealN : (d.2 : ℝ) * qx * (n : ℝ) - (d.1 : ℝ) * qy * (n : ℝ) = (l.paperIntercept : ℝ) := by
        have hM := congrArg (· * (n : ℝ)) hReal
        rw [div_mul_cancel₀ _ hnPos.ne'] at hM
        linarith
      rw [hpt]; dsimp only
      field_simp [hd2Ne, hnPos.ne']
      linarith

private lemma measurableSet_closedUnitSquare :
    MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} := by
  have hEq : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} =
      (Prod.fst ⁻¹' Set.Ici (0 : ℝ)) ∩ (Prod.fst ⁻¹' Set.Iic (1 : ℝ)) ∩
      ((Prod.snd ⁻¹' Set.Ici (0 : ℝ)) ∩ (Prod.snd ⁻¹' Set.Iic (1 : ℝ))) := by
    ext p; simp [and_assoc]
  rw [hEq]
  exact ((measurableSet_Ici.preimage measurable_fst).inter (measurableSet_Iic.preimage measurable_fst)).inter
    ((measurableSet_Ici.preimage measurable_snd).inter (measurableSet_Iic.preimage measurable_snd))

private lemma measurableSet_halfOpenUnitSquare :
    MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1} := by
  have hEq : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1} =
      (Prod.fst ⁻¹' Set.Ici (0 : ℝ)) ∩ (Prod.fst ⁻¹' Set.Iio (1 : ℝ)) ∩
      ((Prod.snd ⁻¹' Set.Ici (0 : ℝ)) ∩ (Prod.snd ⁻¹' Set.Iio (1 : ℝ))) := by
    ext p; simp [and_assoc]
  rw [hEq]
  exact ((measurableSet_Ici.preimage measurable_fst).inter (measurableSet_Iio.preimage measurable_fst)).inter
    ((measurableSet_Ici.preimage measurable_snd).inter (measurableSet_Iio.preimage measurable_snd))

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    have hEq : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      funext t; exact Finset.sum_insert hi
    rw [hEq]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum s f a b fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma intervalIntegrable_of_measurable_bounded {f : ℝ → ℝ} {B : ℝ}
    (hfM : Measurable f) (h0 : ∀ t, 0 ≤ f t) (hB : ∀ t, f t ≤ B) :
    IntervalIntegrable f volume 0 1 := by
  have hc : IntervalIntegrable (fun _ : ℝ => B) volume 0 1 := intervalIntegrable_const
  refine ⟨hc.1.mono' hfM.aestronglyMeasurable ?_, hc.2.mono' hfM.aestronglyMeasurable ?_⟩
  · filter_upwards with t; rw [Real.norm_eq_abs, abs_of_nonneg (h0 t)]; exact hB t
  · filter_upwards with t; rw [Real.norm_eq_abs, abs_of_nonneg (h0 t)]; exact hB t

private lemma intervalIntegrable_extendZero_ind_poly_H {R0 M_dir : ℕ} (c : PaperRefinedCell R0)
    (x y s : ℝ) :
    IntervalIntegrable (fun t => extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
      (t, y + s * (t - x))) volume 0 1 := by
  have hMeasInd : Measurable (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ))) :=
    measurable_const.indicator (paperRefinedPoly_measurableSet R0 M_dir c)
  have hMeasExt : Measurable (extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))) :=
    Measurable.ite measurableSet_closedUnitSquare hMeasInd measurable_const
  have hMeasF : Measurable (fun t : ℝ =>
      extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ))) (t, y + s * (t - x))) :=
    hMeasExt.comp (measurable_id.prodMk (measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const))))
  exact intervalIntegrable_of_measurable_bounded (B := 1) hMeasF
    (fun t => by
      unfold extendZero; split_ifs
      · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      · exact le_rfl)
    (fun t => by
      unfold extendZero; split_ifs
      · unfold Set.indicator
        split_ifs
        · exact le_rfl
        · exact zero_le_one
      · exact zero_le_one)

private lemma intervalIntegrable_extendZero_ind_poly_V {R0 M_dir : ℕ} (c : PaperRefinedCell R0)
    (x y s : ℝ) :
    IntervalIntegrable (fun t => extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
      (x + s * (t - y), t)) volume 0 1 := by
  have hMeasInd : Measurable (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ))) :=
    measurable_const.indicator (paperRefinedPoly_measurableSet R0 M_dir c)
  have hMeasExt : Measurable (extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))) :=
    Measurable.ite measurableSet_closedUnitSquare hMeasInd measurable_const
  have hMeasF : Measurable (fun t : ℝ =>
      extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ))) (x + s * (t - y), t)) :=
    hMeasExt.comp ((measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const))).prodMk measurable_id)
  exact intervalIntegrable_of_measurable_bounded (B := 1) hMeasF
    (fun t => by
      unfold extendZero; split_ifs
      · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      · exact le_rfl)
    (fun t => by
      unfold extendZero; split_ifs
      · unfold Set.indicator
        split_ifs
        · exact le_rfl
        · exact zero_le_one
      · exact zero_le_one)

private lemma intervalIntegral_ge_sub_of_ge_one_on {f : ℝ → ℝ} {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hfInt : IntervalIntegrable f volume 0 1)
    (hfNN : ∀ t, 0 ≤ f t)
    (hfOne : ∀ t, a ≤ t → t ≤ b → 1 ≤ f t) :
    b - a ≤ ∫ t in (0 : ℝ)..1, f t := by
  have h0Mem : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := Set.left_mem_uIcc
  have h1Mem : (1 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := Set.right_mem_uIcc
  have haMem : a ∈ Set.uIcc (0 : ℝ) 1 := by rw [Set.uIcc_of_le zero_le_one]; exact ⟨ha0, le_trans hab hb1⟩
  have hbMem : b ∈ Set.uIcc (0 : ℝ) 1 := by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_trans ha0 hab, hb1⟩
  have hInt1 : IntervalIntegrable f volume 0 a := hfInt.mono_set (Set.uIcc_subset_uIcc h0Mem haMem)
  have hInt2 : IntervalIntegrable f volume a b := hfInt.mono_set (Set.uIcc_subset_uIcc haMem hbMem)
  have hInt3 : IntervalIntegrable f volume b 1 := hfInt.mono_set (Set.uIcc_subset_uIcc hbMem h1Mem)
  have hInt12 : IntervalIntegrable f volume 0 b := hInt1.trans hInt2
  have hSplit : ∫ t in (0 : ℝ)..1, f t =
      (∫ t in (0 : ℝ)..a, f t) + (∫ t in a..b, f t) + (∫ t in b..1, f t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hInt12 hInt3,
        ← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
  have h1NN : 0 ≤ ∫ t in (0 : ℝ)..a, f t :=
    intervalIntegral.integral_nonneg ha0 fun t _ => hfNN t
  have h3NN : 0 ≤ ∫ t in b..1, f t :=
    intervalIntegral.integral_nonneg hb1 fun t _ => hfNN t
  have h2Ge : b - a ≤ ∫ t in a..b, f t := by
    calc b - a = ∫ _t in a..b, (1 : ℝ) := by simp
      _ ≤ ∫ t in a..b, f t := intervalIntegral.integral_mono_on hab intervalIntegrable_const hInt2
          fun t ht => hfOne t ht.1 ht.2
  linarith

/-- **EXACT LATTICE-LINE-CELL CHORD UPPER BOUND (`card_refinedCell_inter_band1Line_le`)**:
    For EVERY `n > 0`, EVERY refined cell `c : PaperRefinedCell R0`, and EVERY Band-1 line
    `l : PaperBand1LineIdx n R0`:
    `|(paperRefinedCellPts c ∩ latticeLinePts l.dir l.toLatticeIntercept)| ≤ lambdaLine (1_{poly(c)}) l.dir pt.1 pt.2 * n + 1`! -/
theorem card_refinedCell_inter_band1Line_le {n R0 M_dir : ℕ} (hn : 0 < n)
    (c : PaperRefinedCell R0) (l : PaperBand1LineIdx n R0) :
    ((paperRefinedCellPts hn R0 M_dir c ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
      lambdaLine (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
        l.dir (band1LineBasePt l).1 (band1LineBasePt l).2 * (n : ℝ) + 1 := by
  set S := paperRefinedCellPts hn R0 M_dir c ∩ latticeLinePts l.dir l.toLatticeIntercept
  set ρc : ℝ × ℝ → ℝ := Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ))
  have hρNN : ∀ p, 0 ≤ ρc p := fun p => Set.indicator_nonneg (fun _ _ => zero_le_one) p
  have hLamNN : 0 ≤ lambdaLine ρc l.dir (band1LineBasePt l).1 (band1LineBasePt l).2 :=
    lambdaLine_nonneg_of_nonneg hρNN l.dir _ _
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hNE : S.Nonempty
  · rcases hNE with ⟨p₀, hp₀⟩
    have hdPrim : IsPrimitiveVec l.dir := isPrimitiveVec_of_mem_paperBand1DirFinset l.dir_mem
    have hdNe0 : l.dir ≠ (0, 0) := l.dir_ne_zero
    have hrPos : (0 : ℝ) < (rInfVec l.dir : ℝ) := by
      have : 0 < rInfVec l.dir := by
        unfold rInfVec
        by_contra h0
        have h1 : l.dir.1.natAbs = 0 := by omega
        have h2 : l.dir.2.natAbs = 0 := by omega
        exact hdNe0 (Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
      exact_mod_cast this
    have hParam : ∀ q ∈ S, ∃ t : ℤ,
        (q.1.1 : ℤ) - (p₀.1.1 : ℤ) = t * l.dir.1 ∧ (q.2.1 : ℤ) - (p₀.2.1 : ℤ) = t * l.dir.2 := by
      intro q hq
      have hqL : l.dir.1 * (q.2.1 : ℤ) - l.dir.2 * (q.1.1 : ℤ) = l.toLatticeIntercept :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp hq).2).2
      have hpL : l.dir.1 * (p₀.2.1 : ℤ) - l.dir.2 * (p₀.1.1 : ℤ) = l.toLatticeIntercept :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp hp₀).2).2
      have hDet : det2 l.dir ((q.1.1 : ℤ) - (p₀.1.1 : ℤ), (q.2.1 : ℤ) - (p₀.2.1 : ℤ)) = 0 := by
        unfold det2; dsimp only; linarith
      have hEq := primitive_det_zero_int_line_param hdPrim hDet
      exact ⟨_, (congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
    let tOf : Fin n × Fin n → ℤ := fun q =>
      if h : q ∈ S then Classical.choose (hParam q h) else 0
    have htSpec : ∀ q (hq : q ∈ S),
        (q.1.1 : ℤ) - (p₀.1.1 : ℤ) = tOf q * l.dir.1 ∧
        (q.2.1 : ℤ) - (p₀.2.1 : ℤ) = tOf q * l.dir.2 := by
      intro q hq
      dsimp only [tOf]; rw [dif_pos hq]
      exact Classical.choose_spec (hParam q hq)
    have htInj : Set.InjOn tOf (S : Set (Fin n × Fin n)) := by
      intro q₁ hq₁ q₂ hq₂ hEq
      have h1 := htSpec q₁ hq₁
      have h2 := htSpec q₂ hq₂
      rw [hEq] at h1
      have hx : (q₁.1.1 : ℤ) = (q₂.1.1 : ℤ) := by linarith [h1.1, h2.1]
      have hy : (q₁.2.1 : ℤ) = (q₂.2.1 : ℤ) := by linarith [h1.2, h2.2]
      exact Prod.ext (Fin.ext (Int.ofNat.inj hx)) (Fin.ext (Int.ofNat.inj hy))
    set T : Finset ℤ := S.image tOf
    have hTCard : T.card = S.card := Finset.card_image_of_injOn htInj
    have hTNE : T.Nonempty := ⟨tOf p₀, Finset.mem_image_of_mem tOf hp₀⟩
    set tMin := T.min' hTNE
    set tMax := T.max' hTNE
    have hMinLeMax : tMin ≤ tMax := Finset.min'_le T tMax (Finset.max'_mem T hTNE)
    have hSubIcc : T ⊆ Finset.Icc tMin tMax := fun t ht =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le T t ht, Finset.le_max' T t ht⟩
    have hCardLeSpan : (S.card : ℝ) ≤ ((tMax - tMin : ℤ) : ℝ) + 1 := by
      have hNat : S.card ≤ (tMax - tMin).toNat + 1 := by
        rw [← hTCard]
        have h1 := Finset.card_le_card hSubIcc
        rw [Int.card_Icc] at h1
        have h2 : (tMax + 1 - tMin).toNat = (tMax - tMin).toNat + 1 := by omega
        omega
      have hCast : (S.card : ℝ) ≤ (((tMax - tMin).toNat : ℕ) : ℝ) + 1 := by exact_mod_cast hNat
      have hToNat : (((tMax - tMin).toNat : ℕ) : ℝ) = ((tMax - tMin : ℤ) : ℝ) := by
        have hEqZ : ((tMax - tMin).toNat : ℤ) = tMax - tMin := Int.toNat_of_nonneg (by omega)
        exact_mod_cast hEqZ
      linarith
    rcases Finset.mem_image.mp (Finset.min'_mem T hTNE) with ⟨qMin, hqMinS, hqMinT⟩
    rcases Finset.mem_image.mp (Finset.max'_mem T hTNE) with ⟨qMax, hqMaxS, hqMaxT⟩
    have hMinSpec := htSpec qMin hqMinS
    have hMaxSpec := htSpec qMax hqMaxS
    rw [hqMinT] at hMinSpec
    rw [hqMaxT] at hMaxSpec
    have hDiffX : (qMax.1.1 : ℤ) - (qMin.1.1 : ℤ) = (tMax - tMin) * l.dir.1 := by linarith [hMaxSpec.1, hMinSpec.1]
    have hDiffY : (qMax.2.1 : ℤ) - (qMin.2.1 : ℤ) = (tMax - tMin) * l.dir.2 := by linarith [hMaxSpec.2, hMinSpec.2]
    set PMin : ℝ × ℝ := ((qMin.1.1 : ℝ) / (n : ℝ), (qMin.2.1 : ℝ) / (n : ℝ))
    set PMax : ℝ × ℝ := ((qMax.1.1 : ℝ) / (n : ℝ), (qMax.2.1 : ℝ) / (n : ℝ))
    have hPMinMem : PMin ∈ paperRefinedPoly R0 M_dir c := by
      refine ⟨by positivity, (div_lt_one hnPos).mpr (Nat.cast_lt.mpr qMin.1.2),
              by positivity, (div_lt_one hnPos).mpr (Nat.cast_lt.mpr qMin.2.2), ?_⟩
      rw [paperRefinedCellOfReal_eq_ofPt hn R0 M_dir qMin]
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hqMinS).1).2
    have hPMaxMem : PMax ∈ paperRefinedPoly R0 M_dir c := by
      refine ⟨by positivity, (div_lt_one hnPos).mpr (Nat.cast_lt.mpr qMax.1.2),
              by positivity, (div_lt_one hnPos).mpr (Nat.cast_lt.mpr qMax.2.2), ?_⟩
      rw [paperRefinedCellOfReal_eq_ofPt hn R0 M_dir qMax]
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hqMaxS).1).2
    have hConv := paperRefinedPoly_convex R0 M_dir c
    have hSpanLe : ((tMax - tMin : ℤ) : ℝ) ≤ lambdaLine ρc l.dir (band1LineBasePt l).1 (band1LineBasePt l).2 * (n : ℝ) := by
      by_cases hZeroSpan : tMax = tMin
      · rw [hZeroSpan, sub_self, Int.cast_zero]
        exact mul_nonneg hLamNN hnPos.le
      · have hSpanPosZ : 0 < tMax - tMin := by omega
        have hSpanPos : (0 : ℝ) < ((tMax - tMin : ℤ) : ℝ) := by exact_mod_cast hSpanPosZ
        unfold lambdaLine pChord
        have hParamMin := band1Line_real_param_eq hn l (Finset.mem_inter.mp hqMinS).2
        have hParamMax := band1Line_real_param_eq hn l (Finset.mem_inter.mp hqMaxS).2
        by_cases hH : l.dir.2.natAbs ≤ l.dir.1.natAbs
        · rw [if_pos hH]
          have hrEq : rInfVec l.dir = l.dir.1.natAbs := by unfold rInfVec; omega
          have hDiffXR : PMax.1 - PMin.1 = ((tMax - tMin : ℤ) : ℝ) * (l.dir.1 : ℝ) / (n : ℝ) := by
            dsimp only [PMax, PMin]
            have hC : ((qMax.1.1 : ℝ) - (qMin.1.1 : ℝ)) = ((tMax - tMin : ℤ) : ℝ) * (l.dir.1 : ℝ) := by
              exact_mod_cast hDiffX
            rw [← sub_div, hC]
          have hAbsX : |PMax.1 - PMin.1| = ((tMax - tMin : ℤ) : ℝ) * (rInfVec l.dir : ℝ) / (n : ℝ) := by
            rw [hDiffXR, abs_div, abs_mul, abs_of_pos hSpanPos, abs_of_pos hnPos, hrEq,
                ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          set a := min PMin.1 PMax.1
          set b := max PMin.1 PMax.1
          have ha0 : 0 ≤ a := le_min hPMinMem.1 hPMaxMem.1
          have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
          have hb1 : b ≤ 1 := max_le hPMinMem.2.1.le hPMaxMem.2.1.le
          have hba : b - a = |PMax.1 - PMin.1| := by
            dsimp only [a, b]; rcases le_total PMin.1 PMax.1 with hLe | hLe
            · rw [min_eq_left hLe, max_eq_right hLe, abs_of_nonneg (sub_nonneg.mpr hLe)]
            · rw [min_eq_right hLe, max_eq_left hLe, abs_of_nonpos (sub_nonpos.mpr hLe)]; ring
          have hIntGe : b - a ≤ pH ρc (band1LineBasePt l).1 (band1LineBasePt l).2 ((l.dir.2 : ℝ) / (l.dir.1 : ℝ)) := by
            unfold pH
            refine intervalIntegral_ge_sub_of_ge_one_on ha0 hab hb1
              (intervalIntegrable_extendZero_ind_poly_H c _ _ _)
              (fun t => by
                unfold extendZero; split_ifs
                · exact hρNN _
                · exact le_rfl) ?_
            intro t hta htb
            have hSubNe : PMax.1 - PMin.1 ≠ 0 := by
              intro h0; rw [h0, abs_zero] at hAbsX
              have hPos : (0 : ℝ) < ((tMax - tMin : ℤ) : ℝ) * (rInfVec l.dir : ℝ) / (n : ℝ) := by positivity
              linarith
            set θ : ℝ := (t - PMin.1) / (PMax.1 - PMin.1)
            have hθ0 : 0 ≤ θ ∧ θ ≤ 1 := by
              dsimp only [θ, a, b] at hta htb ⊢
              rcases lt_or_gt_of_ne hSubNe with hNeg | hPos
              · have hLe : PMax.1 ≤ PMin.1 := le_of_lt (sub_neg.mp hNeg)
                rw [min_eq_right hLe] at hta; rw [max_eq_left hLe] at htb
                constructor
                · exact div_nonneg_of_nonpos (by linarith) hNeg.le
                · rw [div_le_iff_of_neg hNeg]; linarith
              · have hLe : PMin.1 ≤ PMax.1 := le_of_lt (sub_pos.mp hPos)
                rw [min_eq_left hLe] at hta; rw [max_eq_right hLe] at htb
                constructor
                · exact div_nonneg (by linarith) hPos.le
                · rw [div_le_one hPos]; linarith
            have hMemConv : (1 - θ) • PMin + θ • PMax ∈ paperRefinedPoly R0 M_dir c :=
              hConv hPMinMem hPMaxMem (by linarith) hθ0.1 (by ring)
            have hPtEq : (1 - θ) • PMin + θ • PMax =
                (t, (band1LineBasePt l).2 + ((l.dir.2 : ℝ) / (l.dir.1 : ℝ)) * (t - (band1LineBasePt l).1)) := by
              apply Prod.ext
              · change (1 - θ) * PMin.1 + θ * PMax.1 = t
                dsimp only [θ]; field_simp [hSubNe]; ring
              · change (1 - θ) * PMin.2 + θ * PMax.2 =
                    (band1LineBasePt l).2 + ((l.dir.2 : ℝ) / (l.dir.1 : ℝ)) * (t - (band1LineBasePt l).1)
                have hXEq : (1 - θ) * PMin.1 + θ * PMax.1 = t := by
                  dsimp only [θ]; field_simp [hSubNe]; ring
                have hYMin : PMin.2 = (band1LineBasePt l).2 + ((l.dir.2 : ℝ) / (l.dir.1 : ℝ)) * (PMin.1 - (band1LineBasePt l).1) :=
                  hParamMin.1 hH
                have hYMax : PMax.2 = (band1LineBasePt l).2 + ((l.dir.2 : ℝ) / (l.dir.1 : ℝ)) * (PMax.1 - (band1LineBasePt l).1) :=
                  hParamMax.1 hH
                rw [hYMin, hYMax]
                calc (1 - θ) * ((band1LineBasePt l).2 + (l.dir.2 : ℝ) / (l.dir.1 : ℝ) * (PMin.1 - (band1LineBasePt l).1)) +
                      θ * ((band1LineBasePt l).2 + (l.dir.2 : ℝ) / (l.dir.1 : ℝ) * (PMax.1 - (band1LineBasePt l).1))
                    = (band1LineBasePt l).2 + (l.dir.2 : ℝ) / (l.dir.1 : ℝ) *
                        (((1 - θ) * PMin.1 + θ * PMax.1) - (band1LineBasePt l).1) := by ring
                  _ = _ := by rw [hXEq]
            rw [hPtEq] at hMemConv
            unfold extendZero
            rw [if_pos ⟨hMemConv.1, hMemConv.2.1.le, hMemConv.2.2.1, hMemConv.2.2.2.1.le⟩]
            dsimp only [ρc]
            rw [Set.indicator_of_mem hMemConv]
          rw [hba, hAbsX] at hIntGe
          have hStep := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hIntGe hrPos.le) hnPos.le
          have hSimp : ((tMax - tMin : ℤ) : ℝ) * (rInfVec l.dir : ℝ) / (n : ℝ) / (rInfVec l.dir : ℝ) * (n : ℝ) =
              ((tMax - tMin : ℤ) : ℝ) := by field_simp [hrPos.ne', hnPos.ne']
          linarith
        · rw [if_neg hH]
          have hV : l.dir.1.natAbs < l.dir.2.natAbs := by omega
          have hrEq : rInfVec l.dir = l.dir.2.natAbs := by unfold rInfVec; omega
          have hDiffYR : PMax.2 - PMin.2 = ((tMax - tMin : ℤ) : ℝ) * (l.dir.2 : ℝ) / (n : ℝ) := by
            dsimp only [PMax, PMin]
            have hC : ((qMax.2.1 : ℝ) - (qMin.2.1 : ℝ)) = ((tMax - tMin : ℤ) : ℝ) * (l.dir.2 : ℝ) := by
              exact_mod_cast hDiffY
            rw [← sub_div, hC]
          have hAbsY : |PMax.2 - PMin.2| = ((tMax - tMin : ℤ) : ℝ) * (rInfVec l.dir : ℝ) / (n : ℝ) := by
            rw [hDiffYR, abs_div, abs_mul, abs_of_pos hSpanPos, abs_of_pos hnPos, hrEq,
                ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          set a := min PMin.2 PMax.2
          set b := max PMin.2 PMax.2
          have ha0 : 0 ≤ a := le_min hPMinMem.2.2.1 hPMaxMem.2.2.1
          have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
          have hb1 : b ≤ 1 := max_le hPMinMem.2.2.2.1.le hPMaxMem.2.2.2.1.le
          have hba : b - a = |PMax.2 - PMin.2| := by
            dsimp only [a, b]; rcases le_total PMin.2 PMax.2 with hLe | hLe
            · rw [min_eq_left hLe, max_eq_right hLe, abs_of_nonneg (sub_nonneg.mpr hLe)]
            · rw [min_eq_right hLe, max_eq_left hLe, abs_of_nonpos (sub_nonpos.mpr hLe)]; ring
          have hIntGe : b - a ≤ pV ρc (band1LineBasePt l).1 (band1LineBasePt l).2 ((l.dir.1 : ℝ) / (l.dir.2 : ℝ)) := by
            unfold pV
            refine intervalIntegral_ge_sub_of_ge_one_on ha0 hab hb1
              (intervalIntegrable_extendZero_ind_poly_V c _ _ _)
              (fun t => by
                unfold extendZero; split_ifs
                · exact hρNN _
                · exact le_rfl) ?_
            intro t hta htb
            have hSubNe : PMax.2 - PMin.2 ≠ 0 := by
              intro h0; rw [h0, abs_zero] at hAbsY
              have hPos : (0 : ℝ) < ((tMax - tMin : ℤ) : ℝ) * (rInfVec l.dir : ℝ) / (n : ℝ) := by positivity
              linarith
            set θ : ℝ := (t - PMin.2) / (PMax.2 - PMin.2)
            have hθ0 : 0 ≤ θ ∧ θ ≤ 1 := by
              dsimp only [θ, a, b] at hta htb ⊢
              rcases lt_or_gt_of_ne hSubNe with hNeg | hPos
              · have hLe : PMax.2 ≤ PMin.2 := le_of_lt (sub_neg.mp hNeg)
                rw [min_eq_right hLe] at hta; rw [max_eq_left hLe] at htb
                constructor
                · exact div_nonneg_of_nonpos (by linarith) hNeg.le
                · rw [div_le_iff_of_neg hNeg]; linarith
              · have hLe : PMin.2 ≤ PMax.2 := le_of_lt (sub_pos.mp hPos)
                rw [min_eq_left hLe] at hta; rw [max_eq_right hLe] at htb
                constructor
                · exact div_nonneg (by linarith) hPos.le
                · rw [div_le_one hPos]; linarith
            have hMemConv : (1 - θ) • PMin + θ • PMax ∈ paperRefinedPoly R0 M_dir c :=
              hConv hPMinMem hPMaxMem (by linarith) hθ0.1 (by ring)
            have hPtEq : (1 - θ) • PMin + θ • PMax =
                ((band1LineBasePt l).1 + ((l.dir.1 : ℝ) / (l.dir.2 : ℝ)) * (t - (band1LineBasePt l).2), t) := by
              apply Prod.ext
              · change (1 - θ) * PMin.1 + θ * PMax.1 =
                    (band1LineBasePt l).1 + ((l.dir.1 : ℝ) / (l.dir.2 : ℝ)) * (t - (band1LineBasePt l).2)
                have hYEq : (1 - θ) * PMin.2 + θ * PMax.2 = t := by
                  dsimp only [θ]; field_simp [hSubNe]; ring
                have hXMin : PMin.1 = (band1LineBasePt l).1 + ((l.dir.1 : ℝ) / (l.dir.2 : ℝ)) * (PMin.2 - (band1LineBasePt l).2) :=
                  hParamMin.2 hV
                have hXMax : PMax.1 = (band1LineBasePt l).1 + ((l.dir.1 : ℝ) / (l.dir.2 : ℝ)) * (PMax.2 - (band1LineBasePt l).2) :=
                  hParamMax.2 hV
                rw [hXMin, hXMax]
                calc (1 - θ) * ((band1LineBasePt l).1 + (l.dir.1 : ℝ) / (l.dir.2 : ℝ) * (PMin.2 - (band1LineBasePt l).2)) +
                      θ * ((band1LineBasePt l).1 + (l.dir.1 : ℝ) / (l.dir.2 : ℝ) * (PMax.2 - (band1LineBasePt l).2))
                    = (band1LineBasePt l).1 + (l.dir.1 : ℝ) / (l.dir.2 : ℝ) *
                        (((1 - θ) * PMin.2 + θ * PMax.2) - (band1LineBasePt l).2) := by ring
                  _ = _ := by rw [hYEq]
              · change (1 - θ) * PMin.2 + θ * PMax.2 = t
                dsimp only [θ]; field_simp [hSubNe]; ring
            rw [hPtEq] at hMemConv
            unfold extendZero
            rw [if_pos ⟨hMemConv.1, hMemConv.2.1.le, hMemConv.2.2.1, hMemConv.2.2.2.1.le⟩]
            dsimp only [ρc]
            rw [Set.indicator_of_mem hMemConv]
          rw [hba, hAbsY] at hIntGe
          have hStep := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hIntGe hrPos.le) hnPos.le
          have hSimp : ((tMax - tMin : ℤ) : ℝ) * (rInfVec l.dir : ℝ) / (n : ℝ) / (rInfVec l.dir : ℝ) * (n : ℝ) =
              ((tMax - tMin : ℤ) : ℝ) := by field_simp [hrPos.ne', hnPos.ne']
          linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hNE
    rw [hNE, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ lambdaLine ρc l.dir (band1LineBasePt l).1 (band1LineBasePt l).2 * (n : ℝ) :=
      mul_nonneg hLamNN hnPos.le
    linarith

/-- Polymorphic pointwise dominance of the stage density increment normalized by stage mass over
    the active-cell velocity weighted sum of refined-cell indicators on `[0, 1)²` (ZERO `certStageGrid` unfolding!). -/
lemma sum_vel_indicator_le_unifiedStageDensityIncGen_div_mass
    (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (hMassEq : ∀ s < 594, massFn s = certStageMass s)
    {R0 M_dir : ℕ} (st : Fin 10594) (p : ℝ × ℝ) :
    (∑ c ∈ unifiedStageActiveCellsGen stageFn R0 M_dir st,
      unifiedStageCellVelGen stageFn valFn massFn st c *
        extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ))) p) ≤
      extendZero (unifiedStageDensityIncGen stageFn valFn st) p / unifiedStageMassReal st := by
  have hMassPos : 0 < unifiedStageMassReal st := unifiedStageMassReal_pos st
  have hExtIncNN : ∀ q, 0 ≤ extendZero (unifiedStageDensityIncGen stageFn valFn st) q := by
    intro q; unfold extendZero; split_ifs
    · exact unifiedStageDensityIncGen_nonneg _ _ _ _
    · exact le_rfl
  by_cases hIn : 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1
  · set c₀ := paperRefinedCellOfReal R0 M_dir p
    have hInPoly : p ∈ paperRefinedPoly R0 M_dir c₀ := ⟨hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2, rfl⟩
    have hOnly : ∀ c ∈ unifiedStageActiveCellsGen stageFn R0 M_dir st, c ≠ c₀ →
        unifiedStageCellVelGen stageFn valFn massFn st c *
          extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ))) p = 0 := by
      intro c _ hne
      have hNotMem : p ∉ paperRefinedPoly R0 M_dir c := fun hp => hne hp.2.2.2.2.symm
      unfold extendZero
      split_ifs
      · rw [Set.indicator_of_notMem hNotMem, mul_zero]
      · rw [mul_zero]
    by_cases hc₀Mem : c₀ ∈ unifiedStageActiveCellsGen stageFn R0 M_dir st
    · rw [Finset.sum_eq_single c₀ hOnly (fun h => (h hc₀Mem).elim)]
      unfold extendZero
      have hBox : 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := ⟨hIn.1, hIn.2.1.le, hIn.2.2.1, hIn.2.2.2.le⟩
      rw [if_pos hBox, Set.indicator_of_mem hInPoly, mul_one]
      rcases unifiedStageActiveCellsGen_mem_cases stageFn st hc₀Mem with
        ⟨_, _, ⟨h1, hSl⟩ | ⟨h1, _, h150, hStEq⟩⟩
      · unfold unifiedStageCellVelGen unifiedStageDensityIncGen unifiedStageMassReal
        rw [dif_pos h1, if_pos hIn, if_pos h1, if_pos hSl, if_pos hBox]
        have hPy : (3 : ℝ) * (st.1 : ℝ) / 80000 ≤ p.2 ∧ p.2 < (3 : ℝ) * ((st.1 : ℝ) + 1) / 80000 := by
          unfold c₀ paperRefinedCellOfReal phase1HorizSliceReal at hSl
          dsimp only at hSl
          by_cases hy38 : 0 ≤ p.2 ∧ p.2 < 3 / 8
          · rw [dif_pos hy38] at hSl
            have hFl : Nat.floor (80000 * p.2 / 3) = st.1 := congrArg Fin.val (Option.some.inj hSl)
            have hI := (Nat.floor_eq_iff (by linarith [hy38.1])).mp hFl
            constructor <;> linarith
          · rw [dif_neg hy38] at hSl; cases hSl
        rw [if_pos hPy]
        unfold unifiedStageMassNum phase1SliceMassNum certMassDen certScaleNum certScaleDen
        rw [if_pos h1]
        norm_num
      · unfold unifiedStageCellVelGen unifiedStageDensityIncGen unifiedStageMassReal
        rw [dif_neg h1, if_pos hIn, if_neg h1, if_pos hBox]
        have hCx : Nat.floor (400 * p.1) = c₀.coarseCell.1.1 := by
          unfold c₀ paperRefinedCellOfReal; dsimp only
          simp only [hIn.1, hIn.2.1, and_self, ↓reduceDIte]
        have hCy : Nat.floor (400 * p.2) = c₀.coarseCell.2.1 := by
          unfold c₀ paperRefinedCellOfReal; dsimp only
          simp only [hIn.2.2.1, hIn.2.2.2, and_self, ↓reduceDIte]
        dsimp only
        rw [if_pos ⟨h150, hStEq⟩, hCx, hCy, if_pos ⟨h150, hStEq⟩]
        have hsLt : st.1 - 10000 < 594 := by have := st.2; omega
        rw [hMassEq _ hsLt]
        unfold unifiedStageMassNum certMassDen certScaleNum certScaleDen
        rw [if_neg h1]
        have hmPos : (0 : ℝ) < (certStageMass (st.1 - 10000) : ℝ) :=
          Nat.cast_pos.mpr (certStageMass_pos _ hsLt)
        push_cast
        field_simp [hmPos.ne']
        ring_nf; exact le_rfl
    · have hSum0 : (∑ c ∈ unifiedStageActiveCellsGen stageFn R0 M_dir st,
          unifiedStageCellVelGen stageFn valFn massFn st c *
            extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ))) p) = 0 :=
        Finset.sum_eq_zero fun c hc => hOnly c hc (fun hEq => hc₀Mem (hEq ▸ hc))
      rw [hSum0]
      exact div_nonneg (hExtIncNN p) hMassPos.le
  · have hSum0 : (∑ c ∈ unifiedStageActiveCellsGen stageFn R0 M_dir st,
        unifiedStageCellVelGen stageFn valFn massFn st c *
          extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ))) p) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      have hNotMem : p ∉ paperRefinedPoly R0 M_dir c := fun hp => hIn ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
      unfold extendZero; split_ifs
      · rw [Set.indicator_of_notMem hNotMem, mul_zero]
      · rw [mul_zero]
    rw [hSum0]
    exact div_nonneg (hExtIncNN p) hMassPos.le

/-- Polymorphic measurability & boundedness of `unifiedStageDensityIncGen` along any affine line. -/
private lemma intervalIntegrable_unifiedStageDensityIncGen_line
    (stageFn valFn : ℕ → ℕ → ℕ) (st : Fin 10594)
    (g : ℝ → ℝ × ℝ) (hg : Measurable g) :
    IntervalIntegrable (fun t => extendZero (unifiedStageDensityIncGen stageFn valFn st) (g t) /
      unifiedStageMassReal st) volume 0 1 := by
  have hMeasInc : Measurable (unifiedStageDensityIncGen stageFn valFn st) := by
    unfold unifiedStageDensityIncGen
    refine Measurable.ite measurableSet_halfOpenUnitSquare ?_ measurable_const
    by_cases h1 : st.1 < 10000
    · simp only [h1, ↓reduceIte]
      have hSlM : MeasurableSet {p : ℝ × ℝ | (3 : ℝ) * (st.1 : ℝ) / 80000 ≤ p.2 ∧
          p.2 < (3 : ℝ) * ((st.1 : ℝ) + 1) / 80000} := by
        have hEq : {p : ℝ × ℝ | (3 : ℝ) * (st.1 : ℝ) / 80000 ≤ p.2 ∧
            p.2 < (3 : ℝ) * ((st.1 : ℝ) + 1) / 80000} =
            (Prod.snd ⁻¹' Set.Ici ((3 : ℝ) * (st.1 : ℝ) / 80000)) ∩
            (Prod.snd ⁻¹' Set.Iio ((3 : ℝ) * ((st.1 : ℝ) + 1) / 80000)) := by ext p; simp
        rw [hEq]
        exact (measurableSet_Ici.preimage measurable_snd).inter (measurableSet_Iio.preimage measurable_snd)
      exact Measurable.ite hSlM measurable_const measurable_const
    · simp only [h1, ↓reduceIte]
      have hFloorMeas : ∀ f : ℝ × ℝ → ℝ, Measurable f → Measurable (fun p : ℝ × ℝ => Nat.floor (f p)) := by
        intro f hf
        refine measurable_to_countable' fun k => ?_
        by_cases hk0 : k = 0
        · subst hk0
          have hEq : (fun p : ℝ × ℝ => Nat.floor (f p)) ⁻¹' {0} = f ⁻¹' Set.Iio (1 : ℝ) := by
            ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iio, Nat.floor_eq_zero]
          rw [hEq]; exact measurableSet_Iio.preimage hf
        · have hEq : (fun p : ℝ × ℝ => Nat.floor (f p)) ⁻¹' {k} =
              f ⁻¹' (Set.Ici (k : ℝ) ∩ Set.Iio ((k : ℝ) + 1)) := by
            ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
              Set.mem_Ici, Set.mem_Iio]
            constructor
            · intro hEqK
              have hPos : 0 ≤ f p := by
                by_contra hNeg; push Not at hNeg
                have := Nat.floor_of_nonpos hNeg.le; omega
              exact (Nat.floor_eq_iff hPos).mp hEqK
            · rintro ⟨hLo, hHi⟩
              exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hLo)).mpr ⟨hLo, hHi⟩
          rw [hEq]; exact (measurableSet_Ici.inter measurableSet_Iio).preimage hf
      have hFl1 : Measurable (fun p : ℝ × ℝ => Nat.floor (400 * p.1)) :=
        hFloorMeas _ (measurable_const.mul measurable_fst)
      have hFl2 : Measurable (fun p : ℝ × ℝ => Nat.floor (400 * p.2)) :=
        hFloorMeas _ (measurable_const.mul measurable_snd)
      exact (measurable_of_countable (fun q : ℕ × ℕ =>
        if 150 ≤ q.1 ∧ stageFn q.1 q.2 = st.1 - 10000 + 1 then
          ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((valFn q.1 q.2 : ℝ) / 10000)
        else 0)).comp (hFl2.prodMk hFl1)
  have hMeasExt : Measurable (extendZero (unifiedStageDensityIncGen stageFn valFn st)) :=
    Measurable.ite measurableSet_closedUnitSquare hMeasInc measurable_const
  have hMeasF : Measurable (fun t => extendZero (unifiedStageDensityIncGen stageFn valFn st) (g t)) :=
    hMeasExt.comp hg
  have hValBd : ∃ M_v : ℝ, 19960 ≤ M_v ∧ ∀ u < 400, ∀ v < 400, (valFn u v : ℝ) ≤ M_v := by
    have hFin : ((fun q : ℕ × ℕ => (valFn q.1 q.2 : ℝ)) ''
        ({q : ℕ × ℕ | q.1 < 400} ∩ {q : ℕ × ℕ | q.2 < 400})).Finite :=
      ((Set.finite_lt_nat 400).prod (Set.finite_lt_nat 400)).image _
    rcases hFin.bddAbove with ⟨B₀, hB₀⟩
    refine ⟨max 19960 B₀, le_max_left _ _, fun u hu v hv => ?_⟩
    exact le_trans (hB₀ ⟨(u, v), ⟨hu, hv⟩, rfl⟩) (le_max_right _ _)
  rcases hValBd with ⟨M_v, hMv19, hMvLe⟩
  set B : ℝ := ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * (M_v / 10000)
  have hB0 : 0 ≤ B := by
    dsimp only [B]; unfold certScaleNum certScaleDen
    have hMv0 : 0 ≤ M_v := by linarith
    positivity
  have hBLe : ∀ p : ℝ × ℝ, unifiedStageDensityIncGen stageFn valFn st p ≤ B := by
    intro p; unfold unifiedStageDensityIncGen
    by_cases hBox : 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1
    · rw [if_pos hBox]
      by_cases h1 : st.1 < 10000
      · rw [if_pos h1]
        split_ifs
        · dsimp only [B]
          apply mul_le_mul_of_nonneg_left _ (by unfold certScaleNum certScaleDen; positivity)
          exact div_le_div_of_nonneg_right hMv19 (by norm_num)
        · exact hB0
      · rw [if_neg h1]
        dsimp only
        split_ifs
        · dsimp only [B]
          apply mul_le_mul_of_nonneg_left _ (by unfold certScaleNum certScaleDen; positivity)
          apply div_le_div_of_nonneg_right _ (by norm_num)
          have hcx : Nat.floor (400 * p.1) < 400 :=
            (Nat.floor_lt (by linarith [hBox.1])).mpr (by push_cast; linarith [hBox.2.1])
          have hcy : Nat.floor (400 * p.2) < 400 :=
            (Nat.floor_lt (by linarith [hBox.2.2.1])).mpr (by push_cast; linarith [hBox.2.2.2])
          exact hMvLe _ hcy _ hcx
        · exact hB0
    · rw [if_neg hBox]; exact hB0
  exact (intervalIntegrable_of_measurable_bounded (B := B) hMeasF
    (fun t => by
      unfold extendZero; split_ifs
      · exact unifiedStageDensityIncGen_nonneg _ _ _ _
      · exact le_rfl)
    (fun t => by
      unfold extendZero; split_ifs
      · exact hBLe _
      · exact hB0)).div_const _

/-- Polymorphic integral comparison over `[0, 1]` along `l` (ZERO `certStageGrid` unfolding!). -/
theorem sum_vel_mul_lambdaLine_le_band1BarLambdaGen
    (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (hMassEq : ∀ s < 594, massFn s = certStageMass s)
    {n R0 M_dir : ℕ} (hn : 0 < n) (hM : 0 < M_dir)
    (st : Fin 10594) (l : PaperBand1LineIdx n R0) :
    let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
    (∑ c ∈ unifiedStageActiveCellsGen stageFn R0 M_dir st,
      unifiedStageCellVelGen stageFn valFn massFn st c *
        lambdaLine (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
          l.dir (band1LineBasePt l).1 (band1LineBasePt l).2) ≤
      band1BarLambdaGen stageFn valFn M_dir st l.dir b := by
  intro b
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMPos : (0 : ℝ) < (M_dir : ℝ) := Nat.cast_pos.mpr hM
  have hrPos : (0 : ℝ) < (rInfVec l.dir : ℝ) := by
    have : 0 < rInfVec l.dir := by
      unfold rInfVec; by_contra h0
      exact l.dir_ne_zero (Prod.ext (Int.natAbs_eq_zero.mp (by omega)) (Int.natAbs_eq_zero.mp (by omega)))
    exact_mod_cast this
  have hξMem : (l.paperIntercept : ℝ) / (n : ℝ) ∈ band1BandInterval M_dir b := by
    unfold band1BandInterval
    have hnZPos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    set a : ℤ := l.paperIntercept * (M_dir : ℤ)
    have hDivMod : (n : ℤ) * b + a % (n : ℤ) = a := Int.mul_ediv_add_emod a (n : ℤ)
    have hModNN : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a hnZPos.ne'
    have hModLt : a % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos a hnZPos
    have hLoZ : b * (n : ℤ) ≤ a := by linarith
    have hHiZ : a < (b + 1) * (n : ℤ) := by linarith
    have hLoR : (b : ℝ) * (n : ℝ) ≤ (l.paperIntercept : ℝ) * (M_dir : ℝ) := by
      have : ((b * (n : ℤ) : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hLoZ
      dsimp only [a] at this; push_cast at this; linarith
    have hHiR : (l.paperIntercept : ℝ) * (M_dir : ℝ) < ((b : ℝ) + 1) * (n : ℝ) := by
      have : (a : ℝ) < (((b + 1) * (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hHiZ
      dsimp only [a] at this; push_cast at this; linarith
    exact ⟨(div_le_div_iff₀ hMPos hnPos).mpr hLoR, (div_lt_div_iff₀ hnPos hMPos).mpr hHiR⟩
  have hBarGe := lambdaLine_div_mass_le_band1BarLambdaGen stageFn valFn M_dir st l.dir b hξMem
  refine le_trans ?_ hBarGe
  unfold lambdaLine pChord
  by_cases hH : l.dir.2.natAbs ≤ l.dir.1.natAbs
  · simp only [hH, ↓reduceIte]
    have hIntSum : (∑ c ∈ unifiedStageActiveCellsGen stageFn R0 M_dir st,
        unifiedStageCellVelGen stageFn valFn massFn st c *
          (pH (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
            (band1LineBasePt l).1 (band1LineBasePt l).2 ((l.dir.2 : ℝ) / (l.dir.1 : ℝ)) / (rInfVec l.dir : ℝ))) =
        (∫ t in (0 : ℝ)..1,
          ∑ c ∈ unifiedStageActiveCellsGen stageFn R0 M_dir st,
            unifiedStageCellVelGen stageFn valFn massFn st c *
              extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
                (t, (band1LineBasePt l).2 + ((l.dir.2 : ℝ) / (l.dir.1 : ℝ)) * (t - (band1LineBasePt l).1))) /
          (rInfVec l.dir : ℝ) := by
      rw [intervalIntegral_finset_sum]
      · rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [intervalIntegral.integral_const_mul]
        unfold pH; ring
      · intro c _
        exact (intervalIntegrable_extendZero_ind_poly_H c _ _ _).const_mul _
    rw [hIntSum, div_right_comm]
    apply div_le_div_of_nonneg_right _ hrPos.le
    unfold pH
    rw [← intervalIntegral.integral_div]
    have hIntL : IntervalIntegrable (fun t =>
        ∑ c ∈ unifiedStageActiveCellsGen stageFn R0 M_dir st,
          unifiedStageCellVelGen stageFn valFn massFn st c *
            extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
              (t, (band1LineBasePt l).2 + ((l.dir.2 : ℝ) / (l.dir.1 : ℝ)) * (t - (band1LineBasePt l).1))) volume 0 1 :=
      intervalIntegrable_finset_sum _ _ 0 1 fun c _ => (intervalIntegrable_extendZero_ind_poly_H c _ _ _).const_mul _
    have hIntR := intervalIntegrable_unifiedStageDensityIncGen_line stageFn valFn st
      (fun t => (t, (band1LineBasePt l).2 + ((l.dir.2 : ℝ) / (l.dir.1 : ℝ)) * (t - (band1LineBasePt l).1)))
      (measurable_id.prodMk (measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const))))
    exact intervalIntegral.integral_mono_on zero_le_one hIntL hIntR fun t _ =>
      sum_vel_indicator_le_unifiedStageDensityIncGen_div_mass stageFn valFn massFn hMassEq st _
  · simp only [hH, ↓reduceIte]
    have hIntSum : (∑ c ∈ unifiedStageActiveCellsGen stageFn R0 M_dir st,
        unifiedStageCellVelGen stageFn valFn massFn st c *
          (pV (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
            (band1LineBasePt l).1 (band1LineBasePt l).2 ((l.dir.1 : ℝ) / (l.dir.2 : ℝ)) / (rInfVec l.dir : ℝ))) =
        (∫ t in (0 : ℝ)..1,
          ∑ c ∈ unifiedStageActiveCellsGen stageFn R0 M_dir st,
            unifiedStageCellVelGen stageFn valFn massFn st c *
              extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
                ((band1LineBasePt l).1 + ((l.dir.1 : ℝ) / (l.dir.2 : ℝ)) * (t - (band1LineBasePt l).2), t)) /
          (rInfVec l.dir : ℝ) := by
      rw [intervalIntegral_finset_sum]
      · rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [intervalIntegral.integral_const_mul]
        unfold pV; ring
      · intro c _
        exact (intervalIntegrable_extendZero_ind_poly_V c _ _ _).const_mul _
    rw [hIntSum, div_right_comm]
    apply div_le_div_of_nonneg_right _ hrPos.le
    unfold pV
    rw [← intervalIntegral.integral_div]
    have hIntL : IntervalIntegrable (fun t =>
        ∑ c ∈ unifiedStageActiveCellsGen stageFn R0 M_dir st,
          unifiedStageCellVelGen stageFn valFn massFn st c *
            extendZero (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
              ((band1LineBasePt l).1 + ((l.dir.1 : ℝ) / (l.dir.2 : ℝ)) * (t - (band1LineBasePt l).2), t)) volume 0 1 :=
      intervalIntegrable_finset_sum _ _ 0 1 fun c _ => (intervalIntegrable_extendZero_ind_poly_V c _ _ _).const_mul _
    have hIntR := intervalIntegrable_unifiedStageDensityIncGen_line stageFn valFn st
      (fun t => ((band1LineBasePt l).1 + ((l.dir.1 : ℝ) / (l.dir.2 : ℝ)) * (t - (band1LineBasePt l).2), t))
      ((measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const))).prodMk measurable_id)
    exact intervalIntegral.integral_mono_on zero_le_one hIntL hIntR fun t _ =>
      sum_vel_indicator_le_unifiedStageDensityIncGen_div_mass stageFn valFn massFn hMassEq st _

/-- **EXACT GEOMETRIC BAND-1 LINE-SUM UPPER BOUND (`exists_N_sum_pCell_lineInter_le_barLambda`)**:
    For all sufficiently large `n`, EVERY step `k < ⌊certMass * n⌋`, and EVERY Band-1 line `l`
    in band `b = Int.ediv (l.paperIntercept * M_dir) n`:
    `∑ c ∈ A_cur k, pCell k c * (|cellPts c ∩ linePts l| / |cellPts c|) ≤ (band1BarLambda M_dir (st k) l.dir b + 0.002 * certEpsDir) / n`! -/
theorem exists_N_sum_pCell_lineInter_le_barLambda {R0 M_dir : ℕ} (hM : 0 < M_dir) :
    ∃ N_line : ℕ, 1 ≤ N_line ∧ ∀ n ≥ N_line, ∀ (hn : 0 < n),
      ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n R0,
        let st := certStageOfStep n k
        let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
        (∑ c ∈ unifiedStageActiveCells R0 M_dir st,
          unifiedStagePCell R0 M_dir st c *
            (((paperRefinedCellPts hn R0 M_dir c ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
             ((paperRefinedCellPts hn R0 M_dir c).card : ℝ))) ≤
          (band1BarLambda M_dir st l.dir b + (2 / 1000 : ℝ) * certEpsDir) / (n : ℝ) := by
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hRatePos : 0 < certMaxStageRate := certMaxStageRate_pos
  set ε_a : ℝ := min (1 / 2 : ℝ) (((1 / 1000 : ℝ) * certEpsDir) / (certMaxStageRate + 1))
  have hεaPos : 0 < ε_a := lt_min (by norm_num) (by positivity)
  have hεaLeHalf : ε_a ≤ 1 / 2 := min_le_left _ _
  have hεaProd : ε_a * certMaxStageRate ≤ (1 / 1000 : ℝ) * certEpsDir := by
    have h1 : ε_a ≤ ((1 / 1000 : ℝ) * certEpsDir) / (certMaxStageRate + 1) := min_le_right _ _
    have h2 : ε_a * (certMaxStageRate + 1) ≤ (1 / 1000 : ℝ) * certEpsDir :=
      (le_div_iff₀ (by linarith)).mp h1
    nlinarith
  obtain ⟨N_ne, hNne1, hNEBound⟩ := exists_N_pos_area_cell_nonempty R0 M_dir hM
  obtain ⟨N_area, hAreaBound⟩ := exists_N_areaAcc (R0 := R0) (M_dir := M_dir) hM hεaPos
  set C_rem : ℝ := ((paperRefinedCellFinset R0 M_dir).card : ℝ) * 160000 * (3 / 2 : ℝ)
  let N_rem : ℕ := Nat.ceil (C_rem / ((1 / 1000 : ℝ) * certEpsDir)) + 1
  refine ⟨max (max N_ne N_area) N_rem, le_trans hNne1 (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun n hnGe hn k hk l => ?_⟩
  intro st b
  have hnNe : N_ne ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe)
  have hnArea : N_area ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe)
  have hnRem : N_rem ≤ n := le_trans (le_max_right _ _) hnGe
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hTermLe : ∀ c ∈ unifiedStageActiveCells R0 M_dir st,
      unifiedStagePCell R0 M_dir st c *
        (((paperRefinedCellPts hn R0 M_dir c ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
         ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) ≤
      (1 + ε_a) *
        (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c *
          lambdaLine (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
            l.dir (band1LineBasePt l).1 (band1LineBasePt l).2) / (n : ℝ) +
      (3 / 2 : ℝ) * 160000 / ((n : ℝ) ^ 2) := by
    intro c hc
    have hcP := paperRefinedCell_active_properties hk hc
    have hCardNE : (paperRefinedCellPts hn R0 M_dir c).card ≠ 0 := hNEBound n hnNe hn c hcP.1 hcP.2.1
    have hCardPos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hCardNE)
    have hAcc := (hAreaBound n hnArea hn c hcP.1 hCardNE).2
    have hRatioLe : polyArea R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤ 1 + ε_a := by
      linarith [(abs_le.mp hAcc).2]
    have hInvCard : polyArea R0 M_dir c / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤ (1 + ε_a) / ((n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ hCardPos (sq_pos_of_pos hnPos)]
      have hMul := (div_le_iff₀ hCardPos).mp hRatioLe
      linarith
    have hPCellEq : unifiedStagePCell R0 M_dir st c =
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c *
          polyArea R0 M_dir c :=
      unifiedStagePCellGen_eq_vel_mul_polyArea (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass R0 M_dir st hc
    have hVelNN : 0 ≤ unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c := by
      unfold unifiedStageCellVelGen; split_ifs <;> positivity
    have hVelLe : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c ≤ 160000 :=
      stage_cell_velocity_le st c
    have hInterLe := card_refinedCell_inter_band1Line_le hn (M_dir := M_dir) c l
    set L_c := lambdaLine (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
        l.dir (band1LineBasePt l).1 (band1LineBasePt l).2
    have hProd : unifiedStagePCell R0 M_dir st c / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c *
          ((1 + ε_a) / ((n : ℝ) ^ 2)) := by
      rw [hPCellEq, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hInvCard hVelNN
    calc unifiedStagePCell R0 M_dir st c *
          (((paperRefinedCellPts hn R0 M_dir c ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
           ((paperRefinedCellPts hn R0 M_dir c).card : ℝ))
        = (unifiedStagePCell R0 M_dir st c / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) *
          ((paperRefinedCellPts hn R0 M_dir c ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) := by ring
      _ ≤ (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c *
            ((1 + ε_a) / ((n : ℝ) ^ 2))) * (L_c * (n : ℝ) + 1) :=
          mul_le_mul hProd hInterLe (Nat.cast_nonneg _) (mul_nonneg hVelNN (by positivity))
      _ = (1 + ε_a) *
            (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c * L_c) / (n : ℝ) +
          (1 + ε_a) * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c / ((n : ℝ) ^ 2) := by
          field_simp [hnPos.ne']
      _ ≤ (1 + ε_a) *
            (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c * L_c) / (n : ℝ) +
          (3 / 2 : ℝ) * 160000 / ((n : ℝ) ^ 2) := by
          apply add_le_add le_rfl
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          have h1 : 1 + ε_a ≤ 3 / 2 := by linarith
          exact mul_le_mul h1 hVelLe hVelNN (by norm_num)
  have hSumLe : (∑ c ∈ unifiedStageActiveCells R0 M_dir st,
        unifiedStagePCell R0 M_dir st c *
          (((paperRefinedCellPts hn R0 M_dir c ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
           ((paperRefinedCellPts hn R0 M_dir c).card : ℝ))) ≤
      (1 + ε_a) * band1BarLambda M_dir st l.dir b / (n : ℝ) + C_rem / ((n : ℝ) ^ 2) := by
    have hBarBound := sum_vel_mul_lambdaLine_le_band1BarLambdaGen
      (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (fun _ _ => rfl) hn hM st l
    calc _ ≤ ∑ c ∈ unifiedStageActiveCells R0 M_dir st,
          ((1 + ε_a) *
            (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c *
              lambdaLine (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
                l.dir (band1LineBasePt l).1 (band1LineBasePt l).2) / (n : ℝ) +
            (3 / 2 : ℝ) * 160000 / ((n : ℝ) ^ 2)) := Finset.sum_le_sum hTermLe
      _ = (1 + ε_a) * (∑ c ∈ unifiedStageActiveCells R0 M_dir st,
            unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st c *
              lambdaLine (Set.indicator (paperRefinedPoly R0 M_dir c) (fun _ => (1 : ℝ)))
                l.dir (band1LineBasePt l).1 (band1LineBasePt l).2) / (n : ℝ) +
          ((unifiedStageActiveCells R0 M_dir st).card : ℝ) * ((3 / 2 : ℝ) * 160000) / ((n : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ (1 + ε_a) * band1BarLambda M_dir st l.dir b / (n : ℝ) + C_rem / ((n : ℝ) ^ 2) := by
          apply add_le_add
          · apply div_le_div_of_nonneg_right _ hnPos.le
            exact mul_le_mul_of_nonneg_left hBarBound (by positivity)
          · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
            have hSub : unifiedStageActiveCells R0 M_dir st ⊆ paperRefinedCellFinset R0 M_dir := fun c hc =>
              (paperRefinedCell_active_properties hk hc).1
            have hCard : ((unifiedStageActiveCells R0 M_dir st).card : ℝ) ≤ ((paperRefinedCellFinset R0 M_dir).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card hSub)
            dsimp only [C_rem]
            nlinarith
  set barL : ℝ := band1BarLambda M_dir st l.dir b
  have hBarLeMax : barL ≤ certMaxStageRate := by
    have hTilde := band1TildeLambda_le_certMaxStageRate M_dir st l.dir b
    unfold band1TildeLambda band1TildeLambdaGen at hTilde
    have hBarEq : barL = band1BarLambdaGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) M_dir st l.dir b := rfl
    have : 0 ≤ (1 / 100 : ℝ) * certEpsDir := by positivity
    linarith
  have hEpsBar : ε_a * barL ≤ (1 / 1000 : ℝ) * certEpsDir :=
    le_trans (mul_le_mul_of_nonneg_left hBarLeMax hεaPos.le) hεaProd
  have hRemN : C_rem / (n : ℝ) ≤ (1 / 1000 : ℝ) * certEpsDir := by
    have hNGe : C_rem / ((1 / 1000 : ℝ) * certEpsDir) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnRem)
    have hMul := (div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * certEpsDir)).mp hNGe
    exact (div_le_iff₀ hnPos).mpr (by linarith)
  calc _ ≤ (1 + ε_a) * barL / (n : ℝ) + C_rem / ((n : ℝ) ^ 2) := hSumLe
    _ = (barL + ε_a * barL + C_rem / (n : ℝ)) / (n : ℝ) := by
        field_simp [hnPos.ne']
    _ ≤ (barL + (2 / 1000 : ℝ) * certEpsDir) / (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ hnPos.le
        linarith

/-! ### 4. Concrete Core Global Tracking Rules & Full Deterministic Redundancy -/

/-- Relative tolerance `ε_gloCore` for macro-cell open counts and Band-1 line-cell open counts,
    chosen strictly small enough that `(1 + ε) / (1 - ε) * barLambda + grz ≤ barLambda + 0.01 * certEpsDir`! -/
noncomputable def certGloCoreRelTol : ℝ :=
  min (1 / 4 : ℝ) (((1 / 1000 : ℝ) * certEpsDir) / (certMaxStageRate + 1))

lemma certGloCoreRelTol_pos : 0 < certGloCoreRelTol := by
  unfold certGloCoreRelTol
  have h1 : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have h2 : 0 < certMaxStageRate := certMaxStageRate_pos
  exact lt_min (by norm_num) (by positivity)

lemma certGloCoreRelTol_le_quarter : certGloCoreRelTol ≤ 1 / 4 := min_le_left _ _

/-- Macro-cell relative open-count tracking failure rule: fires at `k < N` whenever any active
    refined cell `c ∈ spec.A_cur k` deviates from `concreteQRef k c` by more than `certGloCoreRelTol`. -/
def ruleGloMacroOpenTrack {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))) :=
  fun k pref =>
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := pref (Fin.last k.1)
    k.1 < Nat.floor (certMass * (n : ℝ)) ∧
      ∃ c ∈ spec.A_cur k.1,
        certGloCoreRelTol * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c <
          |((st.openSet ∩ spec.cellPts c).card : ℝ) -
            concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c|

/-- Open Band-1 line-cell upper tracking failure rule (Lemma 4.4(i)): fires at `k < N` whenever
    any open Band-1 line `l` (`(st.lineState l).1 < 2`) and active cell `c ∈ spec.A_cur k` exceed
    `(1 + certGloCoreRelTol) * (|cellPts c ∩ linePts l| / |cellPts c|) * (concreteQRef k c / β_d) + grz_n(k, c)`,
    where `grz_n(k, c) = (0.0005 * certEpsDir / n) * concreteQRef k c`. -/
def ruleGloBand1LineOpenTrack {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))) :=
  fun k pref =>
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := pref (Fin.last k.1)
    k.1 < Nat.floor (certMass * (n : ℝ)) ∧
      ∃ l : PaperBand1LineIdx n R0, (st.lineState l).1 < 2 ∧
        ∃ c ∈ spec.A_cur k.1,
          let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
          let β : ℝ := band1BetaTotStep M_dir n k.1 l.dir b
          let qRef := concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c
          (1 + certGloCoreRelTol) *
              (((spec.cellPts c ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c).card : ℝ)) *
              (qRef / β) +
            ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) * qRef <
          ((st.openSet ∩ spec.cellPts c ∩ spec.linePts l).card : ℝ)

/-- Core global tracking rule combining macro-cell open tracking and Band-1 line-cell open tracking. -/
def ruleGloCore {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))) :=
  orFailureRule
    (ruleGloMacroOpenTrack hn R0 M_dir RB2 C0 uMax eta1)
    (ruleGloBand1LineOpenTrack hn R0 M_dir RB2 C0 uMax eta1)

/-- **DETERMINISTIC DISCHARGE OF `hTrackImpliesNoEmpty`**:
    Whenever `2 ≤ concreteQRef k c` on all active cells, `¬ ruleGloCore` implies
    `¬ ruleGloOpenLower spec concreteEmptyThresh`! -/
theorem not_ruleGloOpenLower_of_not_gloCore {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (hQRefGe2 : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
        2 ≤ concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c)
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hNotCore : ¬ ruleGloCore hn R0 M_dir RB2 C0 uMax eta1 k pref) :
    ¬ ruleGloOpenLower (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) concreteEmptyThresh k pref := by
  refine not_ruleGloOpenLower_of_qTrack _ (concreteQRef hn R0 M_dir RB2 C0 uMax eta1) k pref ?_
  intro hk c hc
  have hQ2 := hQRefGe2 k.1 hk c hc
  have hNotMacro : ¬ ruleGloMacroOpenTrack hn R0 M_dir RB2 C0 uMax eta1 k pref :=
    fun h => hNotCore (Or.inl h)
  have hAbs : |(((pref (Fin.last k.1)).openSet ∩
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c).card : ℝ) -
      concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c| ≤
      certGloCoreRelTol * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c := by
    by_contra hGt; push Not at hGt
    exact hNotMacro ⟨hk, c, hc, hGt⟩
  refine ⟨by linarith, le_trans hAbs ?_⟩
  have hQPos : 0 ≤ concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c := by linarith
  have hTolLe : certGloCoreRelTol ≤ 1 / 2 := le_trans certGloCoreRelTol_le_quarter (by norm_num)
  exact mul_le_mul_of_nonneg_right hTolLe hQPos

/-- Pure scalar budget inequality isolating the Band-1 slack algebra (keeps `nlinarith` O(1)!). -/
private lemma band1_slack_scalar_budget {ε barL epsD maxR β nR : ℝ}
    (hε0 : 0 ≤ ε) (hεQ : ε ≤ 1 / 4) (hBar0 : 0 ≤ barL) (hBarLe : barL ≤ maxR)
    (hEps0 : 0 < epsD) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hn0 : 0 < nR)
    (hTolRate : ε * maxR ≤ (1 / 1000 : ℝ) * epsD) :
    ((1 + ε) / (1 - ε)) * (1 / β) * ((barL + (2 / 1000 : ℝ) * epsD) / nR) +
      ((5 / 10000 : ℝ) * epsD / nR) / (1 - ε) ≤
    (barL + (1 / 100 : ℝ) * epsD) / (β * nR) := by
  have h1mPos : 0 < 1 - ε := by linarith
  have hRatio : (1 + ε) / (1 - ε) = 1 + (2 * ε) / (1 - ε) := by
    field_simp [h1mPos.ne']; ring
  have hRatioLe : (1 + ε) / (1 - ε) ≤ 1 + (8 / 3 : ℝ) * ε := by
    rw [hRatio]
    apply add_le_add le_rfl
    rw [div_le_iff₀ h1mPos]
    nlinarith
  have hEpsBar : ε * barL ≤ (1 / 1000 : ℝ) * epsD :=
    le_trans (mul_le_mul_of_nonneg_left hBarLe hε0) hTolRate
  have hMainTerm : ((1 + ε) / (1 - ε)) * (barL + (2 / 1000 : ℝ) * epsD) ≤
      barL + (8 / 1000 : ℝ) * epsD := by
    have hProd1 : ((1 + ε) / (1 - ε)) * (barL + (2 / 1000 : ℝ) * epsD) ≤
        (1 + (8 / 3 : ℝ) * ε) * (barL + (2 / 1000 : ℝ) * epsD) :=
      mul_le_mul_of_nonneg_right hRatioLe (by linarith)
    nlinarith
  have hGrzTerm : ((5 / 10000 : ℝ) * epsD / nR) / (1 - ε) ≤
      ((1 / 1000 : ℝ) * epsD) / (β * nR) := by
    have h1 : (5 / 10000 : ℝ) * epsD / (1 - ε) ≤ (1 / 1000 : ℝ) * epsD := by
      rw [div_le_iff₀ h1mPos]; nlinarith
    have h2 : ((5 / 10000 : ℝ) * epsD / nR) / (1 - ε) =
        ((5 / 10000 : ℝ) * epsD / (1 - ε)) / nR := by ring
    rw [h2]
    calc ((5 / 10000 : ℝ) * epsD / (1 - ε)) / nR
        ≤ ((1 / 1000 : ℝ) * epsD) / nR := div_le_div_of_nonneg_right h1 hn0.le
      _ ≤ ((1 / 1000 : ℝ) * epsD) / (β * nR) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hβ0 hn0) (by nlinarith)
  have hRew : ((1 + ε) / (1 - ε)) * (1 / β) * ((barL + (2 / 1000 : ℝ) * epsD) / nR) =
      (((1 + ε) / (1 - ε)) * (barL + (2 / 1000 : ℝ) * epsD)) / (β * nR) := by
    field_simp [hβ0.ne', hn0.ne']
  rw [hRew]
  calc _ ≤ (barL + (8 / 1000 : ℝ) * epsD) / (β * nR) + ((1 / 1000 : ℝ) * epsD) / (β * nR) :=
        add_le_add (div_le_div_of_nonneg_right hMainTerm (mul_pos hβ0 hn0).le) hGrzTerm
    _ = (barL + (9 / 1000 : ℝ) * epsD) / (β * nR) := by rw [← add_div]; congr 1; ring
    _ ≤ (barL + (1 / 100 : ℝ) * epsD) / (β * nR) :=
        div_le_div_of_nonneg_right (by linarith) (mul_pos hβ0 hn0).le

private lemma concretePaperSpecGen_targetRate_eq {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (hMassPos : ∀ s < 594, 0 < massFn s)
    (hBij : ∀ s < 594, (∑ u ∈ Finset.range 400, ∑ v ∈ Finset.range 400,
      if 150 ≤ u ∧ stageFn u v = s + 1 then valFn u v else 0) = massFn s)
    (stageOfStep : ℕ → Fin 10594) (exitTickNat : ℕ → ℕ)
    (hLowMax : ℕ → ℝ) (pSub : ℕ → (Fin n × Fin n) → ℝ)
    (k : ℕ) (l : PaperBand1LineIdx n R0) :
    (concretePaperSpecGen hn R0 M_dir RB2 stageFn valFn massFn hMassPos hBij
      stageOfStep exitTickNat hLowMax pSub).targetRate k l =
    (band1BarLambdaGen stageFn valFn M_dir (stageOfStep k) l.dir
        (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)) + (1 / 100 : ℝ) * certEpsDir) /
      (band1BetaTotStepGen stageFn valFn stageOfStep M_dir n k l.dir
        (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)) * (n : ℝ)) := rfl

private lemma concretePaperSpecGen_A_cur_eq {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (hMassPos : ∀ s < 594, 0 < massFn s)
    (hBij : ∀ s < 594, (∑ u ∈ Finset.range 400, ∑ v ∈ Finset.range 400,
      if 150 ≤ u ∧ stageFn u v = s + 1 then valFn u v else 0) = massFn s)
    (stageOfStep : ℕ → Fin 10594) (exitTickNat : ℕ → ℕ)
    (hLowMax : ℕ → ℝ) (pSub : ℕ → (Fin n × Fin n) → ℝ) (k : ℕ) :
    (concretePaperSpecGen hn R0 M_dir RB2 stageFn valFn massFn hMassPos hBij
      stageOfStep exitTickNat hLowMax pSub).A_cur k =
    unifiedStageActiveCellsGen stageFn R0 M_dir (stageOfStep k) := rfl

private lemma concretePaperSpecGen_pCell_eq {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (hMassPos : ∀ s < 594, 0 < massFn s)
    (hBij : ∀ s < 594, (∑ u ∈ Finset.range 400, ∑ v ∈ Finset.range 400,
      if 150 ≤ u ∧ stageFn u v = s + 1 then valFn u v else 0) = massFn s)
    (stageOfStep : ℕ → Fin 10594) (exitTickNat : ℕ → ℕ)
    (hLowMax : ℕ → ℝ) (pSub : ℕ → (Fin n × Fin n) → ℝ) (k : ℕ) (c : PaperRefinedCell R0) :
    (concretePaperSpecGen hn R0 M_dir RB2 stageFn valFn massFn hMassPos hBij
      stageOfStep exitTickNat hLowMax pSub).pCell k c =
    unifiedStagePCellGen valFn massFn R0 M_dir (stageOfStep k) c := rfl

private lemma concretePaperSpecGen_cellPts_eq {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (hMassPos : ∀ s < 594, 0 < massFn s)
    (hBij : ∀ s < 594, (∑ u ∈ Finset.range 400, ∑ v ∈ Finset.range 400,
      if 150 ≤ u ∧ stageFn u v = s + 1 then valFn u v else 0) = massFn s)
    (stageOfStep : ℕ → Fin 10594) (exitTickNat : ℕ → ℕ)
    (hLowMax : ℕ → ℝ) (pSub : ℕ → (Fin n × Fin n) → ℝ) (c : PaperRefinedCell R0) :
    (concretePaperSpecGen hn R0 M_dir RB2 stageFn valFn massFn hMassPos hBij
      stageOfStep exitTickNat hLowMax pSub).cellPts c =
    paperRefinedCellPts hn R0 M_dir c := rfl

private lemma concretePaperSpecGen_linePts_eq {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (hMassPos : ∀ s < 594, 0 < massFn s)
    (hBij : ∀ s < 594, (∑ u ∈ Finset.range 400, ∑ v ∈ Finset.range 400,
      if 150 ≤ u ∧ stageFn u v = s + 1 then valFn u v else 0) = massFn s)
    (stageOfStep : ℕ → Fin 10594) (exitTickNat : ℕ → ℕ)
    (hLowMax : ℕ → ℝ) (pSub : ℕ → (Fin n × Fin n) → ℝ) (l : PaperBand1LineIdx n R0) :
    (concretePaperSpecGen hn R0 M_dir RB2 stageFn valFn massFn hMassPos hBij
      stageOfStep exitTickNat hLowMax pSub).linePts l =
    latticeLinePts l.dir l.toLatticeIntercept := rfl

/-- **DETERMINISTIC DISCHARGE OF `hTrackImpliesSlack`**:
    Whenever `2 ≤ concreteQRef`, `targetRate < 1`, and `exists_N_sum_pCell_lineInter_le_barLambda`
    hold at `n`, `¬ ruleGloCore` implies `¬ ruleGloBand1Slack spec`! -/
theorem not_ruleGloBand1Slack_of_not_gloCore {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (hQRefGe2 : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
        2 ≤ concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c)
    (hTgtLt1 : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate k l < 1)
    (hLineSum : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n R0,
      let st := certStageOfStep n k
      let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
      (∑ c ∈ unifiedStageActiveCells R0 M_dir st,
        unifiedStagePCell R0 M_dir st c *
          (((paperRefinedCellPts hn R0 M_dir c ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
           ((paperRefinedCellPts hn R0 M_dir c).card : ℝ))) ≤
        (band1BarLambda M_dir st l.dir b + (2 / 1000 : ℝ) * certEpsDir) / (n : ℝ))
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hNotCore : ¬ ruleGloCore hn R0 M_dir RB2 C0 uMax eta1 k pref) :
    ¬ ruleGloBand1Slack (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k pref := by
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  rintro ⟨hkN, l, hlOpen, hBad⟩
  have hNotMacro : ¬ ruleGloMacroOpenTrack hn R0 M_dir RB2 C0 uMax eta1 k pref :=
    fun h => hNotCore (Or.inl h)
  have hNotLine : ¬ ruleGloBand1LineOpenTrack hn R0 M_dir RB2 C0 uMax eta1 k pref :=
    fun h => hNotCore (Or.inr h)
  let st := pref (Fin.last k.1)
  let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
  have hβPos : 0 < band1BetaTotStep M_dir n k.1 l.dir b := betaTotOf_band1ParamOfLoad_pos _
  have hβLe1 : band1BetaTotStep M_dir n k.1 l.dir b ≤ 1 := betaTotOf_band1ParamOfLoad_le_one _
  have hBarLeMax : band1BarLambda M_dir (certStageOfStep n k.1) l.dir b ≤ certMaxStageRate := by
    have hT := band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n k.1) l.dir b
    unfold band1TildeLambda band1TildeLambdaGen at hT
    have hEpsNN : (0 : ℝ) ≤ (1 / 100 : ℝ) * certEpsDir := by unfold certEpsDir; norm_num
    change band1BarLambdaGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        M_dir (certStageOfStep n k.1) l.dir b ≤ certMaxStageRate
    linarith
  have hBarNN : 0 ≤ band1BarLambda M_dir (certStageOfStep n k.1) l.dir b :=
    band1BarLambdaGen_nonneg _ _ _ _ _ _
  have hTargetEq : spec.targetRate k.1 l =
      (band1BarLambda M_dir (certStageOfStep n k.1) l.dir b + (1 / 100 : ℝ) * certEpsDir) /
        (band1BetaTotStep M_dir n k.1 l.dir b * (n : ℝ)) := by
    exact concretePaperSpecGen_targetRate_eq hn R0 M_dir RB2
      (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
      certStageMass_pos certStageGridSum_eq_certStageMass
      (certStageOfStep n) (fun b0 => certTick (unifiedCumMassNumNat b0) n)
      (concreteHLowMax C0 uMax eta1 n) (concretePSub hn R0 M_dir RB2) k.1 l
  have hLS : (∑ c ∈ spec.A_cur k.1, spec.pCell k.1 c *
        (((spec.cellPts c ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c).card : ℝ))) ≤
      (band1BarLambda M_dir (certStageOfStep n k.1) l.dir b + (2 / 1000 : ℝ) * certEpsDir) / (n : ℝ) := by
    have h0 := hLineSum k.1 hkN l
    have hA : spec.A_cur k.1 = unifiedStageActiveCells R0 M_dir (certStageOfStep n k.1) :=
      concretePaperSpecGen_A_cur_eq hn R0 M_dir RB2
        (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        certStageMass_pos certStageGridSum_eq_certStageMass
        (certStageOfStep n) (fun b0 => certTick (unifiedCumMassNumNat b0) n)
        (concreteHLowMax C0 uMax eta1 n) (concretePSub hn R0 M_dir RB2) k.1
    have hP : ∀ c, spec.pCell k.1 c = unifiedStagePCell R0 M_dir (certStageOfStep n k.1) c :=
      fun c => concretePaperSpecGen_pCell_eq hn R0 M_dir RB2
        (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        certStageMass_pos certStageGridSum_eq_certStageMass
        (certStageOfStep n) (fun b0 => certTick (unifiedCumMassNumNat b0) n)
        (concreteHLowMax C0 uMax eta1 n) (concretePSub hn R0 M_dir RB2) k.1 c
    have hC : ∀ c, spec.cellPts c = paperRefinedCellPts hn R0 M_dir c :=
      fun c => concretePaperSpecGen_cellPts_eq hn R0 M_dir RB2
        (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        certStageMass_pos certStageGridSum_eq_certStageMass
        (certStageOfStep n) (fun b0 => certTick (unifiedCumMassNumNat b0) n)
        (concreteHLowMax C0 uMax eta1 n) (concretePSub hn R0 M_dir RB2) c
    have hL : spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept :=
      concretePaperSpecGen_linePts_eq hn R0 M_dir RB2
        (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
        certStageMass_pos certStageGridSum_eq_certStageMass
        (certStageOfStep n) (fun b0 => certTick (unifiedCumMassNumNat b0) n)
        (concreteHLowMax C0 uMax eta1 n) (concretePSub hn R0 M_dir RB2) l
    rw [hA]
    refine le_trans (le_of_eq ?_) h0
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hP c, hC c, hL]
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hTolLeQ : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
  have hTol0 : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_pos.le
  have hTolRate : certGloCoreRelTol * certMaxStageRate ≤ (1 / 1000 : ℝ) * certEpsDir := by
    have h1 : certGloCoreRelTol ≤ ((1 / 1000 : ℝ) * certEpsDir) / (certMaxStageRate + 1) := min_le_right _ _
    have h2 : certGloCoreRelTol * (certMaxStageRate + 1) ≤ (1 / 1000 : ℝ) * certEpsDir :=
      (le_div_iff₀ (by linarith [certMaxStageRate_pos])).mp h1
    nlinarith
  have hRealHitLe :
      realHitProb (spec.A_cur k.1) (spec.pCell k.1) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) ≤
      spec.targetRate k.1 l := by
    unfold realHitProb
    have hTerm : ∀ c ∈ spec.A_cur k.1,
        (if (st.openSet ∩ spec.cellPts c).card = 0 then (0 : ℝ)
         else spec.pCell k.1 c *
           (((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) /
            ((st.openSet ∩ spec.cellPts c).card : ℝ))) ≤
        ((1 + certGloCoreRelTol) / (1 - certGloCoreRelTol)) *
          (1 / band1BetaTotStep M_dir n k.1 l.dir b) *
          (spec.pCell k.1 c *
            (((spec.cellPts c ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c).card : ℝ))) +
        spec.pCell k.1 c * (((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) / (1 - certGloCoreRelTol)) := by
      intro c hc
      have hQ2 := hQRefGe2 k.1 hkN c hc
      have hMacroLe : |((st.openSet ∩ spec.cellPts c).card : ℝ) -
          concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c| ≤
          certGloCoreRelTol * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c := by
        by_contra hGt; push Not at hGt
        exact hNotMacro ⟨hkN, c, hc, hGt⟩
      have hLineLe : ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) ≤
          (1 + certGloCoreRelTol) *
            (((spec.cellPts c ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c).card : ℝ)) *
            (concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c / band1BetaTotStep M_dir n k.1 l.dir b) +
          ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) *
            concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c := by
        rw [Finset.inter_comm]
        by_contra hGt; push Not at hGt
        exact hNotLine ⟨hkN, l, hlOpen, c, hc, hGt⟩
      have hp0 : 0 ≤ spec.pCell k.1 c := spec.hp0 k.1 c hc
      generalize concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c = qRef at hQ2 hMacroLe hLineLe
      generalize band1BetaTotStep M_dir n k.1 l.dir b = β at hβPos hLineLe ⊢
      have hQPos : 0 < qRef := by linarith
      have hOpenGe : (1 - certGloCoreRelTol) * qRef ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ) := by
        linarith [(abs_le.mp hMacroLe).1]
      have hOpenPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c).card : ℝ) := by
        have : 0 < (1 - certGloCoreRelTol) * qRef := mul_pos (by linarith) hQPos
        linarith
      have hOpenNE : (st.openSet ∩ spec.cellPts c).card ≠ 0 := by
        intro h0; rw [h0, Nat.cast_zero] at hOpenPos; linarith
      rw [if_neg hOpenNE]
      have hDivLe : ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) /
            ((st.openSet ∩ spec.cellPts c).card : ℝ) ≤
          ((1 + certGloCoreRelTol) *
              (((spec.cellPts c ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c).card : ℝ)) *
              (qRef / β) +
            ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) * qRef) /
            ((1 - certGloCoreRelTol) * qRef) := by
        have h1 := div_le_div_of_nonneg_right hLineLe hOpenPos.le
        have h2 := div_le_div_of_nonneg_left (by positivity :
            0 ≤ (1 + certGloCoreRelTol) *
              (((spec.cellPts c ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c).card : ℝ)) *
              (qRef / β) + ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) * qRef)
          (mul_pos (by linarith) hQPos) hOpenGe
        exact le_trans h1 h2
      have hSimp :
          ((1 + certGloCoreRelTol) *
              (((spec.cellPts c ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c).card : ℝ)) *
              (qRef / β) +
            ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) * qRef) /
            ((1 - certGloCoreRelTol) * qRef) =
          ((1 + certGloCoreRelTol) / (1 - certGloCoreRelTol)) * (1 / β) *
            (((spec.cellPts c ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c).card : ℝ)) +
          (((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) / (1 - certGloCoreRelTol)) := by
        have hDenNe : 1 - certGloCoreRelTol ≠ 0 := by linarith
        field_simp [hQPos.ne', hβPos.ne', hDenNe]
      rw [hSimp] at hDivLe
      have hMul := mul_le_mul_of_nonneg_left hDivLe hp0
      linarith
    have hSum1 := Finset.sum_le_sum hTerm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, spec.hpSum k.1, one_mul] at hSum1
    rw [hTargetEq]
    generalize band1BarLambda M_dir (certStageOfStep n k.1) l.dir b = barL at hBarLeMax hBarNN hLS ⊢
    generalize band1BetaTotStep M_dir n k.1 l.dir b = β at hβPos hβLe1 hSum1 ⊢
    have hCoeffNN : 0 ≤ ((1 + certGloCoreRelTol) / (1 - certGloCoreRelTol)) * (1 / β) := by
      have : 0 < 1 - certGloCoreRelTol := by linarith
      positivity
    have hCombined := le_trans hSum1 (add_le_add (mul_le_mul_of_nonneg_left hLS hCoeffNN) le_rfl)
    exact le_trans hCombined
      (band1_slack_scalar_budget hTol0 hTolLeQ hBarNN hBarLeMax hEpsPos hβPos hβLe1 hnPos hTolRate)
  rcases hBad with hGt | hGe1
  · exact not_lt_of_ge hRealHitLe hGt
  · exact not_lt_of_ge (le_trans hGe1 hRealHitLe) (hTgtLt1 k.1 hkN l)

/-- Strict `< 1` upper bound on `spec.targetRate j l` for all large `n` (immediate from
    `certBand1RateConst / n < 1` for `n > certBand1RateConst`). -/
theorem exists_N_targetRate_lt_one {R0 M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ,
      lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ)) :
    ∃ N_lt1 : ℕ, ∀ n ≥ N_lt1, ∀ (hn : 0 < n) (RB2 : ℕ) (C0 uMax eta1 : ℝ),
      ∀ j ≤ Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n R0,
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate j l < 1 := by
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  let N_sn : ℕ := Nat.ceil (((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir))
  let N_rc : ℕ := Nat.ceil certBand1RateConst + 1
  refine ⟨max 1 (max N_sn N_rc), fun n hnGe hn RB2 C0 uMax eta1 j hj l => ?_⟩
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have hGe : (N_sn : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)
    have hCeil : ((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) hGe
    have hMul := (div_le_iff₀ (by positivity : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir)).mp hCeil
    linarith
  have hLe := concreteTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj l
  have hRcLt : certBand1RateConst < (n : ℝ) := by
    have hGe : (Nat.ceil certBand1RateConst : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)
    linarith [Nat.le_ceil certBand1RateConst]
  exact lt_of_le_of_lt hLe ((div_lt_one hnPos).mpr hRcLt)

/-- **UNIFIED DETERMINISTIC CORE DISCHARGE (`exists_params_gloCore_implies_all_three`)**:
    Given ONLY `hPhase2Cert` (and `certM400_all_directions_pure`), produces the exact `M_dir` and
    threshold `N_core` such that for ANY `rGloTrack` that includes `ruleGloCore` (i.e.,
    `¬ rGloTrack → ¬ ruleGloCore`), ALL THREE deterministic fields of `ConcretePaperFullFourTails`
    (`hTrackImpliesNoEmpty`, `hTrackImpliesSlack`, `hTrackImpliesTarget`) hold verbatim! -/
theorem exists_params_gloCore_implies_all_three
    (hPhase2Cert : ∀ s < 594, ∀ u < 400, ∀ v < 400,
      150 ≤ u → gridTreeGet certStageGrid u v = s + 1 →
      ∀ x y : ℝ, (u : ℝ) / 400 ≤ x → x < ((u : ℝ) + 1) / 400 →
                 (v : ℝ) / 400 ≤ y → y < ((v : ℝ) + 1) / 400 →
        alphaRho (rhoTildeStageActual s) x y < 1 - certEps0) :
    let p := certScheduleBaseActual
    ∃ M_dir : ℕ, 0 < M_dir ∧ 80000 ∣ M_dir ∧
      2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ) ∧
      ∃ c_qRef : ℝ, 0 < c_qRef ∧
        ∃ N_core : ℕ, 3 ≤ N_core ∧ ∀ n ≥ N_core, ∀ (hn : 0 < n),
          let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
          let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
          (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ c ∈ spec.A_cur k,
            c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
              concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c ∧
            2 ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c) ∧
          (∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
             (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
            ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k pref →
              ¬ ruleGloOpenLower spec concreteEmptyThresh k pref ∧
              ¬ ruleGloBand1Slack spec k pref ∧
              ¬ ruleGloTargetLeOne spec k pref) := by
  intro p
  obtain ⟨M_dir, hMPos, hMDiv, hMSize, c_qRef, hcQRefPos, N_qRef, hNqRef3, hQRefAll⟩ :=
    exists_params_and_N_concreteQRef_lower hPhase2Cert
  obtain ⟨N_line, _, hLineAll⟩ := exists_N_sum_pCell_lineInter_le_barLambda (R0 := p.R0) hMPos
  obtain ⟨N_lt1, hLt1All⟩ := exists_N_targetRate_lt_one (R0 := p.R0) hMPos hMDiv
    (fun d hd x y => (certM400_all_directions_pure d hd x y).1) hMSize
  refine ⟨M_dir, hMPos, hMDiv, hMSize, c_qRef, hcQRefPos, max (max N_qRef N_line) N_lt1,
    le_trans hNqRef3 (le_trans (le_max_left _ _) (le_max_left _ _)), fun n hnGe hn => ?_⟩
  have hnQ : N_qRef ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe)
  have hnL : N_line ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe)
  have hnT : N_lt1 ≤ n := le_trans (le_max_right _ _) hnGe
  rcases hQRefAll n hnQ hn with ⟨_, hTgtLe1, hQGe⟩
  refine ⟨hQGe, fun k pref hNotCore => ?_⟩
  refine ⟨not_ruleGloOpenLower_of_not_gloCore hn p.R0 M_dir _ p.C0 p.uMax p.eta1
            (fun j hj c hc => (hQGe j hj c hc).2) k pref hNotCore,
          not_ruleGloBand1Slack_of_not_gloCore hn p.R0 M_dir _ p.C0 p.uMax p.eta1
            (fun j hj c hc => (hQGe j hj c hc).2)
            (fun j hj l => hLt1All n hnT hn _ p.C0 p.uMax p.eta1 j hj.le l)
            (fun j hj l => hLineAll n hnL hn j hj l) k pref hNotCore,
          not_ruleGloTargetLeOne_of_le_one _ (fun j hj l => hTgtLe1 j hj.le l) k pref⟩

end NoThreeInLine.Closure
