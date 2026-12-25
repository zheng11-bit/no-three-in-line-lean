import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloRSTailCommon

/-!
# Concrete `I_glo` Triple-Residual Tail Setup & Sub-Tails 1–3 (`ConcreteGloRSTailSetup`)

Provides the shared asymptotic calibration, per-step good-state + `cellAffected` Chernoff extraction,
and complete first-failure tail discharges for the first 3 sub-rules of `ruleGloEgloRSWithOsc`
(`ruleExtBand1LiveOpen`, `ruleExtBand2CornerGrazingLive`, `ruleGloOscWeight`) at
`certScheduleBaseActual` (`uMax = 165000`, `RB2 = ⌊n^{eta1}⌋`) with **ZERO `sorry`, ZERO
`native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Depth-1 `E_stk` Bundle & Oscillation Extraction (`EgloRSDepth1StkBound`, `eglo_osc_bounds_of_not_ruleGloOscWeight`)**;
2. **Asymptotic Tail Helpers (`exists_N_exp_neg_rpow_poly_le`, `tendsto_poly_mul_exp_neg_rpow_zero`,
   `tendsto_poly_mul_exp_neg_sq_log_zero`, `exists_N_egloRS_base_calibrations`)**;
3. **Shared Per-Step Good-State & `cellAffected` Bad-Step Extraction (`egloRS_state_good_of_lt_stop`)**;
4. **Discharged Sub-Tails 1–3**:
   - `concretePaperSpecFull_band1LiveOpen_tail_discharged` (`egloRSBand1LiveTailBound → 0`),
   - `concretePaperSpecFull_band2CornerGrazingLive_tail_discharged` (`egloRSBand2GrazLiveTailBound → 0`),
   - `concretePaperSpecFull_oscWeight_tail_discharged` (`egloRSOscWeightTailBound → 0`).
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Depth-1 `E_stk` Hypothesis Bundle & Weighted-Oscillation Extraction -/

/-- Unified depth-1 `E_stk` tracking bundle at `p := certScheduleBaseActual` (consumed by
    `ConcreteGloRSTailSetup` and `ConcreteGloRSTail`, and discharged by `ConcreteStkFinalDischarge`):
    combines pointwise Band-3 deviation `δ_Y(j) = C_stk (ln n)^A_stk (ln n / n) e(j)` with all 6
    depth-1 Band-3 pair-count tracking bounds (`hStk3, hStk2, hStk2Res, hStkS3, hStkS2, hStkS2Res`)
    at relative scale `ε(j) = C_stk (ln n)^A_stk e(j)`. -/
structure EgloRSDepth1StkBound {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 D₀ : ℕ)
    (C_stk : ℝ) (A_stk : ℕ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))) : Prop where
  hB3Pt : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))) (ω), j < prefixStop rStop ω →
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    ∀ u ∈ st.openSet,
      |band3DelProb spec j st u -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ))| ≤
        C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j
  hStk3 : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))) (ω), j < prefixStop rStop ω →
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let ε_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j
    ∀ c₁ c₂ : PaperRefinedCell p.R0,
      c₁ ∈ paperRefinedCellFinset p.R0 M_dir → c₂ ∈ paperRefinedCellFinset p.R0 M_dir →
      paperRefinedCellIsLive p.R0 c₁ → paperRefinedCellIsLive p.R0 c₂ →
      j ≤ paperRefinedCellExitTick n p.R0 c₁ → j ≤ paperRefinedCellExitTick n p.R0 c₂ →
      ∀ v ∈ st.openSet, ∀ σ₁ σ₂ : Band1StateSig p.R0,
        |(band3CollinearPairs RB2 v
            (stateLabeledOpenSet st (paperRefinedCellPts hn p.R0 M_dir c₁) σ₁)
            (stateLabeledOpenSet st (paperRefinedCellPts hn p.R0 M_dir c₂) σ₂) : ℝ) -
          (band3CollinearPairs RB2 v
            (paperRefinedCellPts hn p.R0 M_dir c₁)
            (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) *
            (band1SigProbStep M_dir n j c₁ σ₁ *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₁) *
            (band1SigProbStep M_dir n j c₂ σ₂ *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂)| ≤
        ε_j * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₁ *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂
  hStk2 : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))) (ω), j < prefixStop rStop ω →
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let ε_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j
    ∀ c₁ : PaperRefinedCell p.R0, ∀ B₃ : MicroSubCell p.R0 m,
      c₁ ∈ paperRefinedCellFinset p.R0 M_dir → B₃.cell ∈ paperRefinedCellFinset p.R0 M_dir →
      paperRefinedCellIsLive p.R0 c₁ → paperRefinedCellIsLive p.R0 B₃.cell →
      j ≤ paperRefinedCellExitTick n p.R0 c₁ → j ≤ paperRefinedCellExitTick n p.R0 B₃.cell →
      ∀ w ∈ st.openSet, ∀ σ₁ σ₃ : Band1StateSig p.R0,
        |(band3CollinearPairs RB2 w
            (stateLabeledOpenSet st (paperRefinedCellPts hn p.R0 M_dir c₁) σ₁)
            (stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃) σ₃) : ℝ) -
          (band3CollinearPairs RB2 w
            (paperRefinedCellPts hn p.R0 M_dir c₁)
            (microSubCellPts hn p.R0 M_dir hm B₃) : ℝ) *
            (band1SigProbStep M_dir n j c₁ σ₁ *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₁) *
            (band1SigProbStep M_dir n j B₃.cell σ₃ *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j B₃.cell)| ≤
        ε_j * ((band3CollinearPairs RB2 w
            (paperRefinedCellPts hn p.R0 M_dir c₁)
            (microSubCellPts hn p.R0 M_dir hm B₃) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₁ *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j B₃.cell
  hStk2Res : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))) (ω), j < prefixStop rStop ω →
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let ε_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j
    ∀ c₁ : PaperRefinedCell p.R0, ∀ B₃ : MicroSubCell p.R0 m,
      c₁ ∈ paperRefinedCellFinset p.R0 M_dir → B₃.cell ∈ paperRefinedCellFinset p.R0 M_dir →
      paperRefinedCellIsLive p.R0 c₁ → paperRefinedCellIsLive p.R0 B₃.cell →
      j ≤ paperRefinedCellExitTick n p.R0 c₁ → j ≤ paperRefinedCellExitTick n p.R0 B₃.cell →
      ∀ w ∈ st.openSet, ∀ σ₁ σ₃ : Band1StateSig p.R0, ∀ r : Fin D₀ × Fin D₀,
        |(band3CollinearPairs RB2 w
            (stateLabeledOpenSet st (paperRefinedCellPts hn p.R0 M_dir c₁) σ₁)
            (residueSubFinset D₀ (stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃) σ₃) r) : ℝ) -
          (band3CollinearPairs RB2 w
            (paperRefinedCellPts hn p.R0 M_dir c₁)
            (residueSubFinset D₀ (microSubCellPts hn p.R0 M_dir hm B₃) r) : ℝ) *
            (band1SigProbStep M_dir n j c₁ σ₁ *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₁) *
            (band1SigProbStep M_dir n j B₃.cell σ₃ *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j B₃.cell)| ≤
        ε_j * ((band3CollinearPairs RB2 w
            (paperRefinedCellPts hn p.R0 M_dir c₁)
            (residueSubFinset D₀ (microSubCellPts hn p.R0 M_dir hm B₃) r) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₁ *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j B₃.cell
  hStkS3 : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))) (ω), j < prefixStop rStop ω →
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let ε_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j
    ∀ c₁ c₂ : PaperRefinedCell p.R0,
      c₁ ∈ paperRefinedCellFinset p.R0 M_dir → c₂ ∈ paperRefinedCellFinset p.R0 M_dir →
      paperRefinedCellIsLive p.R0 c₂ → j ≤ paperRefinedCellExitTick n p.R0 c₂ →
      ∀ v ∈ st.openSet, ∀ σ₂ : Band1StateSig p.R0,
        |(band3CollinearPairs RB2 v
            (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁)
            (stateLabeledOpenSet st (paperRefinedCellPts hn p.R0 M_dir c₂) σ₂) : ℝ) -
          (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
          (band3CollinearPairs RB2 v
            (paperRefinedCellPts hn p.R0 M_dir c₁)
            (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) *
            (band1SigProbStep M_dir n j c₂ σ₂ *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂)| ≤
        ε_j * ((n : ℝ) * Real.log (n : ℝ)) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂
  hStkS2 : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))) (ω), j < prefixStop rStop ω →
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let ε_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j
    ∀ c₁ : PaperRefinedCell p.R0, ∀ B₃ : MicroSubCell p.R0 m,
      c₁ ∈ paperRefinedCellFinset p.R0 M_dir → B₃.cell ∈ paperRefinedCellFinset p.R0 M_dir →
      paperRefinedCellIsLive p.R0 B₃.cell → j ≤ paperRefinedCellExitTick n p.R0 B₃.cell →
      ∀ w ∈ st.openSet, ∀ σ₃ : Band1StateSig p.R0,
        |(band3CollinearPairs RB2 w
            (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁)
            (stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃) σ₃) : ℝ) -
          (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
          (band3CollinearPairs RB2 w
            (paperRefinedCellPts hn p.R0 M_dir c₁)
            (microSubCellPts hn p.R0 M_dir hm B₃) : ℝ) *
            (band1SigProbStep M_dir n j B₃.cell σ₃ *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j B₃.cell)| ≤
        ε_j * (((band3CollinearPairs RB2 w
            (paperRefinedCellPts hn p.R0 M_dir c₁)
            (microSubCellPts hn p.R0 M_dir hm B₃) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ)) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j B₃.cell
  hStkS2Res : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))) (ω), j < prefixStop rStop ω →
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let ε_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j
    ∀ c₁ : PaperRefinedCell p.R0, ∀ B₃ : MicroSubCell p.R0 m,
      c₁ ∈ paperRefinedCellFinset p.R0 M_dir → B₃.cell ∈ paperRefinedCellFinset p.R0 M_dir →
      paperRefinedCellIsLive p.R0 B₃.cell → j ≤ paperRefinedCellExitTick n p.R0 B₃.cell →
      ∀ w ∈ st.openSet, ∀ σ₃ : Band1StateSig p.R0, ∀ r : Fin D₀ × Fin D₀,
        |(band3CollinearPairs RB2 w
            (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁)
            (residueSubFinset D₀ (stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B₃) σ₃) r) : ℝ) -
          (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
          (band3CollinearPairs RB2 w
            (paperRefinedCellPts hn p.R0 M_dir c₁)
            (residueSubFinset D₀ (microSubCellPts hn p.R0 M_dir hm B₃) r) : ℝ) *
            (band1SigProbStep M_dir n j B₃.cell σ₃ *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j B₃.cell)| ≤
        ε_j * (((band3CollinearPairs RB2 w
            (paperRefinedCellPts hn p.R0 M_dir c₁)
            (residueSubFinset D₀ (microSubCellPts hn p.R0 M_dir hm B₃) r) : ℝ) +
            egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ)) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j B₃.cell

/-- Open-set partition identity over micro-subcells of a refined cell `c`. -/
lemma sum_open_microSubCellPts_eq_cell {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (O : Finset (Fin n × Fin n)) (c : PaperRefinedCell R0) (f : (Fin n × Fin n) → ℝ) :
    (∑ ij : Fin m × Fin m, ∑ u ∈ O ∩ microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩, f u) =
      ∑ u ∈ O ∩ paperRefinedCellPts hn R0 M_dir c, f u := by
  have h1 : ∀ ij : Fin m × Fin m,
      (∑ u ∈ O ∩ microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩, f u) =
      ∑ u ∈ microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩, if u ∈ O then f u else 0 := fun ij => by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u; simp [Finset.mem_inter, and_comm]
  have h2 : (∑ u ∈ O ∩ paperRefinedCellPts hn R0 M_dir c, f u) =
      ∑ u ∈ paperRefinedCellPts hn R0 M_dir c, if u ∈ O then f u else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u; simp [Finset.mem_inter, and_comm]
  simp_rw [h1, h2]
  exact sum_microSubCellPts_eq_cell hn R0 M_dir hm c (fun u => if u ∈ O then f u else 0)

/-- Extracts all 6 open-set weighted oscillation bounds (`hOsc2, hOsc1, hOsc2Hat, hOscSin2, hOsc1Hat, hOscSin1`)
    at `osc_W = 3 * n^(-0.065 * p.eta1)` directly from `¬ ruleGloOscWeight`! -/
lemma eglo_osc_bounds_of_not_ruleGloOscWeight (p : ScheduleBase) {n : ℕ} (hn : 0 < n)
    (M_dir RB2 D₀ : ℕ) (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotOsc : ¬ ruleGloOscWeight p hn M_dir RB2 D₀ k pref)
    (c₁ c₂ : PaperRefinedCell p.R0)
    (hc₁ : c₁ ∈ paperRefinedCellFinset p.R0 M_dir)
    (hc₂ : c₂ ∈ paperRefinedCellFinset p.R0 M_dir)
    (B₃ : MicroSubCell p.R0 (egloMicroGridM p n))
    (hB₃ : B₃.cell ∈ paperRefinedCellFinset p.R0 M_dir) :
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let st := pref (Fin.last k.1)
    let osc_W : ℝ := 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))
    let qSl := fun c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c
    (paperRefinedCellIsLive p.R0 c₂ → k.1 ≤ paperRefinedCellExitTick n p.R0 c₂ →
      (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
        |(band3CollinearPairs RB2 w (paperRefinedCellPts hn p.R0 M_dir c₁)
            (microSubCellPts hn p.R0 M_dir hm B₃) : ℝ) -
          egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤
        osc_W * egloRScale n m * qSl c₂ ∧
      ∀ (a : NonTrivCharIdx D₀) (isIm : Bool),
        (∑ ij : Fin m × Fin m, ∑ w ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
          |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
              band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) {w} false) -
            egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤
          osc_W * egloRScale n m * qSl c₂ ∧
        (∑ w ∈ st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂,
          |∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
            band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) {w} false|) ≤
          osc_W * egloRScale n m * qSl c₂) ∧
    (paperRefinedCellIsLive p.R0 c₁ → k.1 ≤ paperRefinedCellExitTick n p.R0 c₁ →
      (∑ ij : Fin m × Fin m, ∑ q ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
        |(band3CollinearPairs RB2 q (microSubCellPts hn p.R0 M_dir hm B₃)
            (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) -
          egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤
        osc_W * egloRScale n m * qSl c₁ ∧
      ∀ (a : NonTrivCharIdx D₀) (isIm : Bool),
        (∑ ij : Fin m × Fin m, ∑ q ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
          |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
              band3CollinearPairsCos D₀ a RB2 v {q} (paperRefinedCellPts hn p.R0 M_dir c₂) true) -
            egloT1Hat hn p.R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤
          osc_W * egloRScale n m * qSl c₁ ∧
        (∑ q ∈ st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁,
          |∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
            band3CollinearPairsSin D₀ a RB2 v {q} (paperRefinedCellPts hn p.R0 M_dir c₂) true|) ≤
          osc_W * egloRScale n m * qSl c₁) := by
  intro m hm st osc_W qSl
  let c1I : RefinedCellIdx p.R0 M_dir := ⟨c₁, hc₁⟩
  let c2I : RefinedCellIdx p.R0 M_dir := ⟨c₂, hc₂⟩
  let b3I : MicroSubCellIdx p.R0 M_dir m := (⟨B₃.cell, hB₃⟩, B₃.ix, B₃.iy)
  have hB3Eq : b3I.toMicro = B₃ := by cases B₃; rfl
  have hNotIdx : ∀ idx : EgloOscWtIdx p.R0 M_dir m D₀,
      paperRefinedCellIsLive p.R0 (egloOscWeightCell idx).1 →
      k.1 ≤ paperRefinedCellExitTick n p.R0 (egloOscWeightCell idx).1 →
      egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx st ≤
        osc_W * egloRScale n m * qSl (egloOscWeightCell idx).1 := fun idx hL hE => by
    have hLe : egloOscWeightSum hn hm (RB2 := RB2) (D₀ := D₀) idx st ≤
        qSl (egloOscWeightCell idx).1 * (osc_W * egloRScale n m) :=
      not_lt.mp fun hGt => hNotOsc ⟨idx, hL, hE, hGt⟩
    linarith only [hLe]
  constructor
  · intro hc2L hc2E
    refine ⟨?_, fun a _isIm => ⟨?_, ?_⟩⟩
    · have hB := hNotIdx (Sum.inl (c1I, c2I, b3I)) hc2L hc2E
      dsimp only [egloOscWeightSum, egloOscWeightCell] at hB
      rw [← sum_open_microSubCellPts_eq_cell hn p.R0 M_dir hm st.openSet c₂] at hB
      have hCongr : ∀ ij : Fin m × Fin m, ∀ w ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
          egloOscWeightFn hn hm (RB2 := RB2) (D₀ := D₀) (Sum.inl (c1I, c2I, b3I)) w =
          |(band3CollinearPairs RB2 w (paperRefinedCellPts hn p.R0 M_dir c₁)
              (microSubCellPts hn p.R0 M_dir hm B₃) : ℝ) -
            egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| := fun ij w hw => by
        dsimp only [egloOscWeightFn, c1I, c2I]
        have hSq := (mem_microSubCellPts_iff hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ w).mp (Finset.mem_inter.mp hw).2
        rw [hSq.2, hB3Eq, ← sum_band3CollinearPairs_singleton_right_eq]
      rw [Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl (hCongr ij)] at hB
      exact hB
    · have hB := hNotIdx (Sum.inr (Sum.inr (Sum.inl (c1I, c2I, b3I, a)))) hc2L hc2E
      dsimp only [egloOscWeightSum, egloOscWeightCell] at hB
      rw [← sum_open_microSubCellPts_eq_cell hn p.R0 M_dir hm st.openSet c₂] at hB
      have hCongr : ∀ ij : Fin m × Fin m, ∀ w ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
          egloOscWeightFn hn hm (RB2 := RB2) (D₀ := D₀) (Sum.inr (Sum.inr (Sum.inl (c1I, c2I, b3I, a)))) w =
          |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
              band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) {w} false) -
            egloT2Hat hn p.R0 M_dir RB2 D₀ hm a _isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| := fun ij w hw => by
        dsimp only [egloOscWeightFn, c1I, c2I]
        have hSq := (mem_microSubCellPts_iff hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ w).mp (Finset.mem_inter.mp hw).2
        rw [hSq.2, hB3Eq]; rfl
      rw [Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl (hCongr ij)] at hB
      exact hB
    · have hB := hNotIdx (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c1I, c2I, b3I, a)))))) hc2L hc2E
      dsimp only [egloOscWeightSum, egloOscWeightCell, egloOscWeightFn, c1I, c2I] at hB
      rwa [hB3Eq] at hB
  · intro hc1L hc1E
    refine ⟨?_, fun a _isIm => ⟨?_, ?_⟩⟩
    · have hB := hNotIdx (Sum.inr (Sum.inl (c1I, c2I, b3I))) hc1L hc1E
      dsimp only [egloOscWeightSum, egloOscWeightCell] at hB
      rw [← sum_open_microSubCellPts_eq_cell hn p.R0 M_dir hm st.openSet c₁] at hB
      have hCongr : ∀ ij : Fin m × Fin m, ∀ q ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
          egloOscWeightFn hn hm (RB2 := RB2) (D₀ := D₀) (Sum.inr (Sum.inl (c1I, c2I, b3I))) q =
          |(band3CollinearPairs RB2 q (microSubCellPts hn p.R0 M_dir hm B₃)
              (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) -
            egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| := fun ij q hq => by
        dsimp only [egloOscWeightFn, c1I, c2I]
        have hSq := (mem_microSubCellPts_iff hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩ q).mp (Finset.mem_inter.mp hq).2
        rw [hSq.2, hB3Eq, ← sum_band3CollinearPairs_singleton_left_eq]
      rw [Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl (hCongr ij)] at hB
      exact hB
    · have hB := hNotIdx (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c1I, c2I, b3I, a))))) hc1L hc1E
      dsimp only [egloOscWeightSum, egloOscWeightCell] at hB
      rw [← sum_open_microSubCellPts_eq_cell hn p.R0 M_dir hm st.openSet c₁] at hB
      have hCongr : ∀ ij : Fin m × Fin m, ∀ q ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
          egloOscWeightFn hn hm (RB2 := RB2) (D₀ := D₀) (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c1I, c2I, b3I, a))))) q =
          |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
              band3CollinearPairsCos D₀ a RB2 v {q} (paperRefinedCellPts hn p.R0 M_dir c₂) true) -
            egloT1Hat hn p.R0 M_dir RB2 D₀ hm a _isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| := fun ij q hq => by
        dsimp only [egloOscWeightFn, c1I, c2I]
        have hSq := (mem_microSubCellPts_iff hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩ q).mp (Finset.mem_inter.mp hq).2
        rw [hSq.2, hB3Eq]; rfl
      rw [Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl (hCongr ij)] at hB
      exact hB
    · have hB := hNotIdx (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c1I, c2I, b3I, a)))))) hc1L hc1E
      dsimp only [egloOscWeightSum, egloOscWeightCell, egloOscWeightFn, c1I, c2I] at hB
      rwa [hB3Eq] at hB

/-! ### 2. Elementary Super-Polynomial Decay & Cardinality Helpers -/

lemma card_egloOscWtIdx_le (R0 M_dir m D₀ : ℕ) :
    (Fintype.card (EgloOscWtIdx R0 M_dir m D₀) : ℝ) ≤
      (2 + 4 * ((D₀ : ℝ) ^ 2)) * (((paperRefinedCellFinset R0 M_dir).card : ℝ) ^ 3) * ((m : ℝ) ^ 2) := by
  have hChar : (Fintype.card (NonTrivCharIdx D₀) : ℝ) ≤ (D₀ : ℝ) ^ 2 := by
    have hNat : Fintype.card (NonTrivCharIdx D₀) ≤ D₀ * D₀ := by
      unfold NonTrivCharIdx
      rw [Fintype.card_coe]
      unfold nonTrivCharFinset
      calc ((Finset.range D₀ ×ˢ Finset.range D₀).filter _).card
          ≤ (Finset.range D₀ ×ˢ Finset.range D₀).card := Finset.card_filter_le _ _
        _ = D₀ * D₀ := by rw [Finset.card_product, Finset.card_range]
    have hR : (Fintype.card (NonTrivCharIdx D₀) : ℝ) ≤ ((D₀ * D₀ : ℕ) : ℝ) := by exact_mod_cast hNat
    simpa [Nat.cast_mul, sq] using hR
  have hRef : Fintype.card (RefinedCellIdx R0 M_dir) = (paperRefinedCellFinset R0 M_dir).card :=
    Fintype.card_coe _
  have hMic : Fintype.card (MicroSubCellIdx R0 M_dir m) = (paperRefinedCellFinset R0 M_dir).card * (m * m) := by
    simp only [Fintype.card_prod, Fintype.card_fin, hRef]
  simp only [EgloOscWtIdx, Fintype.card_sum, Fintype.card_prod, hRef, hMic, Nat.cast_add, Nat.cast_mul]
  set K : ℝ := ((paperRefinedCellFinset R0 M_dir).card : ℝ)
  set C : ℝ := (Fintype.card (NonTrivCharIdx D₀) : ℝ)
  have hNN : 0 ≤ K ^ 3 * (m : ℝ) ^ 2 := by positivity
  have hEqL : K * (K * (K * ((m : ℝ) * (m : ℝ)))) +
      (K * (K * (K * ((m : ℝ) * (m : ℝ)))) +
       (K * (K * (K * ((m : ℝ) * (m : ℝ)) * C)) +
        (K * (K * (K * ((m : ℝ) * (m : ℝ)) * C)) +
         (K * (K * (K * ((m : ℝ) * (m : ℝ)) * C)) +
          K * (K * (K * ((m : ℝ) * (m : ℝ)) * C)))))) =
      (2 + 4 * C) * (K ^ 3 * (m : ℝ) ^ 2) := by ring
  rw [hEqL]
  have h1 := mul_le_mul_of_nonneg_right (show 2 + 4 * C ≤ 2 + 4 * (D₀ : ℝ) ^ 2 by linarith) hNN
  linarith [show (2 + 4 * (D₀ : ℝ) ^ 2) * (K ^ 3 * (m : ℝ) ^ 2) =
              (2 + 4 * (D₀ : ℝ) ^ 2) * K ^ 3 * (m : ℝ) ^ 2 by ring]

lemma card_egloTripIdx_le (R0 M_dir m : ℕ) :
    (Fintype.card (EgloTripIdx R0 M_dir m) : ℝ) ≤
      (((paperRefinedCellFinset R0 M_dir).card : ℝ) ^ 3) * ((m : ℝ) ^ 2) := by
  have hRef : Fintype.card { c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir } =
      (paperRefinedCellFinset R0 M_dir).card := Fintype.card_coe _
  have hLive : Fintype.card (LiveMicroCellIdx R0 M_dir m) ≤
      (paperRefinedCellFinset R0 M_dir).card * (m ^ 2) := by
    unfold LiveMicroCellIdx
    rw [Fintype.card_coe]
    unfold liveMicroCellFinset
    exact le_trans (Finset.card_filter_le _ _) (le_of_eq (card_microSubCellFinset R0 M_dir m))
  simp only [EgloTripIdx, Fintype.card_prod, hRef, Nat.cast_mul]
  have hL : (Fintype.card (LiveMicroCellIdx R0 M_dir m) : ℝ) ≤
      ((paperRefinedCellFinset R0 M_dir).card : ℝ) * ((m : ℝ) ^ 2) := by
    have hR : (Fintype.card (LiveMicroCellIdx R0 M_dir m) : ℝ) ≤
        (((paperRefinedCellFinset R0 M_dir).card * (m ^ 2) : ℕ) : ℝ) := by exact_mod_cast hLive
    simpa only [Nat.cast_mul, Nat.cast_pow] using hR
  calc ((paperRefinedCellFinset R0 M_dir).card : ℝ) *
        (((paperRefinedCellFinset R0 M_dir).card : ℝ) *
          (Fintype.card (LiveMicroCellIdx R0 M_dir m) : ℝ))
      ≤ ((paperRefinedCellFinset R0 M_dir).card : ℝ) *
        (((paperRefinedCellFinset R0 M_dir).card : ℝ) *
          (((paperRefinedCellFinset R0 M_dir).card : ℝ) * ((m : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = (((paperRefinedCellFinset R0 M_dir).card : ℝ) ^ 3) * ((m : ℝ) ^ 2) := by ring

lemma card_egloTripCharIdx_le (R0 M_dir D₀ m : ℕ) :
    (Fintype.card (EgloTripCharIdx R0 M_dir D₀ m) : ℝ) ≤
      2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset R0 M_dir).card : ℝ) ^ 3) * ((m : ℝ) ^ 2) := by
  have hChar : (Fintype.card (NonTrivCharIdx D₀) : ℝ) ≤ (D₀ : ℝ) ^ 2 := by
    have hNat : Fintype.card (NonTrivCharIdx D₀) ≤ D₀ * D₀ := by
      unfold NonTrivCharIdx
      rw [Fintype.card_coe]
      unfold nonTrivCharFinset
      calc ((Finset.range D₀ ×ˢ Finset.range D₀).filter _).card
          ≤ (Finset.range D₀ ×ˢ Finset.range D₀).card := Finset.card_filter_le _ _
        _ = D₀ * D₀ := by rw [Finset.card_product, Finset.card_range]
    have hR : (Fintype.card (NonTrivCharIdx D₀) : ℝ) ≤ ((D₀ * D₀ : ℕ) : ℝ) := by exact_mod_cast hNat
    simpa [Nat.cast_mul, sq] using hR
  have hCardEq : (Fintype.card (EgloTripCharIdx R0 M_dir D₀ m) : ℝ) =
      (Fintype.card (EgloTripIdx R0 M_dir m) : ℝ) * ((Fintype.card (NonTrivCharIdx D₀) : ℝ) * 2) := by
    have hN : Fintype.card (EgloTripCharIdx R0 M_dir D₀ m) =
        Fintype.card (EgloTripIdx R0 M_dir m) * (Fintype.card (NonTrivCharIdx D₀) * 2) := by
      change Fintype.card (EgloTripIdx R0 M_dir m × (NonTrivCharIdx D₀ × Bool)) = _
      rw [Fintype.card_prod (EgloTripIdx R0 M_dir m) (NonTrivCharIdx D₀ × Bool),
          Fintype.card_prod (NonTrivCharIdx D₀) Bool, Fintype.card_bool]
    exact_mod_cast hN
  rw [hCardEq]
  have hT := card_egloTripIdx_le R0 M_dir m
  have h1 := mul_le_mul hT (mul_le_mul_of_nonneg_right hChar (by norm_num : (0 : ℝ) ≤ 2))
    (by positivity) (by positivity)
  linarith [show (((paperRefinedCellFinset R0 M_dir).card : ℝ) ^ 3) * ((m : ℝ) ^ 2) * (((D₀ : ℝ) ^ 2) * 2) =
              2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset R0 M_dir).card : ℝ) ^ 3) * ((m : ℝ) ^ 2) by ring]

/-- For every `A : ℕ` and `δ > 0`, `C * n^A * exp(-n^δ) → 0`. -/
lemma tendsto_poly_mul_exp_neg_rpow_zero (C : ℝ) (A : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => C * ((n : ℝ) ^ A) * Real.exp (-((n : ℝ) ^ δ))) atTop (nhds 0) := by
  let M : ℕ := Nat.ceil (((A : ℝ) + 1) / δ) + 1
  have hMδ : (A : ℝ) + 1 ≤ (M : ℝ) * δ := by
    have h1 : ((A : ℝ) + 1) / δ ≤ (M : ℝ) := by
      dsimp only [M]; push_cast; linarith [Nat.le_ceil (((A : ℝ) + 1) / δ)]
    exact (div_le_iff₀ hδ).mp h1
  let K : ℝ := |C| * (Nat.factorial M : ℝ)
  have hDom : Tendsto (fun n : ℕ => K / (n : ℝ)) atTop (nhds 0) := by
    have hInv : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero, div_eq_mul_inv] using (tendsto_const_nhds (x := K)).mul hInv
  refine squeeze_zero_norm' (a := fun n : ℕ => K / (n : ℝ)) ?_ hDom
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hxNN : 0 ≤ (n : ℝ) ^ δ := Real.rpow_nonneg hnPos.le δ
  have hExpGe : ((n : ℝ) ^ δ) ^ M / (Nat.factorial M : ℝ) ≤ Real.exp ((n : ℝ) ^ δ) :=
    Real.pow_div_factorial_le_exp ((n : ℝ) ^ δ) hxNN M
  have hExpPos : 0 < Real.exp ((n : ℝ) ^ δ) := Real.exp_pos _
  have hPowGe : (n : ℝ) ^ ((A : ℝ) + 1) ≤ ((n : ℝ) ^ δ) ^ M := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ δ) M, ← Real.rpow_mul hnPos.le, mul_comm δ (M : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hnGe1 hMδ
  have hPowEq : (n : ℝ) ^ ((A : ℝ) + 1) = ((n : ℝ) ^ A) * (n : ℝ) := by
    rw [Real.rpow_add hnPos, Real.rpow_natCast, Real.rpow_one]
  have hExpInv : Real.exp (-((n : ℝ) ^ δ)) ≤ (Nat.factorial M : ℝ) / (((n : ℝ) ^ A) * (n : ℝ)) := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hExpPos (by positivity)]
    have hFactPos : (0 : ℝ) < (Nat.factorial M : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
    have h1 := (div_le_iff₀ hFactPos).mp hExpGe
    rw [hPowEq] at hPowGe
    nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hnPos.le A),
      abs_of_pos (Real.exp_pos _)]
  calc |C| * ((n : ℝ) ^ A) * Real.exp (-((n : ℝ) ^ δ))
      ≤ |C| * ((n : ℝ) ^ A) * ((Nat.factorial M : ℝ) / (((n : ℝ) ^ A) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hExpInv (by positivity)
    _ = K / (n : ℝ) := by dsimp only [K]; field_simp [hnPos.ne']

/-- For every `C : ℝ`, `A : ℕ`, `C * n^A * exp(-(ln n)^2) → 0` (and is `≤ 1` for all large `n`). -/
lemma tendsto_poly_mul_exp_neg_sq_log_zero (C : ℝ) (A : ℕ) :
    Tendsto (fun n : ℕ => C * ((n : ℝ) ^ A) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) atTop (nhds 0) := by
  let N0 : ℕ := max 3 (Nat.ceil (Real.exp ((A : ℝ) + 1)) + 1)
  have hDom : Tendsto (fun n : ℕ => |C| / (n : ℝ)) atTop (nhds 0) := by
    have hInv : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero, div_eq_mul_inv] using (tendsto_const_nhds (x := |C|)).mul hInv
  refine squeeze_zero_norm' (a := fun n : ℕ => |C| / (n : ℝ)) ?_ hDom
  filter_upwards [Filter.eventually_ge_atTop N0] with n hnGe
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hnGe
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hLogGe : (A : ℝ) + 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnPos]
    have h1 : Nat.ceil (Real.exp ((A : ℝ) + 1)) ≤ n := by
      have := le_trans (le_max_right _ _) hnGe; omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) A]
  have hExpLe : Real.exp (-((Real.log (n : ℝ)) ^ 2)) ≤ 1 / (((n : ℝ) ^ A) * (n : ℝ)) := by
    have hSq : ((A : ℝ) + 1) * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hLogGe hLogPos.le
    have h1 : Real.exp (-((Real.log (n : ℝ)) ^ 2)) ≤ Real.exp (-(((A : ℝ) + 1) * Real.log (n : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hEq : Real.exp (-(((A : ℝ) + 1) * Real.log (n : ℝ))) = 1 / (((n : ℝ) ^ A) * (n : ℝ)) := by
      rw [Real.exp_neg, mul_comm ((A : ℝ) + 1) (Real.log (n : ℝ)), ← Real.rpow_def_of_pos hnPos,
          Real.rpow_add hnPos, Real.rpow_natCast, Real.rpow_one, one_div]
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hnPos.le A),
      abs_of_pos (Real.exp_pos _)]
  calc |C| * ((n : ℝ) ^ A) * Real.exp (-((Real.log (n : ℝ)) ^ 2))
      ≤ |C| * ((n : ℝ) ^ A) * (1 / (((n : ℝ) ^ A) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hExpLe (by positivity)
    _ = |C| / (n : ℝ) := by field_simp [hnPos.ne']

/-- Explicit threshold `N0` where `C * n^A * exp(-(ln n)^2) ≤ 1` for all `n ≥ N0`! -/
lemma exists_N_poly_mul_exp_neg_sq_log_le_one (C : ℝ) (A : ℕ) :
    ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ n ≥ N0,
      C * ((n : ℝ) ^ A) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) ≤ 1 := by
  have hT := tendsto_poly_mul_exp_neg_sq_log_zero C A
  have hEv := hT.eventually (Iio_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hEv
  rcases hEv with ⟨N1, hN1⟩
  exact ⟨max 3 N1, le_max_left _ _, fun n hn => (hN1 n (le_trans (le_max_right _ _) hn)).le⟩

/-- Explicit threshold `N0` where `C * n^A * (1/4)^(extMomentOrder n) → 0`! -/
lemma tendsto_poly_mul_quarter_extMomentOrder_zero (C : ℝ) (A : ℕ) :
    Tendsto (fun n : ℕ => C * ((n : ℝ) ^ A) * ((1 / 4 : ℝ) ^ extMomentOrder n)) atTop (nhds 0) := by
  have hDom := tendsto_poly_mul_exp_neg_sq_log_zero |C| A
  refine squeeze_zero_norm' (a := fun n : ℕ => |C| * ((n : ℝ) ^ A) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) ?_ hDom
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn3
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hQLe : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
  have hPow : (1 / 4 : ℝ) ^ extMomentOrder n ≤ Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
    calc (1 / 4 : ℝ) ^ extMomentOrder n
        ≤ (Real.exp (-1)) ^ extMomentOrder n := pow_le_pow_left₀ (by norm_num) hQLe _
      _ = Real.exp (-(extMomentOrder n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-((Real.log (n : ℝ)) ^ 2)) := Real.exp_le_exp.mpr (by linarith [extMomentOrder_ge_sq_log (n := n)])
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hnPos.le A),
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) _)]
  exact mul_le_mul_of_nonneg_left hPow (by positivity)

/-! ### 3. Shared Base Calibration & Per-Step Good-State + `cellAffected` Extraction -/

lemma certGloCoreRelTol_nonneg : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_pos.le

lemma certScheduleBaseActual_eta1_le_small :
    certScheduleBaseActual.eta1 ≤ 1 / (10 ^ 14 : ℝ) ∧
    certScheduleBaseActual.eta1 ≤ (1 / 1000 : ℝ) * certEps0 := by
  let p := certScheduleBaseActual
  have hMass : (3 / 2 : ℝ) ≤ p.T := by rw [certScheduleBaseActual_T]; unfold certMass; norm_num
  have hC0 : (4950000 : ℝ) ≤ p.C0 := by
    have h1 := p.C0_ge_prod; rw [certScheduleBaseActual_uMax] at h1; nlinarith
  have hC3 : (10 ^ 13 : ℝ) ≤ p.C3 := by
    have h1 := p.C3_ge_prod; rw [certScheduleBaseActual_uMax] at h1; nlinarith
  have hV : (86 : ℝ) ≤ (p.Vmax : ℝ) := by exact_mod_cast p.Vmax_ge_86
  have hEtaMul : p.C3 * (p.Vmax : ℝ) ^ 2 * p.eta1 ≤ 0.01 * p.eps0 := p.C3_mul_Vmax_sq_mul_eta1_le
  rw [certScheduleBaseActual_eps0] at hEtaMul
  have hEpsLe : certEps0 ≤ 1 := by unfold certEps0; norm_num
  have hDenBig : (10 ^ 13 : ℝ) ≤ p.C3 * (p.Vmax : ℝ) ^ 2 := by nlinarith
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have h1 : (10 ^ 13 : ℝ) * p.eta1 ≤ 0.01 * certEps0 := by nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Shared `n`-independent `B_aff` coefficient for `concretePaperSpecFull_cellAffected_bad_prob_live_le`. -/
noncomputable def egloRSBaffConst (R0 M_dir : ℕ) (C0 eta1 : ℝ) : ℝ :=
  2 * (1 + 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * 49 +
    (20 * C0 * eta1 * band2Riccati 0 + 1) +
    7680001 * ((paperRefinedCellFinset R0 M_dir).card : ℝ) +
    98 * (4 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst) + 1) +
    2 * (20 * C0 * 165000 * eta1 + certAlphaDiscDerivMax))

lemma egloRSBaffConst_pos (R0 M_dir : ℕ) {C0 eta1 : ℝ} (hC0 : 0 ≤ C0) (hEta : 0 ≤ eta1) :
    0 < egloRSBaffConst R0 M_dir C0 eta1 := by
  unfold egloRSBaffConst band2Riccati certAlphaDiscDerivMax
  have hR := certBand1RateConst_pos
  positivity

/-- Shared `n`-dependent `B_aff(n) = C_aff * n * (ln n)^2` for `cellAffectedSet` truncation! -/
noncomputable def egloRSBaff (R0 M_dir : ℕ) (C0 eta1 : ℝ) (n : ℕ) : ℝ :=
  egloRSBaffConst R0 M_dir C0 eta1 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2

lemma egloRSBaff_pos (R0 M_dir : ℕ) {C0 eta1 : ℝ} (hC0 : 0 ≤ C0) (hEta : 0 ≤ eta1)
    {n : ℕ} (hn3 : 3 ≤ n) : 0 < egloRSBaff R0 M_dir C0 eta1 n := by
  unfold egloRSBaff
  have hC := egloRSBaffConst_pos R0 M_dir hC0 hEta
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  positivity

/-- Shared `H_sl_max` upper bound on `band2DelProb + band3DelProb`:
    `(20 * C0 * 165000 * eta1 + certAlphaDiscDerivMax + 1) * (ln n / n)`. -/
noncomputable def egloRSHslMax (C0 eta1 : ℝ) (n : ℕ) : ℝ :=
  (20 * C0 * 165000 * eta1 + certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))

/-- Shared `P_thin_max` upper bound on `pThinOfState`:
    `(20 * C0 * 165000 * eta1 + certAlphaDiscDerivMax) * (ln n / n)`. -/
noncomputable def egloRSPthinMax (C0 eta1 : ℝ) (n : ℕ) : ℝ :=
  (20 * C0 * 165000 * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))

/-- Shared `Δ_max` upper bound on `(α_tot(j+1, c) - α_tot(j, c)) * ln n`:
    `(20 * C0 * 165000 * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip) * (ln n / n)`. -/
noncomputable def egloRSDeltaMax (C0 eta1 : ℝ) (n : ℕ) : ℝ :=
  (20 * C0 * 165000 * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip) * (Real.log (n : ℝ) / (n : ℝ))

set_option maxHeartbeats 1200000 in
/-- **MASTER BASE CALIBRATION FOR ALL 7 `ruleGloEgloRSWithOsc` SUB-TAILS**:
    Collects all `n ≥ N_base` deterministic inequalities needed by `egloRS_state_good_of_lt_stop`
    and Sub-tails 1–3 (plus shared bounds reused by Sub-tails 4–7 in `ConcreteGloRSTail.lean`). -/
theorem exists_N_egloRS_base_calibrations
    {M_dir D₀ : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir) (hD₀ : 0 < D₀)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    {N_qSl : ℕ} (hNqSl3 : 3 ≤ N_qSl)
    (hQSlLive : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let p := certScheduleBaseActual
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c)
    (C_stk : ℝ) (hCstk : 0 ≤ C_stk) (A_stk : ℕ) :
    let p := certScheduleBaseActual
    ∃ c_cell : ℝ, ∃ C_area : ℝ, 0 < c_cell ∧ 0 ≤ C_area ∧
    ∃ N_cal : ℕ, 3 ≤ N_cal ∧ ∀ n ≥ N_cal, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let m := egloMicroGridM p n
      let hm : 0 < m := egloMicroGridM_pos p n
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
      let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
      let p_col_max : ℝ := ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) *
          ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
        ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff) *
          ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))
      let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
      let M_cone : ℝ := (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)
      let δ_Y_max : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) *
          ((n : ℝ) ^ (-(p.eta1 / 8)))
      let ε_stk_max : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * ((n : ℝ) ^ (-(p.eta1 / 8)))
      let qSl_min : ℝ := Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))
      -- (1) Basic `n, RB2, m, log n` inequalities:
      (1 ≤ RB2 ∧ p.R0 ≤ RB2 ∧ RB2 ≤ n ∧ (n : ℝ) ^ p.eta1 / 2 ≤ (RB2 : ℝ) ∧ (RB2 : ℝ) ≤ (n : ℝ) ^ p.eta1 ∧
       (2 : ℝ) ≤ Real.log (n : ℝ) ∧ 1 ≤ m ∧ m ≤ n ∧
       (n : ℝ) ^ (p.eta1 / 3) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) ∧
       egloScaleB n m ≤ 4 * ((n : ℝ) ^ 2) ∧
       egloScaleB n m ≤ 2 * (((n / m) ^ 2 : ℕ) : ℝ) ∧
       (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) ∧
       certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2) ∧
      -- (2) Sharp `qSl_min` + active-cell base invariants + area accuracy + Band-1 ODE calibration:
      ((∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
          ∀ k ≤ N, k ≤ paperRefinedCellExitTick n p.R0 c →
            qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c) ∧
       (∀ k < N, ∀ c ∈ spec.A_cur k,
          c_cell * ((n : ℝ) ^ 2) ≤ ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
            ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStepGen (gridTreeGet certStageGrid)
              (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d) ∧
          c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
            concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c ∧
          2 ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c) ∧
       (∀ k < N, ∀ l : PaperBand1LineIdx n p.R0, spec.targetRate k l < 1) ∧
       (∀ k < N, ∀ l : PaperBand1LineIdx n p.R0,
          let st := certStageOfStep n k
          let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
          (∑ c ∈ unifiedStageActiveCells p.R0 M_dir st,
            unifiedStagePCell p.R0 M_dir st c *
              (((paperRefinedCellPts hn p.R0 M_dir c ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
               ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ))) ≤
            (band1BarLambda M_dir st l.dir b + (2 / 1000 : ℝ) * certEpsDir) / (n : ℝ)) ∧
       (∀ k < N, ∀ {d : ℤ × ℤ}, IsPrimitiveVec d → d ≠ (0, 0) → ∀ v : Fin n × Fin n,
          let lamC : PaperRefinedCell p.R0 → ℝ := fun c =>
            (165000 : ℝ) * lambdaLine (Set.indicator (paperRefinedPoly p.R0 M_dir c) (fun _ => (1 : ℝ)))
              d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
          (∀ c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k), 0 ≤ lamC c) ∧
          (∑ c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k), lamC c ≤ (165000 : ℝ) / (rInfVec d : ℝ)) ∧
          (∀ c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k),
            isBand2SubstCell hn p.R0 M_dir (lineThroughPt d v) c →
            unifiedStagePCell p.R0 M_dir (certStageOfStep n k) c *
              (((lineThroughPt d v ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) /
                ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) ≤ lamC c / (n : ℝ))) ∧
       (∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
          (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
          0 < polyArea p.R0 M_dir c ∧
          |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) - 1| ≤
            C_area / (n : ℝ) ∧ C_area / (n : ℝ) ≤ 1 / 2) ∧
       (∀ c ∈ paperRefinedCellFinset p.R0 M_dir, 0 < polyArea p.R0 M_dir c →
          let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
            (microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
          (nonEmptySq.card : ℝ) * egloScaleB n m ≤
            3 * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) ∧
       (∀ k < N, ∀ c : PaperRefinedCell p.R0,
          ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)) ≤
            ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k d.1 (c.band1Band d)) ∧
       (∀ k < N,
          3 * egloCQ p q n * (egloEClock p n k) ^ ((6 : ℝ) / 5) ≤
            certGloCoreRelTol * ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)))) ∧
      -- (3) Band-2 grazing calibration + `hPairCap` + `δ_Y_max` + `ε_stk_max` + `hLowSubLe1` + `Δ_max` + `B_aff` thresholds:
      ((48 / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((9 / 100000 : ℝ) * certEps0) ∧
        16 * (extMomentOrder n : ℝ) / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) ∧
        (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) * (RB2 : ℝ) *
          ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) ≤ 0.40) ∧
       ((N : ℝ) * (((extMomentOrder n : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min)) ≤ 1) ∧
       (2 * (n : ℝ) * δ_Y_max ≤ 1 / 2 ∧ δ_Y_max ≤ Real.log (n : ℝ) / (n : ℝ) ∧
        ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) * ε_stk_max ≤ 1 ∧
        ((Fintype.card (Band1StateSig p.R0) : ℝ)) * ε_stk_max ≤ 1) ∧
       (3 * egloRSDeltaMax p.C0 p.eta1 n ≤ 1 ∧
        egloRSPthinMax p.C0 p.eta1 n ≤ 1 ∧
        16 * (extMomentOrder n : ℝ) / qSl_min ≤ (n : ℝ) ∧
        (RB2 : ℝ) * (16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) +
          (extMomentOrder n : ℝ) / qSl_min)) * (9 * p.C0 * p.eta1 * Real.log (n : ℝ)) ≤ (n : ℝ) * Real.log (n : ℝ) ∧
        ((Fintype.card (PaperBand1DirIdx p.R0) * (n / M_dir + 2) : ℕ) : ℝ) * (certBand1RateConst / (n : ℝ)) ≤
          2 * ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst) ∧
        1 / qSl_min + ((Real.log (n : ℝ)) ^ 2) / qSl_min ≤ (n : ℝ))) ∧
      -- (4) All 7 discrete `L¹` oscillation bounds at `δ_pow = n^(-0.065 * p.eta1)`:
      (∀ (c₁ c₂ : PaperRefinedCell p.R0) (B₃ : MicroSubCell p.R0 m),
        let δ_pow : ℝ := (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)
        (∑ ij : Fin m × Fin m,
          ∑ w ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
            |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) {w} : ℝ)) -
             egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤ δ_pow * egloRScale n m ∧
        (∑ ij : Fin m × Fin m,
          ∑ q0 ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
            |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                (band3CollinearPairs RB2 v {q0} (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ)) -
             egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤ δ_pow * egloRScale n m ∧
        (∀ (a : NonTrivCharIdx D₀) (isIm : Bool),
          (∑ ij : Fin m × Fin m,
            ∑ w ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
              |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                  band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) {w} false) -
               egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃|) ≤ δ_pow * egloRScale n m ∧
          (∑ ij : Fin m × Fin m,
            ∑ q0 ∈ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩,
              |(∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                  band3CollinearPairsCos D₀ a RB2 v {q0} (paperRefinedCellPts hn p.R0 M_dir c₂) true) -
               egloT1Hat hn p.R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃|) ≤ δ_pow * egloRScale n m ∧
          (∑ w ∈ paperRefinedCellPts hn p.R0 M_dir c₂,
            |∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                band3CollinearPairsSin D₀ a RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) {w} false|) ≤
            δ_pow * egloRScale n m ∧
          (∑ q0 ∈ paperRefinedCellPts hn p.R0 M_dir c₁,
            |∑ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
                band3CollinearPairsSin D₀ a RB2 v {q0} (paperRefinedCellPts hn p.R0 M_dir c₂) true|) ≤
            δ_pow * egloRScale n m) ∧
        (∀ v ∈ microSubCellPts hn p.R0 M_dir hm B₃,
          |(band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁)
              (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) -
            egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B₃| ≤
            δ_pow * ((n : ℝ) ^ (2 : ℕ)) * Real.log (n : ℝ))) := by
  intro p
  have hR0Pos : 0 < p.R0 := p.R0_pos
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hEtaSmall := certScheduleBaseActual_eta1_le_small
  have hEtaLeQuarter : p.eta1 ≤ 1 / 4 := le_trans hEtaSmall.1 (by norm_num)
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hTol1 : 0 < 1 - certGloCoreRelTol := by linarith [certGloCoreRelTol_le_quarter]
  -- Pull existing base invariants, area accuracy, and gloCore calibrations:
  obtain ⟨c_cell, hcCellPos, N_base, hNbase3, hBase⟩ :=
    exists_N_band2_base_invariants p.R0 M_dir hR0Pos hM hDiv80k hMSize hC0Pos.le hEtaPos.le hNqSl3
      (fun n hnGe hn c hcLive k hkN hkEx => by
        simpa only [certScheduleBaseActual_uMax] using hQSlLive n hnGe hn c hcLive k hkN hkEx)
  obtain ⟨C_area, hCarea0, N_area, hNarea3, hArea⟩ := exists_N_areaAcc_inv_n (R0 := p.R0) hM
  obtain ⟨N_core, hNcore3, hCore⟩ := exists_N_gloCore_calibration_gen p rfl le_rfl hM hDiv80k hMSize q
  -- RB2 band for `exists_N_eglo_rs_osc_rpow`:
  obtain ⟨N_rb1, hNrb13, hNrb1⟩ := exists_N_const_le_rpow (C := (max (p.R0 : ℝ) 2) + 2) (δ := p.eta1) hEtaPos
  have hRB2Band : ∀ n ≥ N_rb1,
      (n : ℝ) ^ p.eta1 / 2 ≤ ((Nat.floor ((n : ℝ) ^ p.eta1) : ℕ) : ℝ) ∧
      ((Nat.floor ((n : ℝ) ^ p.eta1) : ℕ) : ℝ) ≤ (n : ℝ) ^ p.eta1 := fun n hn => by
    have hGe := hNrb1 n hn
    have hFl : (n : ℝ) ^ p.eta1 - 1 < (Nat.floor ((n : ℝ) ^ p.eta1) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hFlLe : (Nat.floor ((n : ℝ) ^ p.eta1) : ℝ) ≤ (n : ℝ) ^ p.eta1 :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    exact ⟨by linarith [le_max_right (p.R0 : ℝ) 2], hFlLe⟩
  obtain ⟨N_osc, hOscAll⟩ := exists_N_eglo_rs_osc_rpow p hEtaPos hEtaLeQuarter hM hD₀
    (fun n => Nat.floor ((n : ℝ) ^ p.eta1)) N_rb1 hRB2Band
  -- `m = egloMicroGridM p n` thresholds (`m ≥ n^{η/3}`, `m ≤ 2 n^{η/3}`, `m ≤ n / 4`):
  obtain ⟨N_m1, _, hNm1⟩ := exists_N_const_le_rpow (C := (4 : ℝ)) (δ := p.eta1 / 3) (by positivity)
  obtain ⟨N_m2, _, hNm2⟩ := exists_N_const_le_rpow (C := (8 : ℝ)) (δ := 1 - p.eta1 / 3) (by linarith)
  -- Thresholds for `hCalGraz`, `hPairCap`, `δ_Y_max`, `ε_stk_max`, `B_aff` bounds:
  let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
  have hcEffPos : 0 < c_qRef_eff := mul_pos hTol1 hcCellPos
  obtain ⟨N_g1, _, hNg1⟩ := exists_N_const_le_rpow (C := 48 / c_qRef_eff)
    (δ := (9 / 100000 : ℝ) * certEps0) (by positivity)
  obtain ⟨N_g2, _, hNg2⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 48 / c_qRef_eff) (δ := (8601 / 10000 : ℝ) * certEps0) (by positivity) 2
  obtain ⟨N_g3, _, hNg3⟩ := exists_N_const_le_rpow
    (C := 5 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ))
    (δ := (999 / 10000 : ℝ) * certEps0 - p.eta1) (by linarith [hEtaSmall.2, hEpsPos])
  let C_col1 : ℝ := (4 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell
  let C_col2 : ℝ := (6 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff
  obtain ⟨N_p1, _, hNp1⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 36 * C_col1) (δ := p.eta1) hEtaPos 4
  obtain ⟨N_p2, _, hNp2⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 36 * C_col2 + 36 * (3 / c_qRef_eff))
    (δ := (939 / 1000 : ℝ) * certEps0) (by positivity) 6
  let card1D : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
  obtain ⟨N_stk, _, hNstk⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := max (4 * C_stk) (max (C_stk * card1D ^ 2) (C_stk * card1D)))
    (δ := p.eta1 / 8) (by positivity) (A_stk + 1)
  obtain ⟨N_b1, _, hNb1⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 60) (δ := (96 / 100 : ℝ) * certEps0) (by positivity) 2
  let C_b2_fac : ℝ := 9 * p.C0 * p.eta1 * 16 * 6
  obtain ⟨N_b2, _, hNb2⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_b2_fac) (δ := (9999 / 100000 : ℝ) * certEps0 - p.eta1)
    (by linarith [hEtaSmall.2, hEpsPos]) 2
  let C_del : ℝ := 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip
  obtain ⟨N_del, _, hNdel⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := max (3 * C_del) (2 * certAlphaDiscStepLip)) (δ := (1 : ℝ)) zero_lt_one 1
  let N_misc : ℕ := max (max 10 (Nat.ceil (2 * C_area) + 1))
    (max (Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) + 1) (2 * M_dir + 2))
  let N_cal : ℕ := max (max (max N_base N_area) (max N_core (max N_rb1 N_osc)))
    (max (max (max N_m1 N_m2) (max N_g1 (max N_g2 N_g3)))
         (max (max N_p1 N_p2) (max (max N_stk N_b1) (max (max N_b2 N_del) N_misc))))
  refine ⟨c_cell, C_area, hcCellPos, hCarea0.le, N_cal,
    le_trans hNbase3 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
    fun n hnGe hn => ?_⟩
  have hnBase : N_base ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hnGe)
  have hnArea : N_area ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hnGe)
  have hnCore : N_core ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hnGe)
  have hnRb1 : N_rb1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe))
  have hnOsc : N_osc ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe))
  have hnR : max (max (max N_m1 N_m2) (max N_g1 (max N_g2 N_g3)))
      (max (max N_p1 N_p2) (max (max N_stk N_b1) (max (max N_b2 N_del) N_misc))) ≤ n := le_trans (le_max_right _ _) hnGe
  have hnM1 : N_m1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hnR)
  have hnM2 : N_m2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hnR)
  have hnG1 : N_g1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hnR)
  have hnG2 : N_g2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR))
  have hnG3 : N_g3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR))
  have hnR2 : max (max N_p1 N_p2) (max (max N_stk N_b1) (max (max N_b2 N_del) N_misc)) ≤ n := le_trans (le_max_right _ _) hnR
  have hnP1 : N_p1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR2)
  have hnP2 : N_p2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR2)
  have hnStk : N_stk ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnR2))
  have hnB1 : N_b1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnR2))
  have hnB2 : N_b2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnR2)))
  have hnDel : N_del ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnR2)))
  have hnMisc : N_misc ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnR2))
  have hn10 : 10 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnMisc)
  have hn3 : 3 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnPos]
    have hE2 : Real.exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
    have h10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
    linarith
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith
  have hLogSqGe4 : (4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
  intro N RB2 m hm spec c_qRef_eff' Q_min p_col_max M_4cyc M_cone δ_Y_max ε_stk_max qSl_min
  -- (1) Basic inequalities on `RB2`, `m`, `egloScaleB`, `hnSize`:
  have hRB_b := hRB2Band n hnRb1
  have hRB2GeR0 : p.R0 ≤ RB2 := by
    have h1 := hNrb1 n hnRb1
    have hFl : (n : ℝ) ^ p.eta1 - 1 < (RB2 : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (p.R0 : ℝ) ≤ (RB2 : ℝ) := by linarith [le_max_left (p.R0 : ℝ) 2]
    exact_mod_cast h2
  have hRB2Pos : 1 ≤ RB2 := le_trans hR0Pos hRB2GeR0
  have hRB2LeN : RB2 ≤ n := by
    have hPowLe : (n : ℝ) ^ p.eta1 ≤ (n : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnGe1 (show p.eta1 ≤ 1 by linarith)
    exact_mod_cast le_trans hRB_b.2 hPowLe
  have hMPowGe4 : (4 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 3) := hNm1 n hnM1
  have hMGePow : (n : ℝ) ^ (p.eta1 / 3) ≤ (m : ℝ) := by
    dsimp only [m]; unfold egloMicroGridM
    have h1 : Nat.ceil ((n : ℝ) ^ (p.eta1 / 3)) ≤ max 1 (Nat.ceil ((n : ℝ) ^ (p.eta1 / 3))) := le_max_right _ _
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hMLe2Pow : (m : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) := by
    dsimp only [m]; unfold egloMicroGridM
    have hCeilGe1 : 1 ≤ Nat.ceil ((n : ℝ) ^ (p.eta1 / 3)) :=
      Nat.one_le_iff_ne_zero.mpr (by intro h0; have := (Nat.ceil_eq_zero.mp h0); linarith)
    rw [max_eq_right hCeilGe1]
    have hLt := Nat.ceil_lt_add_one (Real.rpow_nonneg hnPos.le (p.eta1 / 3))
    linarith
  have h4MLeN : 4 * (m : ℝ) ≤ (n : ℝ) := by
    have h8 : (8 : ℝ) ≤ (n : ℝ) ^ (1 - p.eta1 / 3) := hNm2 n hnM2
    have hMul : 4 * (m : ℝ) ≤ 8 * (n : ℝ) ^ (p.eta1 / 3) := by linarith
    have hProd : (n : ℝ) ^ (1 - p.eta1 / 3) * (n : ℝ) ^ (p.eta1 / 3) = (n : ℝ) := by
      rw [← Real.rpow_add hnPos, sub_add_cancel, Real.rpow_one]
    nlinarith [Real.rpow_nonneg hnPos.le (p.eta1 / 3)]
  have hMLeN : m ≤ n := by exact_mod_cast (show (m : ℝ) ≤ (n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hScaleLe4 : egloScaleB n m ≤ 4 * ((n : ℝ) ^ 2) := by
    unfold egloScaleB
    have hNat : (n / m + 1) ^ 2 ≤ 4 * n ^ 2 := by
      have h1 : n / m + 1 ≤ 2 * n := by
        have := Nat.div_le_self n m; omega
      calc (n / m + 1) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 4 * n ^ 2 := by ring
    exact_mod_cast hNat
  have hScaleRatio : egloScaleB n m ≤ 2 * (((n / m) ^ 2 : ℕ) : ℝ) := by
    unfold egloScaleB
    have h4N : 4 * m ≤ n := by exact_mod_cast h4MLeN
    have hDiv4 : 4 ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
    have hNat : (n / m + 1) ^ 2 ≤ 2 * (n / m) ^ 2 := by nlinarith only [hDiv4]
    exact_mod_cast hNat
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have hGe : Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) ≤ n := by
      have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnMisc); omega
    have h1 := le_trans (Nat.le_ceil _) (by exact_mod_cast hGe : _ ≤ (n : ℝ))
    have h2 := (div_le_iff₀ (mul_pos (by norm_num) hEpsDirPos)).mp h1
    linarith only [h2]
  have hLipHalf : certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
    have h1 := hNdel n hnDel
    rw [pow_one, Real.rpow_one] at h1
    have hMax : 2 * certAlphaDiscStepLip ≤ max (3 * C_del) (2 * certAlphaDiscStepLip) := le_max_right _ _
    have h2 : 2 * certAlphaDiscStepLip * Real.log (n : ℝ) ≤ (n : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hMax hLogPos.le) h1
    rw [show certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) =
        (certAlphaDiscStepLip * Real.log (n : ℝ)) / (n : ℝ) by ring, div_le_iff₀ hnPos]
    linarith
  -- (2) Pull base invariants + area accuracy + gloCore calibrations:
  rcases hBase n hnBase hn with ⟨hQSlN', hActN', hTgtLt1', hLineSum, hGeomN⟩
  have hQSlN : ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
      ∀ k ≤ N, k ≤ paperRefinedCellExitTick n p.R0 c →
        qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c := by
    dsimp only [p, N, RB2, qSl_min]
    rw [certScheduleBaseActual_uMax]
    exact hQSlN'
  have hActN : ∀ k < N, ∀ c ∈ spec.A_cur k,
      c_cell * ((n : ℝ) ^ 2) ≤ ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
        ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStepGen (gridTreeGet certStageGrid)
          (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d) ∧
      c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
        concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c ∧
      2 ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c := by
    dsimp only [p, N, RB2, spec]
    rw [certScheduleBaseActual_uMax]
    exact hActN'
  have hTgtLt1 : ∀ k < N, ∀ l : PaperBand1LineIdx n p.R0, spec.targetRate k l < 1 := by
    dsimp only [p, N, RB2, spec]
    rw [certScheduleBaseActual_uMax]
    exact hTgtLt1'
  have hAreaN := (hArea n hnArea hn).2
  have hAreaHalf : C_area / (n : ℝ) ≤ 1 / 2 := by
    have hGe : Nat.ceil (2 * C_area) ≤ n := by
      have := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnMisc); omega
    have h1 : 2 * C_area ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hGe)
    rw [div_le_iff₀ hnPos]; linarith
  rcases hCore n hnCore hn with ⟨hScaleSumN, hBetaLoN, hTolCalN⟩
  -- (3) Grazing calibration + `hPairCap` + `δ_Y_max` + `ε_stk_max` + `B_aff` bounds:
  have hExtLe : (extMomentOrder n : ℝ) ≤ 3 * (Real.log (n : ℝ)) ^ 2 := by
    have h1 := extMomentOrder_le_sq_log_add_two hn3
    linarith
  have hGraz1 : 48 / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((9 / 100000 : ℝ) * certEps0) :=
    hNg1 n hnG1
  have hGraz2 : 16 * (extMomentOrder n : ℝ) / ((1 - certGloCoreRelTol) * c_cell) ≤
      (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) := by
    have h1 := hNg2 n hnG2
    calc 16 * (extMomentOrder n : ℝ) / c_qRef_eff
        ≤ 16 * (3 * (Real.log (n : ℝ)) ^ 2) / c_qRef_eff :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hExtLe (by norm_num)) hcEffPos.le
      _ = (48 / c_qRef_eff) * (Real.log (n : ℝ)) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) := h1
  have hGraz3 : (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) * (RB2 : ℝ) *
      ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) ≤ 0.40 := by
    have h1 := hNg3 n hnG3
    have hPowPos : 0 < (n : ℝ) ^ ((999 / 10000 : ℝ) * certEps0 - p.eta1) := Real.rpow_pos_of_pos hnPos _
    have hProd : (n : ℝ) ^ p.eta1 * (n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0) =
        ((n : ℝ) ^ ((999 / 10000 : ℝ) * certEps0 - p.eta1))⁻¹ := by
      rw [← Real.rpow_add hnPos, ← Real.rpow_neg hnPos.le]; congr 1; ring
    calc (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) * (RB2 : ℝ) *
          ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0))
        ≤ (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) * ((n : ℝ) ^ p.eta1) *
          ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) := by
          have hNN : 0 ≤ (n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0) := Real.rpow_nonneg hnPos.le _
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRB_b.2 (by positivity)) hNN
      _ = (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) /
            ((n : ℝ) ^ ((999 / 10000 : ℝ) * certEps0 - p.eta1)) := by
          rw [mul_assoc, hProd, ← div_eq_mul_inv]
      _ ≤ (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) /
            (5 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) := by
          by_cases hK0 : ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) = 0
          · simp [hK0]
          · have hKPos : 0 < ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) :=
              lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hK0)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1
      _ ≤ 0.40 := by
          by_cases hK0 : ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) = 0
          · simp [hK0]; norm_num
          · have hEq : (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) /
                (5 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) = 2 / 5 := by
              field_simp [hK0]
            rw [hEq]; norm_num
  have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have h2 : certMass ≤ 2 := by unfold certMass; norm_num
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hnPos.le)
  have hPairCap : (N : ℝ) * (((extMomentOrder n : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min)) ≤ 1 := by
    have hSqExt : (extMomentOrder n : ℝ) ^ 2 ≤ 9 * (Real.log (n : ℝ)) ^ 4 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hExtLe 2
      linarith only [h1, show (3 * (Real.log (n : ℝ)) ^ 2) ^ 2 = 9 * (Real.log (n : ℝ)) ^ 4 by ring]
    have hRB2PosR : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2Pos
    have hP1 : (2 * (n : ℝ)) * (9 * (Real.log (n : ℝ)) ^ 4) *
        (((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) *
          ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2)))) ≤ 1 / 2 := by
      have hTerm : ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) *
          ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) ≤ C_col1 / ((n : ℝ) * ((n : ℝ) ^ p.eta1)) := by
        have hDiv : (n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2)) = 1 / ((n : ℝ) * (RB2 : ℝ)) := by
          field_simp [hnPos.ne', hRB2PosR.ne']
        rw [hDiv]
        have hInv : 1 / ((n : ℝ) * (RB2 : ℝ)) ≤ 2 / ((n : ℝ) * ((n : ℝ) ^ p.eta1)) := by
          have h1 : ((n : ℝ) * ((n : ℝ) ^ p.eta1)) / 2 ≤ (n : ℝ) * (RB2 : ℝ) := by
            have hM := mul_le_mul_of_nonneg_left hRB_b.1 hnPos.le
            linarith only [hM, show (n : ℝ) * ((n : ℝ) ^ p.eta1 / 2) = ((n : ℝ) * ((n : ℝ) ^ p.eta1)) / 2 by ring]
          rw [div_le_div_iff₀ (mul_pos hnPos hRB2PosR) (mul_pos hnPos (Real.rpow_pos_of_pos hnPos _))]
          linarith only [h1]
        calc ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) * (1 / ((n : ℝ) * (RB2 : ℝ)))
            ≤ ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) * (2 / ((n : ℝ) * ((n : ℝ) ^ p.eta1))) :=
              mul_le_mul_of_nonneg_left hInv (by positivity)
          _ = C_col1 / ((n : ℝ) * ((n : ℝ) ^ p.eta1)) := by dsimp only [C_col1]; ring
      have hPowPos : 0 < (n : ℝ) ^ p.eta1 := Real.rpow_pos_of_pos hnPos _
      calc (2 * (n : ℝ)) * (9 * (Real.log (n : ℝ)) ^ 4) * _
          ≤ (2 * (n : ℝ)) * (9 * (Real.log (n : ℝ)) ^ 4) * (C_col1 / ((n : ℝ) * ((n : ℝ) ^ p.eta1))) :=
            mul_le_mul_of_nonneg_left hTerm (by positivity)
        _ = (18 * C_col1 * (Real.log (n : ℝ)) ^ 4) / ((n : ℝ) ^ p.eta1) := by field_simp [hnPos.ne', hPowPos.ne']; ring
        _ ≤ 1 / 2 := by
            rw [div_le_iff₀ hPowPos]; linarith only [hNp1 n hnP1]
    have hP2 : (2 * (n : ℝ)) * (9 * (Real.log (n : ℝ)) ^ 4) *
        (((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff) *
          ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) +
         (2 + M_4cyc) / Q_min) ≤ 1 / 2 := by
      have hPowQPos : 0 < (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := Real.rpow_pos_of_pos hnPos _
      have hPow939Pos : 0 < (n : ℝ) ^ ((939 / 1000 : ℝ) * certEps0) := Real.rpow_pos_of_pos hnPos _
      have hT1 : ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff) *
          ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) ≤
          C_col2 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * ((n : ℝ) ^ ((939 / 1000 : ℝ) * certEps0))) := by
        have hPowLe : (n : ℝ) * ((n : ℝ) ^ ((939 / 1000 : ℝ) * certEps0)) ≤
            (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := by
          rw [show (n : ℝ) * ((n : ℝ) ^ ((939 / 1000 : ℝ) * certEps0)) =
              (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ ((939 / 1000 : ℝ) * certEps0)) by rw [Real.rpow_one],
            ← Real.rpow_add hnPos]
          exact Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hEpsPos])
        calc _ ≤ ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff) *
              ((3 * (Real.log (n : ℝ)) ^ 2) / ((n : ℝ) * ((n : ℝ) ^ ((939 / 1000 : ℝ) * certEps0)))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact div_le_div₀ (by positivity) hExtLe (mul_pos hnPos hPow939Pos) hPowLe
          _ = C_col2 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * ((n : ℝ) ^ ((939 / 1000 : ℝ) * certEps0))) := by
              dsimp only [C_col2]; ring
      have hT2 : (2 + M_4cyc) / Q_min ≤
          (3 / c_qRef_eff) / ((n : ℝ) * ((n : ℝ) ^ ((939 / 1000 : ℝ) * certEps0))) := by
        have hM4Ge1 : (1 : ℝ) ≤ M_4cyc := Real.one_le_rpow hnGe1 (by positivity)
        have h2M4 : 2 + M_4cyc ≤ 3 * M_4cyc := by linarith only [hM4Ge1]
        have hPowEq : (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) =
            M_4cyc * ((n : ℝ) * ((n : ℝ) ^ ((939 / 1000 : ℝ) * certEps0))) := by
          dsimp only [M_4cyc]
          rw [show (n : ℝ) * ((n : ℝ) ^ ((939 / 1000 : ℝ) * certEps0)) =
              (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ ((939 / 1000 : ℝ) * certEps0)) by rw [Real.rpow_one],
            ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
          congr 1; ring
        have hM4Pos : 0 < M_4cyc := Real.rpow_pos_of_pos hnPos _
        calc (2 + M_4cyc) / Q_min ≤ (3 * M_4cyc) / Q_min := div_le_div_of_nonneg_right h2M4 (by positivity)
          _ = (3 / c_qRef_eff) / ((n : ℝ) * ((n : ℝ) ^ ((939 / 1000 : ℝ) * certEps0))) := by
              change (3 * M_4cyc) / (c_qRef_eff * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) = _
              rw [hPowEq]; field_simp [hcEffPos.ne', hM4Pos.ne', hnPos.ne', hPow939Pos.ne']
      have hLog2Ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by linarith only [hLogSqGe4]
      calc (2 * (n : ℝ)) * (9 * (Real.log (n : ℝ)) ^ 4) * _
          ≤ (2 * (n : ℝ)) * (9 * (Real.log (n : ℝ)) ^ 4) *
              ((C_col2 * (Real.log (n : ℝ)) ^ 2 + (3 / c_qRef_eff) * (Real.log (n : ℝ)) ^ 2) /
                ((n : ℝ) * ((n : ℝ) ^ ((939 / 1000 : ℝ) * certEps0)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h3Num : 3 / c_qRef_eff ≤ (3 / c_qRef_eff) * (Real.log (n : ℝ)) ^ 2 := by
              have h30 : (0 : ℝ) ≤ 3 / c_qRef_eff := div_nonneg (by norm_num) hcEffPos.le
              simpa only [mul_one] using mul_le_mul_of_nonneg_left hLog2Ge1 h30
            have h3 : (3 / c_qRef_eff) / ((n : ℝ) * ((n : ℝ) ^ ((939 / 1000 : ℝ) * certEps0))) ≤
                ((3 / c_qRef_eff) * (Real.log (n : ℝ)) ^ 2) / ((n : ℝ) * ((n : ℝ) ^ ((939 / 1000 : ℝ) * certEps0))) :=
              div_le_div_of_nonneg_right h3Num (by positivity)
            conv_rhs => rw [add_div]
            linarith only [hT1, hT2, h3]
        _ = (18 * (C_col2 + 3 / c_qRef_eff) * (Real.log (n : ℝ)) ^ 6) / ((n : ℝ) ^ ((939 / 1000 : ℝ) * certEps0)) := by
            field_simp [hnPos.ne', hPow939Pos.ne']; ring
        _ ≤ 1 / 2 := by
            rw [div_le_iff₀ hPow939Pos]; linarith only [hNp2 n hnP2]
    have hMainLe : (N : ℝ) * (((extMomentOrder n : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min)) ≤
        (2 * (n : ℝ)) * ((9 * (Real.log (n : ℝ)) ^ 4) * (p_col_max + (2 + M_4cyc) / Q_min)) := by
      have hPosInner : 0 ≤ p_col_max + (2 + M_4cyc) / Q_min := by
        dsimp only [p_col_max, M_4cyc, Q_min, c_qRef_eff']; positivity
      exact mul_le_mul hNLe2n (mul_le_mul_of_nonneg_right hSqExt hPosInner) (by positivity) (by positivity)
    linarith only [hMainLe, hP1, hP2,
      show (2 * (n : ℝ)) * ((9 * (Real.log (n : ℝ)) ^ 4) * (p_col_max + (2 + M_4cyc) / Q_min)) =
        (2 * (n : ℝ)) * (9 * (Real.log (n : ℝ)) ^ 4) *
          (((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) *
            ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2)))) +
        (2 * (n : ℝ)) * (9 * (Real.log (n : ℝ)) ^ 4) *
          (((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff) *
            ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) +
           (2 + M_4cyc) / Q_min) by dsimp only [p_col_max, c_qRef_eff']; ring]
  -- `δ_Y_max` & `ε_stk_max` bounds:
  have hStkPowPos : 0 < (n : ℝ) ^ (p.eta1 / 8) := Real.rpow_pos_of_pos hnPos _
  have hStkRaw := hNstk n hnStk
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hPowALe : (Real.log (n : ℝ)) ^ A_stk ≤ (Real.log (n : ℝ)) ^ (A_stk + 1) := by
    rw [pow_succ]; exact by simpa only [mul_one] using mul_le_mul_of_nonneg_left hLogGe1 (pow_nonneg hLogPos.le A_stk)
  have hδYHalf : 2 * (n : ℝ) * δ_Y_max ≤ 1 / 2 := by
    have h1 : 4 * C_stk * (Real.log (n : ℝ)) ^ (A_stk + 1) ≤ (n : ℝ) ^ (p.eta1 / 8) :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hLogPos.le _)) hStkRaw
    have hEq : 2 * (n : ℝ) * δ_Y_max =
        (2 * C_stk * (Real.log (n : ℝ)) ^ (A_stk + 1)) / ((n : ℝ) ^ (p.eta1 / 8)) := by
      dsimp only [δ_Y_max]; rw [Real.rpow_neg hnPos.le, pow_succ]; field_simp [hnPos.ne', hStkPowPos.ne']
    rw [hEq, div_le_iff₀ hStkPowPos]; linarith only [h1]
  have hδYLeLog : δ_Y_max ≤ Real.log (n : ℝ) / (n : ℝ) := by
    have h1 : C_stk * (Real.log (n : ℝ)) ^ A_stk * ((n : ℝ) ^ (-(p.eta1 / 8))) ≤ 1 := by
      have hA : 4 * C_stk * (Real.log (n : ℝ)) ^ (A_stk + 1) ≤ (n : ℝ) ^ (p.eta1 / 8) :=
        le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hLogPos.le _)) hStkRaw
      rw [Real.rpow_neg hnPos.le, ← div_eq_mul_inv, div_le_one hStkPowPos]
      have h2 : C_stk * (Real.log (n : ℝ)) ^ A_stk ≤ C_stk * (Real.log (n : ℝ)) ^ (A_stk + 1) :=
        mul_le_mul_of_nonneg_left hPowALe hCstk
      have h3 : 0 ≤ C_stk * (Real.log (n : ℝ)) ^ (A_stk + 1) := mul_nonneg hCstk (pow_nonneg hLogPos.le _)
      linarith only [hA, h2, h3]
    calc δ_Y_max = (C_stk * (Real.log (n : ℝ)) ^ A_stk * ((n : ℝ) ^ (-(p.eta1 / 8)))) *
            (Real.log (n : ℝ) / (n : ℝ)) := by dsimp only [δ_Y_max]; ring
      _ ≤ 1 * (Real.log (n : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Real.log (n : ℝ) / (n : ℝ) := one_mul _
  have hEpsSqLe1 : card1D ^ 2 * ε_stk_max ≤ 1 := by
    have hA : C_stk * card1D ^ 2 * (Real.log (n : ℝ)) ^ (A_stk + 1) ≤ (n : ℝ) ^ (p.eta1 / 8) :=
      le_trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (pow_nonneg hLogPos.le _)) hStkRaw
    have hEq : card1D ^ 2 * ε_stk_max =
        (C_stk * card1D ^ 2 * (Real.log (n : ℝ)) ^ A_stk) / ((n : ℝ) ^ (p.eta1 / 8)) := by
      dsimp only [ε_stk_max]; rw [Real.rpow_neg hnPos.le]; field_simp [hStkPowPos.ne']
    rw [hEq, div_le_one hStkPowPos]
    exact le_trans (mul_le_mul_of_nonneg_left hPowALe (by positivity)) hA
  have hEps1Le1 : card1D * ε_stk_max ≤ 1 := by
    have hA : C_stk * card1D * (Real.log (n : ℝ)) ^ (A_stk + 1) ≤ (n : ℝ) ^ (p.eta1 / 8) :=
      le_trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (pow_nonneg hLogPos.le _)) hStkRaw
    have hEq : card1D * ε_stk_max =
        (C_stk * card1D * (Real.log (n : ℝ)) ^ A_stk) / ((n : ℝ) ^ (p.eta1 / 8)) := by
      dsimp only [ε_stk_max]; rw [Real.rpow_neg hnPos.le]; field_simp [hStkPowPos.ne']
    rw [hEq, div_le_one hStkPowPos]
    exact le_trans (mul_le_mul_of_nonneg_left hPowALe (by positivity)) hA
  -- `Δ_max`, `P_thin_max`, `B_aff` component inequalities:
  have hDel3 : 3 * egloRSDeltaMax p.C0 p.eta1 n ≤ 1 := by
    have h1 := hNdel n hnDel; rw [pow_one, Real.rpow_one] at h1
    have h2 : 3 * C_del * Real.log (n : ℝ) ≤ (n : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hLogPos.le) h1
    unfold egloRSDeltaMax; dsimp only [C_del] at h2
    rw [show 3 * ((20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip) *
        (Real.log (n : ℝ) / (n : ℝ))) =
        (3 * (20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip) * Real.log (n : ℝ)) /
          (n : ℝ) by ring, div_le_one hnPos]
    exact h2
  have hPthinLe1 : egloRSPthinMax p.C0 p.eta1 n ≤ 1 := by
    have hLip0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
    have hLe : egloRSPthinMax p.C0 p.eta1 n ≤ egloRSDeltaMax p.C0 p.eta1 n := by
      unfold egloRSPthinMax egloRSDeltaMax
      exact mul_le_mul_of_nonneg_right (by linarith only [hLip0]) (div_nonneg hLogPos.le hnPos.le)
    have hNN : 0 ≤ egloRSDeltaMax p.C0 p.eta1 n := by
      unfold egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
    linarith only [hLe, hDel3, hNN]
  have hInvQSl : 1 / qSl_min = (n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0) := by
    dsimp only [qSl_min]; rw [one_div, ← Real.exp_neg, neg_neg, mul_comm _ (Real.log (n : ℝ)), ← Real.rpow_def_of_pos hnPos]
  have hQSlSmall : 60 * (Real.log (n : ℝ)) ^ 2 / qSl_min ≤ (n : ℝ) := by
    have h1 := hNb1 n hnB1
    have hProd : (n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) = (n : ℝ) := by
      rw [← Real.rpow_add hnPos, sub_add_cancel, Real.rpow_one]
    rw [div_eq_mul_one_div, hInvQSl]
    calc 60 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)
        ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) * (n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPos.le _)
      _ = (n : ℝ) := by rw [mul_comm, hProd]
  have hB1Sub : 16 * (extMomentOrder n : ℝ) / qSl_min ≤ (n : ℝ) := by
    calc 16 * (extMomentOrder n : ℝ) / qSl_min
        ≤ 16 * (3 * (Real.log (n : ℝ)) ^ 2) / qSl_min :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hExtLe (by norm_num)) (Real.exp_pos _).le
      _ ≤ 60 * (Real.log (n : ℝ)) ^ 2 / qSl_min :=
          div_le_div_of_nonneg_right (by linarith only [sq_nonneg (Real.log (n : ℝ))]) (Real.exp_pos _).le
      _ ≤ (n : ℝ) := hQSlSmall
  have hB2Sub : (RB2 : ℝ) * (16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) +
      (extMomentOrder n : ℝ) / qSl_min)) * (9 * p.C0 * p.eta1 * Real.log (n : ℝ)) ≤
      (n : ℝ) * Real.log (n : ℝ) := by
    have hInner1 : (extMomentOrder n : ℝ) / qSl_min ≤
        3 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0) := by
      rw [div_eq_mul_one_div, hInvQSl]
      have hPow : (n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0) :=
        Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hEpsPos])
      exact mul_le_mul hExtLe hPow (Real.rpow_nonneg hnPos.le _) (by positivity)
    have hInner2 : 3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) +
        (extMomentOrder n : ℝ) / qSl_min ≤
        6 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) := by
      have hPowNN : 0 ≤ (n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0) := Real.rpow_nonneg hnPos.le _
      have h3 : 3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) ≤
          3 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hLogSqGe4]) hPowNN
      linarith only [hInner1, h3]
    have hRB2Pow : (RB2 : ℝ) * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) ≤
        (n : ℝ) ^ (1 - ((9999 / 100000 : ℝ) * certEps0 - p.eta1)) := by
      calc (RB2 : ℝ) * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0))
          ≤ (n : ℝ) ^ p.eta1 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) :=
            mul_le_mul_of_nonneg_right hRB_b.2 (Real.rpow_nonneg hnPos.le _)
        _ = (n : ℝ) ^ (1 - ((9999 / 100000 : ℝ) * certEps0 - p.eta1)) := by
            rw [← Real.rpow_add hnPos]; congr 1; ring
    have hB2Raw := hNb2 n hnB2
    have hProd : (n : ℝ) ^ ((9999 / 100000 : ℝ) * certEps0 - p.eta1) *
        (n : ℝ) ^ (1 - ((9999 / 100000 : ℝ) * certEps0 - p.eta1)) = (n : ℝ) := by
      rw [← Real.rpow_add hnPos, add_sub_cancel, Real.rpow_one]
    calc (RB2 : ℝ) * (16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) +
            (extMomentOrder n : ℝ) / qSl_min)) * (9 * p.C0 * p.eta1 * Real.log (n : ℝ))
        ≤ (RB2 : ℝ) * (16 * (6 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)))) *
            (9 * p.C0 * p.eta1 * Real.log (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hInner2 (by norm_num)) (Nat.cast_nonneg _)) (by positivity)
      _ = (C_b2_fac * (Real.log (n : ℝ)) ^ 2) *
            ((RB2 : ℝ) * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0))) * Real.log (n : ℝ) := by
          dsimp only [C_b2_fac]; ring
      _ ≤ ((n : ℝ) ^ ((9999 / 100000 : ℝ) * certEps0 - p.eta1)) *
            ((n : ℝ) ^ (1 - ((9999 / 100000 : ℝ) * certEps0 - p.eta1))) * Real.log (n : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hB2Raw hRB2Pow (by positivity) (Real.rpow_nonneg hnPos.le _)) hLogPos.le
      _ = (n : ℝ) * Real.log (n : ℝ) := by rw [hProd]
  have hMvSub : ((Fintype.card (PaperBand1DirIdx p.R0) * (n / M_dir + 2) : ℕ) : ℝ) *
      (certBand1RateConst / (n : ℝ)) ≤
      2 * ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst) := by
    have h2M : 2 * M_dir ≤ n := by
      have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnMisc); omega
    have hDivLe : ((n / M_dir : ℕ) : ℝ) + 2 ≤ 2 * (n : ℝ) := by
      have h1 : n / M_dir ≤ n := Nat.div_le_self n M_dir
      have h2 : n / M_dir + 2 ≤ 2 * n := by omega
      exact_mod_cast h2
    push_cast
    calc (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * ((n / M_dir : ℕ) + 2 : ℝ) *
          (certBand1RateConst / (n : ℝ))
        ≤ (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (2 * (n : ℝ)) *
          (certBand1RateConst / (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hDivLe (Nat.cast_nonneg _))
            (div_nonneg certBand1RateConst_pos.le hnPos.le)
      _ = 2 * ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst) := by
          field_simp [hnPos.ne']
  have hInvLogQ : 1 / qSl_min + (Real.log (n : ℝ)) ^ 2 / qSl_min ≤ (n : ℝ) := by
    have hNum : 1 + (Real.log (n : ℝ)) ^ 2 ≤ 60 * (Real.log (n : ℝ)) ^ 2 := by linarith only [hLogSqGe4]
    calc 1 / qSl_min + (Real.log (n : ℝ)) ^ 2 / qSl_min
        = (1 + (Real.log (n : ℝ)) ^ 2) / qSl_min := by ring
      _ ≤ 60 * (Real.log (n : ℝ)) ^ 2 / qSl_min := div_le_div_of_nonneg_right hNum (Real.exp_pos _).le
      _ ≤ (n : ℝ) := hQSlSmall
  -- Assemble all 4 groups!
  refine ⟨⟨hRB2Pos, hRB2GeR0, hRB2LeN, hRB_b.1, hRB_b.2, hLogGe2, hm, hMLeN,
            hMGePow, hMLe2Pow, hScaleLe4, hScaleRatio, hnSize, hLipHalf⟩,
          ⟨hQSlN, hActN, hTgtLt1, hLineSum, hGeomN,
            fun c hc hNE => ⟨(hAreaN c hc hNE).1, (hAreaN c hc hNE).2, hAreaHalf⟩,
            hScaleSumN, hBetaLoN, hTolCalN⟩,
          ⟨⟨hGraz1, hGraz2, hGraz3⟩, hPairCap, ⟨hδYHalf, hδYLeLog, hEpsSqLe1, hEps1Le1⟩,
            ⟨hDel3, hPthinLe1, hB1Sub, hB2Sub, hMvSub, hInvLogQ⟩⟩,
          fun c₁ c₂ B₃ => hOscAll n hnOsc hn c₁ c₂ B₃⟩

/-- Helper lemma: for any `u, v` with `RB2 < rInfVec (primVec (v - u))` and `R0 ≤ RB2`,
    `v` cannot lie on ANY Band-1 line `band1LineOfPtDir d u`. -/
lemma not_mem_band1Line_of_highSlope {n R0 RB2 : ℕ} (hR0RB2 : R0 ≤ RB2)
    {u v : Fin n × Fin n} (huv : u ≠ v)
    (hHS : RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))))
    (d : PaperBand1DirIdx R0) :
    v ∉ latticeLinePts (band1LineOfPtDir d u).dir (band1LineOfPtDir d u).toLatticeIntercept := by
  intro hvL
  have hEqV : (band1LineOfPtDir d u).dir.1 * (v.2.1 : ℤ) -
      (band1LineOfPtDir d u).dir.2 * (v.1.1 : ℤ) = (band1LineOfPtDir d u).toLatticeIntercept :=
    (Finset.mem_filter.mp hvL).2
  have huL : u ∈ latticeLinePts (band1LineOfPtDir d u).dir (band1LineOfPtDir d u).toLatticeIntercept :=
    mem_latticeLinePts_band1LineOfPtDir d u
  have hEqU : (band1LineOfPtDir d u).dir.1 * (u.2.1 : ℤ) -
      (band1LineOfPtDir d u).dir.2 * (u.1.1 : ℤ) = (band1LineOfPtDir d u).toLatticeIntercept :=
    (Finset.mem_filter.mp huL).2
  have hDirEq : (band1LineOfPtDir d u).dir = d.1 := rfl
  have hDet : det2 d.1 ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ)) = 0 := by
    unfold det2; dsimp only; rw [hDirEq] at hEqV hEqU; linarith
  have hdNe : d.1 ≠ (0, 0) := (band1LineOfPtDir d u).dir_ne_zero
  have hvuNe : ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ)) ≠ (0, 0) := by
    intro h0; apply huv
    have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0; dsimp only at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hEqR := primVec_rInf_eq_of_det2_zero hdNe hvuNe hDet
  have hPrimR : rInfVec (primVec d.1) ≤ rInfVec d.1 := by
    have hGPos : 0 < gcdVec d.1 := gcdVec_pos_of_ne_zero hdNe
    have hMul : gcdVec d.1 * rInfVec (primVec d.1) = rInfVec d.1 := by
      conv_rhs => rw [← mul_primVec_eq d.1]
      unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
    nlinarith
  have hdLeR0 : rInfVec d.1 ≤ R0 := by
    have hdMem := (Finset.mem_filter.mp d.2).1
    rcases Finset.mem_product.mp hdMem with ⟨hx, hy⟩
    rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
    rcases Finset.mem_Icc.mp hy with ⟨hy1, hy2⟩
    unfold rInfVec
    exact max_le (by omega) (by omega)
  omega

set_option maxHeartbeats 1200000 in
/-- **SHARED PER-STEP GOOD-STATE & `cellAffected` CHERNOFF EXTRACTION (`egloRS_state_good_of_lt_stop`)**:
    Given the base calibration at `n` and ANY stopping rule `rStop` covering `ruleGloCore`,
    `ruleExtActual`, `ruleGloEgloQ`, `ruleGloEgloQHat`, `ruleGloEgloRSWithOsc` plus `EgloRSDepth1StkBound`,
    extracts ALL per-step good-state invariants and the live-cell `cellAffected` bad-step bound
    (`≤ 2 * exp(-(ln n)^2)`) for EVERY `j < prefixStop rStop ω` with `0 < μ.prob ω`! -/
theorem egloRS_state_good_of_lt_stop
    {n M_dir D₀ : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    {c_cell C_stk : ℝ} (hcCellPos : 0 < c_cell) (hCstk : 0 ≤ C_stk) (A_stk : ℕ)
    (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))))
    (hCovCore : ∀ k pref, ¬ rStop k pref →
      ¬ ruleGloCore (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k pref)
    (hCovExt : ∀ k pref, ¬ rStop k pref →
      ¬ ruleExtActual (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
          certScheduleBaseActual.C0 certScheduleBaseActual.eta1 rExtExtra k pref)
    (hCovQ : ∀ k pref, ¬ rStop k pref →
      ¬ ruleGloEgloQ certScheduleBaseActual (by omega : 0 < n) M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) (egloCQ certScheduleBaseActual q n) k pref)
    (hCovRS : ∀ k pref, ¬ rStop k pref →
      ¬ ruleGloEgloRSWithOsc certScheduleBaseActual (by omega : 0 < n) M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀
          (egloCR n) (egloCS certScheduleBaseActual q n) k pref)
    (hStk : EgloRSDepth1StkBound hn3 M_dir (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ C_stk A_stk rStop)
    -- Deterministic inequalities at this `n` (supplied directly by `exists_N_egloRS_base_calibrations`):
    (hRB2Pos : 1 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
    (hRB2GeR0 : certScheduleBaseActual.R0 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
    (hRB2LeN : Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) ≤ n)
    (hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hQSlMin : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
        Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
            (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
            certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k c)
    (hActBase : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k,
        c_cell * ((n : ℝ) ^ 2) ≤
          ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) *
          ∏ d : PaperBand1DirIdx certScheduleBaseActual.R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d.1 (c.band1Band d) ∧
        c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
            (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
            certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k c ∧
        2 ≤ concreteQRef (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k c)
    (hTgtLt1 : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).targetRate k l < 1)
    (hLineSum : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      let st := certStageOfStep n k
      let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
      (∑ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir st,
        unifiedStagePCell certScheduleBaseActual.R0 M_dir st c *
          (((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c ∩
              latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
           ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))) ≤
        (band1BarLambda M_dir st l.dir b + (2 / 1000 : ℝ) * certEpsDir) / (n : ℝ))
    (hGeomAll : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ {d : ℤ × ℤ}, IsPrimitiveVec d → d ≠ (0, 0) → ∀ v : Fin n × Fin n,
        let lamC : PaperRefinedCell certScheduleBaseActual.R0 → ℝ := fun c =>
          (165000 : ℝ) * lambdaLine (Set.indicator (paperRefinedPoly certScheduleBaseActual.R0 M_dir c) (fun _ => (1 : ℝ)))
            d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
        (∀ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir (certStageOfStep n k), 0 ≤ lamC c) ∧
        (∑ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir (certStageOfStep n k), lamC c ≤
          (165000 : ℝ) / (rInfVec d : ℝ)) ∧
        (∀ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir (certStageOfStep n k),
          isBand2SubstCell (by omega : 0 < n) certScheduleBaseActual.R0 M_dir (lineThroughPt d v) c →
          unifiedStagePCell certScheduleBaseActual.R0 M_dir (certStageOfStep n k) c *
            (((lineThroughPt d v ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) /
              ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ)) ≤
            lamC c / (n : ℝ)))
    (hCalGraz :
      48 / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((9 / 100000 : ℝ) * certEps0) ∧
      16 * (extMomentOrder n : ℝ) / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) ∧
      (2 * ((paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card : ℝ)) *
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℝ) *
        ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) ≤ 0.40)
    (hTolCal : ∀ k < Nat.floor (certMass * (n : ℝ)),
      3 * egloCQ certScheduleBaseActual q n * (egloEClock certScheduleBaseActual n k) ^ ((6 : ℝ) / 5) ≤
        certGloCoreRelTol * ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)))
    (hδYLeLog : C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) *
        ((n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 8))) ≤ Real.log (n : ℝ) / (n : ℝ))
    (hEps1Le1 : (Fintype.card (Band1StateSig certScheduleBaseActual.R0) : ℝ) *
        (C_stk * (Real.log (n : ℝ)) ^ A_stk * ((n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 8)))) ≤ 1)
    (hDel3 : 3 * egloRSDeltaMax certScheduleBaseActual.C0 certScheduleBaseActual.eta1 n ≤ 1)
    (hPthinLe1 : egloRSPthinMax certScheduleBaseActual.C0 certScheduleBaseActual.eta1 n ≤ 1)
    (hB1Sub : 16 * (extMomentOrder n : ℝ) /
      Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤ (n : ℝ))
    (hB2Sub : (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℝ) *
      (16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) +
        (extMomentOrder n : ℝ) / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))))) *
      (9 * certScheduleBaseActual.C0 * certScheduleBaseActual.eta1 * Real.log (n : ℝ)) ≤
      (n : ℝ) * Real.log (n : ℝ))
    (hMvSub : ((Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) * (n / M_dir + 2) : ℕ) : ℝ) *
      (certBand1RateConst / (n : ℝ)) ≤
      2 * ((Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * certBand1RateConst))
    (hInvLogQ : 1 / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) +
      (Real.log (n : ℝ)) ^ 2 / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤ (n : ℝ))
    (hScaleSum : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      0 < polyArea certScheduleBaseActual.R0 M_dir c →
      let m := egloMicroGridM certScheduleBaseActual n
      let hm : 0 < m := egloMicroGridM_pos certScheduleBaseActual n
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
      (nonEmptySq.card : ℝ) * egloScaleB n m ≤
        3 * ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))
    -- Step and trajectory:
    (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hjI : j < prefixStop rStop ω)
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n)
        certScheduleBaseActual.R0 M_dir (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
    let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
    let p_col_max : ℝ := ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) *
        ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
      ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff) *
        ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))
    let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
    let M_cone : ℝ := (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)
    st.aborted = false ∧
    Disjoint st.openSet st.placed ∧
    (∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0) ∧
    (∀ c' ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c').card : ℝ)) ∧
    (∀ c' ∈ spec.A_cur j, (1 / 2 : ℝ) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c' ≤
      ((st.openSet ∩ spec.cellPts c').card : ℝ)) ∧
    (∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet → u ≠ v →
      RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c')
        (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
    (∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet → u ≠ v →
      ((allFourCycleMidpoints p.R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc) ∧
    (∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet → u ≠ v →
      RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      ∀ d : PaperBand1DirIdx p.R0,
        let l := band1LineOfPtDir d u
        (((st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept) ∩
          geometricBlocked st.placed v).card : ℝ) ≤ 1 + M_cone) ∧
    (∀ l : PaperBand1LineIdx n p.R0, (st.lineState l).1 < 2 →
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate j l ∧
      spec.targetRate j l ≤ 1 ∧
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1) ∧
    (∀ u ∈ st.openSet,
      band2DelProb spec j st u ≤ spec.hLowMax j ∧
      (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
      band2DelProb spec j st u + band3DelProb spec j st u ≤ egloRSHslMax p.C0 p.eta1 n ∧
      pThinOfState spec j st u ≤ egloRSPthinMax p.C0 p.eta1 n) ∧
    (∀ c ∈ paperRefinedCellFinset p.R0 M_dir, paperRefinedCellIsLive p.R0 c →
      j ≤ paperRefinedCellExitTick n p.R0 c →
      let qNext := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c
      μ.condExp ℱ j (fun ω' =>
        if egloRSBaff p.R0 M_dir p.C0 p.eta1 n <
            ((cellAffectedSet st (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)
              (paperRefinedCellPts hn p.R0 M_dir c)).card : ℝ) / qNext
        then (1 : ℝ) else 0) ω ≤ 2 * Real.exp (-((Real.log (n : ℝ)) ^ 2))) := by
  intro p hn N RB2 spec μ ℱ st c_qRef_eff Q_min p_col_max M_4cyc M_cone
  have hC00 : 0 ≤ p.C0 := p.C0_pos.le
  have hEta0 : 0 ≤ p.eta1 := p.eta1_pos.le
  have huMaxPos : 0 < p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have huMax0 : 0 ≤ p.uMax := huMaxPos.le
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  have hTol1 : 0 < 1 - certGloCoreRelTol := by linarith [certGloCoreRelTol_le_quarter]
  have hcEffPos : 0 < c_qRef_eff := mul_pos hTol1 hcCellPos
  let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
  have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
  have hNotStop : ¬ rStop jF (pathPrefix ω jF) := fun hF => by
    have hLe : prefixStop rStop ω ≤ j :=
      (firstFailure_le_iff (fun t => rStop t (pathPrefix ω t)) jF).mpr ⟨jF, le_rfl, hF⟩
    omega
  have hNotCore := hCovCore jF (pathPrefix ω jF) hNotStop
  have hNotExt := hCovExt jF (pathPrefix ω jF) hNotStop
  have hNotQ := hCovQ jF (pathPrefix ω jF) hNotStop
  have hNotRS := hCovRS jF (pathPrefix ω jF) hNotStop
  -- Unpack `ruleGloCore`, `ruleExtActual`, `ruleGloEgloRSWithOsc`:
  have hNotMacro : ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) :=
    fun h => hNotCore (Or.inl h)
  have hNotHS : ¬ ruleExtHighSlopeLineOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
    fun h => hNotExt (Or.inl h)
  have hNot4C : ¬ ruleExtFourCycle p.R0 jF (pathPrefix ω jF) :=
    fun h => hNotExt (Or.inr (Or.inl (Or.inl h)))
  have hNotHaz : ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 jF (pathPrefix ω jF) :=
    fun h => hNotExt (Or.inr (Or.inr (Or.inl h)))
  have hNotCone : ¬ ruleExtConeJump p.R0 jF (pathPrefix ω jF) :=
    fun h => hNotExt (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hNotGrz : ¬ ruleExtBand2CornerGrazing hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
    fun h => hNotExt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hNotSub : ¬ ruleExtBand2SubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
    fun h => hNotExt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have hNotB1Live : ¬ ruleExtBand1LiveOpen hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) :=
    fun h => hNotRS (Or.inl (Or.inl h))
  have hNotGrzLive : ¬ ruleExtBand2CornerGrazingLive hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) :=
    fun h => hNotRS (Or.inl (Or.inr h))
  -- Core deterministic consequences (`hNotEmpty`, `hNotSlack`, `hNotB2Line`):
  have hNotEmpty : ¬ ruleGloOpenLower spec concreteEmptyThresh jF (pathPrefix ω jF) :=
    not_ruleGloOpenLower_of_not_gloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      (fun k hk c' hc' => (hActBase k hk c' hc').2.2) jF (pathPrefix ω jF) hNotCore
  have hNotSlack : ¬ ruleGloBand1Slack spec jF (pathPrefix ω jF) :=
    not_ruleGloBand1Slack_of_not_gloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      (fun k hk c' hc' => (hActBase k hk c' hc').2.2) hTgtLt1 hLineSum jF (pathPrefix ω jF) hNotCore
  have hNotB2Line : ¬ ruleExtBand2LineBound spec p.R0 RB2 ((21 / 10 : ℝ) * 165000) jF (pathPrefix ω jF) :=
    not_ruleExtBand2Parts_implies_not_ruleExtBand2LineBound hn3 p.R0 M_dir RB2 p.R0_pos hcCellPos hcCellPos
      hCalGraz hGeomAll
      (fun k hk c' hc' =>
        ⟨by
          unfold concreteQRef concreteQRefGen concreteQHatGen
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hActBase k hk c' hc').1 (Real.exp_pos _).le,
         (hActBase k hk c' hc').2.1⟩)
      hNotMacro hNotGrz hNotSub
  -- State invariants (`hNotAb`, `hDisj`) from `0 < μ.prob ω`:
  have hNotAb : st.aborted = false := by
    have hEq := prefixStop_or_ruleStateAborted_eq_of_prob_pos spec rStop
      (fun k pref hN => not_ruleGloOpenLower_of_not_gloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
        (fun t ht c' hc' => (hActBase t ht c' hc').2.2) k pref (hCovCore k pref hN)) ω hProb
    have hjI' : j < prefixStop (orFailureRule rStop ruleStateAborted) ω := by rwa [hEq]
    have hNotR' : ¬ orFailureRule rStop ruleStateAborted jF (pathPrefix ω jF) := fun hF => by
      have hLe : prefixStop (orFailureRule rStop ruleStateAborted) ω ≤ j :=
        (firstFailure_le_iff (fun t => orFailureRule rStop ruleStateAborted t (pathPrefix ω t)) jF).mpr ⟨jF, le_rfl, hF⟩
      omega
    have hNotAb' : ¬ ruleStateAborted jF (pathPrefix ω jF) := fun h => hNotR' (Or.inr h)
    unfold ruleStateAborted at hNotAb'; rw [hPtJ] at hNotAb'; exact Bool.eq_false_iff.mpr hNotAb'
  have hDisj : Disjoint st.openSet st.placed :=
    ((fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j hj.le).2.1
  have hNonempty : ∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0 := by
    intro c' hc' h0; apply hNotEmpty
    refine ⟨hj, c', hc', ?_⟩; rw [hPtJ, h0, Nat.cast_zero]; unfold concreteEmptyThresh; norm_num
  have hQGe : ∀ c' ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c').card : ℝ) := by
    intro c' hc'
    have hAbs : |((st.openSet ∩ spec.cellPts c').card : ℝ) -
        concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c'| ≤
        certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c' := by
      by_contra hGt; push Not at hGt; exact hNotMacro ⟨hj, c', hc', by rw [hPtJ]; exact hGt⟩
    have hQRefGe := (hActBase j hj c' hc').2.1
    have hLo := (abs_le.mp hAbs).1
    dsimp only [Q_min, c_qRef_eff]
    nlinarith [hLo, hQRefGe, certGloCoreRelTol_le_quarter, Real.rpow_pos_of_pos hnPos (1 + (96 / 100 : ℝ) * certEps0)]
  have hOpenLo : ∀ c' ∈ spec.A_cur j,
      (1 / 2 : ℝ) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c' ≤
        ((st.openSet ∩ spec.cellPts c').card : ℝ) := by
    intro c' hc'
    have hAbs : |((st.openSet ∩ spec.cellPts c').card : ℝ) -
        concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c'| ≤
        certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c' := by
      by_contra hGt; push Not at hGt; exact hNotMacro ⟨hj, c', hc', by rw [hPtJ]; exact hGt⟩
    have hQRef0 : 0 ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c' :=
      le_trans (by norm_num) (hActBase j hj c' hc').2.2
    nlinarith [(abs_le.mp hAbs).1, certGloCoreRelTol_le_quarter, hQRef0]
  have hColHit : ∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet → u ≠ v →
      RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c')
        (st.openSet ∩ primLinePts u v) ≤ p_col_max := by
    intro u v _ _ huv hHS
    have hC := not_ruleExtHighSlopeLineOpen_implies_colHit_le hn p.R0 M_dir RB2 hRB2Pos p.C0 165000 p.eta1
      hcCellPos (mul_pos hcEffPos (Real.rpow_pos_of_pos hnPos _)) jF hj (pathPrefix ω jF) hNotCore hNotHS
      (fun c hc => (hActBase j hj c hc).1)
      (fun c hc => by
        have h1 := (hActBase j hj c hc).2.1
        rw [certScheduleBaseActual_uMax] at h1
        have hPowPos := Real.rpow_pos_of_pos hnPos (1 + (96 / 100 : ℝ) * certEps0)
        have h96 : (96 / 100 : ℝ) = 24 / 25 := by norm_num
        rw [h96] at h1 hPowPos
        have hTolLe1 : 1 - certGloCoreRelTol ≤ 1 := by linarith only [certGloCoreRelTol_pos]
        dsimp only [p, RB2, jF, c_qRef_eff]
        calc (1 - certGloCoreRelTol) * c_cell * (n : ℝ) ^ (1 + (24 / 25 : ℝ) * certEps0)
            ≤ 1 * c_cell * (n : ℝ) ^ (1 + (24 / 25 : ℝ) * certEps0) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTolLe1 hcCellPos.le) hPowPos.le
          _ = c_cell * (n : ℝ) ^ (1 + (24 / 25 : ℝ) * certEps0) := by ring
          _ ≤ _ := h1)
      huv hHS
    dsimp only at hC; rw [hPtJ] at hC
    have hSpecEq : spec = concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1 := by
      dsimp only [spec, p]; rw [certScheduleBaseActual_uMax]
    rw [hSpecEq]
    refine le_trans hC ?_
    have hRB2PosR : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2Pos
    have hRB2LeNR : (RB2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hRB2LeN
    have h2DivGe2 : (2 : ℝ) ≤ 2 / (1 - certGloCoreRelTol) := by
      rw [le_div_iff₀ (by linarith only [certGloCoreRelTol_le_quarter])]
      linarith only [certGloCoreRelTol_pos]
    have hPart1 : 64 / (3 * c_cell) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / (n : ℝ) ^ 2) ≤
        2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32 / c_cell * ((n : ℝ) / ((RB2 : ℝ) * (n : ℝ) ^ 2)) := by
      have hInvLe : 1 / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) * (RB2 : ℝ)) := by
        rw [sq]; exact one_div_le_one_div_of_le (mul_pos hnPos hRB2PosR) (mul_le_mul_of_nonneg_left hRB2LeNR hnPos.le)
      have hSumLe : 2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / (n : ℝ) ^ 2 ≤ 3 * ((n : ℝ) / ((RB2 : ℝ) * (n : ℝ) ^ 2)) := by
        have hEq : 3 * ((n : ℝ) / ((RB2 : ℝ) * (n : ℝ) ^ 2)) = 3 / ((n : ℝ) * (RB2 : ℝ)) := by
          field_simp [hnPos.ne', hRB2PosR.ne']
        rw [hEq]; linarith only [hInvLe, show (3 : ℝ) / ((n : ℝ) * (RB2 : ℝ)) = 2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) * (RB2 : ℝ)) by ring]
      have hCLe : 64 / c_cell ≤ 2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32 / c_cell :=
        div_le_div_of_nonneg_right (by linarith only [h2DivGe2]) hcCellPos.le
      calc 64 / (3 * c_cell) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / (n : ℝ) ^ 2)
          ≤ 64 / (3 * c_cell) * (3 * ((n : ℝ) / ((RB2 : ℝ) * (n : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left hSumLe (by positivity)
        _ = (64 / c_cell) * ((n : ℝ) / ((RB2 : ℝ) * (n : ℝ) ^ 2)) := by field_simp [hcCellPos.ne']
        _ ≤ 2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32 / c_cell * ((n : ℝ) / ((RB2 : ℝ) * (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hCLe (by positivity)
    have hPart2 : 64 / 3 * (extMomentOrder n : ℝ) / (c_qRef_eff * (n : ℝ) ^ (1 + (24 / 25 : ℝ) * certEps0)) ≤
        2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16 / c_qRef_eff *
          ((extMomentOrder n : ℝ) / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := by
      have h96 : (24 / 25 : ℝ) = 96 / 100 := by norm_num
      rw [h96]
      have hEqL : 64 / 3 * (extMomentOrder n : ℝ) / (c_qRef_eff * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) =
          (64 / 3 / c_qRef_eff) * ((extMomentOrder n : ℝ) / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := by ring
      rw [hEqL]
      have hCLe : 64 / 3 / c_qRef_eff ≤ 2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16 / c_qRef_eff :=
        div_le_div_of_nonneg_right (by linarith only [h2DivGe2]) hcEffPos.le
      exact mul_le_mul_of_nonneg_right hCLe (by positivity)
    dsimp only [p_col_max]; linarith only [hPart1, hPart2]
  have hM4 : ∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet → u ≠ v →
      ((allFourCycleMidpoints p.R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc := by
    intro u v _ _ huv
    by_contra hGt; push Not at hGt; exact hNot4C ⟨u, v, huv, by rw [hPtJ]; exact hGt⟩
  have hCone : ∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet → u ≠ v →
      RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      ∀ d : PaperBand1DirIdx p.R0,
        let l := band1LineOfPtDir d u
        (((st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept) ∩
          geometricBlocked st.placed v).card : ℝ) ≤ 1 + M_cone := by
    intro u v _ hvO huv hHS d l
    have hvNotL : v ∉ latticeLinePts l.dir l.toLatticeIntercept :=
      not_mem_band1Line_of_highSlope hRB2GeR0 huv hHS d
    have hG := card_line_geomBlocked_le_of_not_coneJump l.dir_ne_zero l.toLatticeIntercept
      (Finset.Subset.refl _) hNotCone (w := v) (by rw [hPtJ]; exact hvO) (Or.inl hvNotL)
    dsimp only at hG; rw [hPtJ] at hG; exact hG
  have hSlackAll : ∀ l : PaperBand1LineIdx n p.R0, (st.lineState l).1 < 2 →
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate j l ∧
      spec.targetRate j l ≤ 1 ∧
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1 := by
    intro l hlLt2
    have hHitLe : realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate j l := by
      by_contra hGt; push Not at hGt
      exact hNotSlack ⟨hj, l, by rw [hPtJ]; exact hlLt2, Or.inl (by rw [hPtJ]; exact hGt)⟩
    have hTgtLt := hTgtLt1 j hj l
    exact ⟨hHitLe, hTgtLt.le, lt_of_le_of_lt hHitLe hTgtLt⟩
  have hSlAll : ∀ u ∈ st.openSet,
      band2DelProb spec j st u ≤ spec.hLowMax j ∧
      (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
      band2DelProb spec j st u + band3DelProb spec j st u ≤ egloRSHslMax p.C0 p.eta1 n ∧
      pThinOfState spec j st u ≤ egloRSPthinMax p.C0 p.eta1 n := by
    intro u huO
    have hB2Lt := not_ruleExtBand2_implies_band2DelProb_lt_hLowMax (by omega : 1 < n) p.R0 M_dir RB2
      p.C0_pos huMaxPos p.eta1_pos jF hj (pathPrefix ω jF) hNotB2Line hNotHaz u
    dsimp only at hB2Lt; rw [hPtJ] at hB2Lt
    have hB2NN : 0 ≤ band2DelProb spec j st u :=
      (realHitProb_bounds (spec.A_cur j) (spec.pCell j) _ _ (spec.hp0 j) (spec.hpSum j).le).1
    have hPSubLe : spec.pSub j u ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
      concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le u
    have hLowEq : spec.hLowMax j = 20 * p.C0 * 165000 * p.eta1 * (Real.log (n : ℝ) / (n : ℝ)) := by
      change concreteHLowMax p.C0 165000 p.eta1 n j = _; unfold concreteHLowMax; ring
    have hLowPlusSub : spec.hLowMax j + spec.pSub j u ≤ egloRSPthinMax p.C0 p.eta1 n := by
      unfold egloRSPthinMax; rw [hLowEq]; linarith
    have hThinLe : pThinOfState spec j st u ≤ egloRSPthinMax p.C0 p.eta1 n := by
      unfold pThinOfState
      split_ifs
      · refine le_trans (min_le_right _ _) (max_le (by unfold egloRSPthinMax certAlphaDiscDerivMax; positivity) ?_)
        have hMax : max 0 (spec.hLowMax j - band2DelProb spec j st u) ≤ spec.hLowMax j :=
          max_le (by rw [hLowEq]; positivity) (by linarith)
        linarith
      · unfold egloRSPthinMax certAlphaDiscDerivMax; positivity
    have hB3Pt := hStk.hB3Pt j hj ω hjI u huO
    have hDerivLe := concreteAlphaDiscDerivGen_le_const hn3 p.R0 M_dir RB2 hj.le u
    have hEClockLe : egloEClock p n j ≤ (n : ℝ) ^ (-(p.eta1 / 8)) :=
      (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1
    have hB3ErrLe : C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j ≤
        Real.log (n : ℝ) / (n : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hEClockLe (by positivity)) hδYLeLog
    have hB3Le : band3DelProb spec j st u ≤ (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by
      have h1 := (abs_le.mp hB3Pt).2
      have h2 := mul_le_mul_of_nonneg_right hDerivLe (div_nonneg hLogPos.le hnPos.le)
      linarith
    have hB23Le : band2DelProb spec j st u + band3DelProb spec j st u ≤ egloRSHslMax p.C0 p.eta1 n := by
      change band2DelProb spec j st u < spec.hLowMax j at hB2Lt
      unfold egloRSHslMax; rw [hLowEq] at hB2Lt; linarith
    exact ⟨hB2Lt.le, by linarith, hB23Le, hThinLe⟩
  -- Live-cell `cellAffected` Chernoff bound!
  have hCellAffBad : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, paperRefinedCellIsLive p.R0 c →
      j ≤ paperRefinedCellExitTick n p.R0 c →
      let qNext := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c
      μ.condExp ℱ j (fun ω' =>
        if egloRSBaff p.R0 M_dir p.C0 p.eta1 n <
            ((cellAffectedSet st (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)
              (paperRefinedCellPts hn p.R0 M_dir c)).card : ℝ) / qNext
        then (1 : ℝ) else 0) ω ≤ 2 * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
    intro c hcFin hcLive hjEx qNext
    have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
      have hLe : μ.prob ω ≤ μ.fiberProb ℱ j ω := by
        unfold FinProbSpace.fiberProb
        have hT : μ.prob ω = if ℱ.hist j ω = ℱ.hist j ω then μ.prob ω else 0 := by simp
        rw [hT]; exact Finset.single_le_sum (f := fun ω' => if ℱ.hist j ω' = ℱ.hist j ω then μ.prob ω' else 0)
          (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
      linarith
    set qCur := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c
    have hqCurGe : Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤ qCur :=
      hQSlMin c hcLive j hj.le hjEx
    have hqCurPos : 0 < qCur := Real.exp_pos _
    have hqMinPos : 0 < Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) := Real.exp_pos _
    have hStepLe2 : qCur / qNext ≤ 2 := by
      have hΔ := concreteAlphaTotGen_step_le hn3 p.R0 M_dir RB2 (C0 := p.C0) (uMax := p.uMax) (eta1 := p.eta1) hj.le c
      have hΔExactLe : (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c -
        concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c) * Real.log (n : ℝ) ≤
          egloRSDeltaMax p.C0 p.eta1 n := by
        have hLipN : certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ certAlphaDiscStepLip :=
          div_le_self (by unfold certAlphaDiscStepLip; norm_num) (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
        have h1 : (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) *
            (Real.log (n : ℝ) / (n : ℝ)) ≤ egloRSDeltaMax p.C0 p.eta1 n := by
          unfold egloRSDeltaMax; rw [certScheduleBaseActual_uMax]
          exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hLogPos.le hnPos.le)
        exact le_trans hΔ h1
      have hΔLe1 : (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c -
        concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c) * Real.log (n : ℝ) ≤ 1 := by
        have h2 : 0 ≤ egloRSDeltaMax p.C0 p.eta1 n := by unfold egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
        linarith only [hΔExactLe, hDel3, h2]
      have hRat := (concreteQSlHatGen_step_ratio_le hn3 p.R0 M_dir RB2 hC00 huMax0 hEta0 j c hΔLe1).2.2.2.2.2
      dsimp only at hRat
      linarith only [hRat, hΔExactLe, hDel3]
    have hVirtRate : ∀ l : PaperBand1LineIdx n p.R0, pVirtOfState spec j st l ≤ certBand1RateConst / (n : ℝ) := fun l => by
      have h1 : pVirtOfState spec j st l ≤ spec.targetRate j l := by
        unfold pVirtOfState
        by_cases hlt2 : (st.lineState l).1 < 2
        · simp only [hlt2, ↓reduceIte]
          set pR := realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l)
          have hS := hSlackAll l hlt2
          have hpR0 : 0 ≤ pR :=
            (realHitProb_bounds (spec.A_cur j) (spec.pCell j) _ _ (spec.hp0 j) (spec.hpSum j).le).1
          have h1Sub : 0 < 1 - pR := by linarith [hS.2.2]
          unfold virtualHitProb
          have hpRNe1 : pR ≠ 1 := hS.2.2.ne
          simp only [hpRNe1, ↓reduceIte]
          refine le_trans (min_le_right _ _) (max_le (by linarith [hS.1]) ?_)
          rw [div_le_iff₀ h1Sub]
          nlinarith only [hS.2.1, hpR0]
        · simp only [hlt2, ↓reduceIte]
          exact band1BlockTargetRate_nonneg_sd M_dir n j l.dir _
      exact le_trans h1 (concreteTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le l)
    have hOpenCellLe : ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ≤ ((n : ℝ) ^ 2) * qCur := by
      have hcQSmall : 3 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have h1 := hTolCal j hj
        have hPowLe : (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) ≤ 1 :=
          pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hTol0 : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_nonneg
        nlinarith only [h1, hPowLe, hTol0, certGloCoreRelTol_le_quarter]
      have hC := eglo_openC_le_of_not_egloQ p hn3 M_dir RB2 (egloCQ_pos p q (by omega)).le hScaleSum
        jF (pathPrefix ω jF) hNotQ hcQSmall c hcFin hcLive hjEx
      dsimp only at hC; rw [hPtJ] at hC; exact hC
    have hB3Cap : ∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
        (band3CollinearPairs RB2 w st.placed (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) : ℝ) ≤
        (7680001 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * ((n : ℝ) * Real.log (n : ℝ))) * qCur := by
      intro _ _ w hw
      have hwO : w ∈ st.openSet := (Finset.mem_inter.mp hw).1
      have hEClockLe : egloEClock p n j ≤ (n : ℝ) ^ (-(p.eta1 / 8)) :=
        (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1
      have hEpsJ : (Fintype.card (Band1StateSig p.R0) : ℝ) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        calc _ ≤ (Fintype.card (Band1StateSig p.R0) : ℝ) *
              (C_stk * (Real.log (n : ℝ)) ^ A_stk * ((n : ℝ) ^ (-(p.eta1 / 8)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEClockLe (by positivity)) (Nat.cast_nonneg _)
          _ ≤ 1 := hEps1Le1
      exact eglo_hB3Cap_of_hStkS3 hn3 hRB2Pos hj.le st c w hEpsJ
        (fun c₁ hc₁ σ₂ => hStk.hStkS3 j hj ω hjI c₁ c hc₁ hcFin hcLive hjEx w hwO σ₂)
    -- Apply `concretePaperSpecFull_cellAffected_bad_prob_live_le`!
    have hB1NormGe : 48 * (n : ℝ) + 16 * (extMomentOrder n : ℝ) / qCur ≤ 49 * (n : ℝ) := by
      have h1 : 16 * (extMomentOrder n : ℝ) / qCur ≤ 16 * (extMomentOrder n : ℝ) /
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) hqMinPos hqCurGe
      linarith
    have hB2NormGe : (9 * p.C0 * p.eta1 * Real.log (n : ℝ)) *
        ((102 / 100 : ℝ) * band2Riccati 0 * (2 * (n : ℝ)) +
          (RB2 : ℝ) * (16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) +
            (extMomentOrder n : ℝ) / qCur))) ≤
        (20 * p.C0 * p.eta1 * band2Riccati 0 + 1) * ((n : ℝ) * Real.log (n : ℝ)) := by
      have h1 : (extMomentOrder n : ℝ) / qCur ≤ (extMomentOrder n : ℝ) /
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hqMinPos hqCurGe
      have hT1 : (9 * p.C0 * p.eta1 * Real.log (n : ℝ)) * ((102 / 100 : ℝ) * band2Riccati 0 * (2 * (n : ℝ))) ≤
          20 * p.C0 * p.eta1 * band2Riccati 0 * ((n : ℝ) * Real.log (n : ℝ)) := by
        have hRic0 : 0 ≤ band2Riccati 0 := by unfold band2Riccati; norm_num
        have hNN : 0 ≤ p.C0 * p.eta1 * band2Riccati 0 * ((n : ℝ) * Real.log (n : ℝ)) := by
          have := p.C0_pos.le; have := p.eta1_pos.le; positivity
        nlinarith [show (9 * p.C0 * p.eta1 * Real.log (n : ℝ)) * ((102 / 100 : ℝ) * band2Riccati 0 * (2 * (n : ℝ))) =
          (1836 / 100 : ℝ) * (p.C0 * p.eta1 * band2Riccati 0 * ((n : ℝ) * Real.log (n : ℝ))) by ring,
          show 20 * p.C0 * p.eta1 * band2Riccati 0 * ((n : ℝ) * Real.log (n : ℝ)) =
          20 * (p.C0 * p.eta1 * band2Riccati 0 * ((n : ℝ) * Real.log (n : ℝ))) by ring]
      have hT2 : (9 * p.C0 * p.eta1 * Real.log (n : ℝ)) *
          ((RB2 : ℝ) * (16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) +
            (extMomentOrder n : ℝ) / qCur))) ≤ (n : ℝ) * Real.log (n : ℝ) := by
        have h2 : (RB2 : ℝ) * (16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) +
            (extMomentOrder n : ℝ) / qCur)) * (9 * p.C0 * p.eta1 * Real.log (n : ℝ)) ≤
            (RB2 : ℝ) * (16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) +
              (extMomentOrder n : ℝ) / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))))) *
              (9 * p.C0 * p.eta1 * Real.log (n : ℝ)) := by
          have hC00 := p.C0_pos.le; have hE0 := p.eta1_pos.le
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (by norm_num)) (Nat.cast_nonneg _)) (by positivity)
        linarith [h2, hB2Sub]
      rw [mul_add]; linarith
    let B1_norm : ℝ := 49 * (n : ℝ)
    let B2_norm : ℝ := (20 * p.C0 * p.eta1 * band2Riccati 0 + 1) * ((n : ℝ) * Real.log (n : ℝ))
    let B3_norm : ℝ := 7680001 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * ((n : ℝ) * Real.log (n : ℝ))
    let M_v : ℝ := 2 * ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst)
    let M_t : ℝ := (20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) * ((n : ℝ) * Real.log (n : ℝ))
    let L_ch : ℝ := (Real.log (n : ℝ)) ^ 2
    have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hLogGe2]
    have hLogLeSq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe1]
    have h1LeSq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe1]
    have hBaffGe : 2 * (1 / qCur + 2 * (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * B1_norm +
        B2_norm + B3_norm + 2 * B1_norm * (2 * M_v + L_ch) + (2 * M_t + L_ch / qCur)) ≤
        egloRSBaff p.R0 M_dir p.C0 p.eta1 n := by
      have hInvQ : 1 / qCur + L_ch / qCur ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        have h1 : 1 / qCur ≤ 1 / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) :=
          div_le_div_of_nonneg_left zero_le_one hqMinPos hqCurGe
        have h2 : L_ch / qCur ≤ L_ch / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hqMinPos hqCurGe
        have h3 : 1 / qCur + L_ch / qCur ≤ (n : ℝ) := by dsimp only [L_ch]; linarith only [h1, h2, hInvLogQ]
        exact le_trans h3 (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1LeSq hnPos.le)
      have hT1 : 2 * (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * B1_norm ≤
          (2 * (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * 49) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        dsimp only [B1_norm]
        have hNN : 0 ≤ (2 * (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * 49) * (n : ℝ) := by positivity
        have hM1 := mul_le_mul_of_nonneg_left h1LeSq hNN
        linarith only [hM1, show 2 * (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (49 * (n : ℝ)) =
            (2 * (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * 49) * (n : ℝ) * 1 by ring]
      have hT2 : B2_norm ≤ (20 * p.C0 * p.eta1 * band2Riccati 0 + 1) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        dsimp only [B2_norm]
        have hRic0 : 0 ≤ band2Riccati 0 := by unfold band2Riccati; norm_num
        have hNN : 0 ≤ (20 * p.C0 * p.eta1 * band2Riccati 0 + 1) * (n : ℝ) := by positivity
        have hM2 := mul_le_mul_of_nonneg_left hLogLeSq hNN
        linarith only [hM2, show (20 * p.C0 * p.eta1 * band2Riccati 0 + 1) * ((n : ℝ) * Real.log (n : ℝ)) =
            (20 * p.C0 * p.eta1 * band2Riccati 0 + 1) * (n : ℝ) * Real.log (n : ℝ) by ring]
      have hT3 : B3_norm ≤ (7680001 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        dsimp only [B3_norm]
        have hNN : 0 ≤ (7680001 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) * (n : ℝ) := by positivity
        have hM3 := mul_le_mul_of_nonneg_left hLogLeSq hNN
        linarith only [hM3, show 7680001 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) =
            (7680001 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) * (n : ℝ) * Real.log (n : ℝ) by ring]
      have hT4 : 2 * B1_norm * (2 * M_v + L_ch) ≤
          (98 * (4 * ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst) + 1)) *
            (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        dsimp only [B1_norm, M_v, L_ch]
        have hR0 := certBand1RateConst_pos.le
        have hNN : 0 ≤ 98 * (4 * ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst)) * (n : ℝ) := by positivity
        have hM4 := mul_le_mul_of_nonneg_left h1LeSq hNN
        linarith only [hM4,
          show 2 * (49 * (n : ℝ)) * (2 * (2 * ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst)) + (Real.log (n : ℝ)) ^ 2) =
            98 * (4 * ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst)) * (n : ℝ) * 1 +
            98 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 by ring,
          show (98 * (4 * ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst) + 1)) *
              (n : ℝ) * (Real.log (n : ℝ)) ^ 2 =
            98 * (4 * ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst)) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 +
            98 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 by ring]
      have hT5 : 2 * M_t ≤ (2 * (20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax)) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        dsimp only [M_t]
        have hD0 : 0 ≤ certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; norm_num
        have hNN : 0 ≤ 2 * (20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) * (n : ℝ) := by positivity
        have hM5 := mul_le_mul_of_nonneg_left hLogLeSq hNN
        linarith only [hM5, show 2 * ((20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) * ((n : ℝ) * Real.log (n : ℝ))) =
            2 * (20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) * (n : ℝ) * Real.log (n : ℝ) by ring]
      unfold egloRSBaff egloRSBaffConst
      linarith only [hInvQ, hT1, hT2, hT3, hT4, hT5]
    have hMtGe : ((n : ℝ) ^ 2) * egloRSPthinMax p.C0 p.eta1 n ≤ M_t := by
      dsimp only [M_t]; unfold egloRSPthinMax
      rw [show ((n : ℝ) ^ 2) * ((20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) =
          (20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) * ((n : ℝ) * Real.log (n : ℝ)) by
        field_simp [hnPos.ne']]
    exact concretePaperSpecFull_cellAffected_bad_prob_live_le hn3 p.R0_pos hRB2GeR0 hRB2LeN hM hj rfl
      hC00 huMax0 hEta0 c hcFin hcLive hjEx ω hFib hNotAb hDisj hNonempty
      hNotB1Live hNotHaz (by dsimp only [p]; rw [certScheduleBaseActual_uMax]; exact hNotSub) hNotGrzLive
      (R1_max := certBand1RateConst / (n : ℝ))
      (P_thin_max := egloRSPthinMax p.C0 p.eta1 n)
      (B1_norm := B1_norm) (B2_norm := B2_norm) (B3_norm := B3_norm)
      (M_v := M_v) (M_t := M_t) (L_ch := L_ch) (B_aff := egloRSBaff p.R0 M_dir p.C0 p.eta1 n)
      (div_nonneg certBand1RateConst_pos.le hnPos.le)
      (by unfold egloRSPthinMax certAlphaDiscDerivMax; positivity)
      (by dsimp only [B1_norm]; positivity)
      (by dsimp only [B3_norm]; positivity)
      (by dsimp only [M_v]; have := certBand1RateConst_pos.le; positivity)
      (by dsimp only [M_t]; unfold certAlphaDiscDerivMax; positivity)
      (sq_nonneg _)
      hStepLe2 hVirtRate (fun u hu => (hSlAll u (Finset.mem_inter.mp hu).1).2.2.2)
      hOpenCellLe hB3Cap hB1NormGe hB2NormGe hMvSub hMtGe hBaffGe
  exact ⟨hNotAb, hDisj, hNonempty, hQGe, hOpenLo, hColHit, hM4, hCone, hSlackAll, hSlAll, hCellAffBad⟩

/-! ### 4. Discharged Sub-Tails 1–3 (`band1LiveOpen`, `band2CornerGrazingLive`, `oscWeight`) -/

/-- Explicit vanishing tail bound for Sub-tail 1 (`ruleExtBand1LiveOpen`). -/
noncomputable def egloRSBand1LiveTailBound (R0 M_dir n : ℕ) : ℝ :=
  (2 * ((4 * R0 + 1 : ℕ) : ℝ) * (Fintype.card (PaperBand1DirIdx R0) : ℝ) *
    ((paperRefinedCellFinset R0 M_dir).card : ℝ) * Real.exp 1) *
    ((n : ℝ) ^ 2) * ((1 / 4 : ℝ) ^ extMomentOrder n)

lemma egloRSBand1LiveTailBound_nonneg (R0 M_dir n : ℕ) :
    0 ≤ egloRSBand1LiveTailBound R0 M_dir n := by
  unfold egloRSBand1LiveTailBound; positivity

theorem tendsto_egloRSBand1LiveTailBound_zero (R0 M_dir : ℕ) :
    Tendsto (egloRSBand1LiveTailBound R0 M_dir) atTop (nhds 0) :=
  tendsto_poly_mul_quarter_extMomentOrder_zero _ 2

/-- Explicit vanishing tail bound for Sub-tail 2 (`ruleExtBand2CornerGrazingLive`). -/
noncomputable def egloRSBand2GrazLiveTailBound (R0 M_dir n : ℕ) : ℝ :=
  (8 * ((paperRefinedCellFinset R0 M_dir).card : ℝ) * Real.exp 1) *
    ((n : ℝ) ^ 5) * ((1 / 4 : ℝ) ^ extMomentOrder n)

lemma egloRSBand2GrazLiveTailBound_nonneg (R0 M_dir n : ℕ) :
    0 ≤ egloRSBand2GrazLiveTailBound R0 M_dir n := by
  unfold egloRSBand2GrazLiveTailBound; positivity

theorem tendsto_egloRSBand2GrazLiveTailBound_zero (R0 M_dir : ℕ) :
    Tendsto (egloRSBand2GrazLiveTailBound R0 M_dir) atTop (nhds 0) :=
  tendsto_poly_mul_quarter_extMomentOrder_zero _ 5

/-- Explicit vanishing tail bound for Sub-tail 3 (`ruleGloOscWeight`). -/
noncomputable def egloRSOscWeightTailBound (p : ScheduleBase) (M_dir D₀ n : ℕ) : ℝ :=
  let C_idx : ℝ := 4 * (2 + 4 * ((D₀ : ℝ) ^ 2)) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)
  C_idx * ((n : ℝ) ^ 2) * Real.exp (-((n : ℝ) ^ ((50 / 100 : ℝ) * p.eta1))) +
  (4 * C_idx) * ((n : ℝ) ^ 3) * Real.exp (-((Real.log (n : ℝ)) ^ 2))

lemma egloRSOscWeightTailBound_nonneg (p : ScheduleBase) (M_dir D₀ n : ℕ) :
    0 ≤ egloRSOscWeightTailBound p M_dir D₀ n := by
  unfold egloRSOscWeightTailBound; positivity

theorem tendsto_egloRSOscWeightTailBound_zero (p : ScheduleBase) (M_dir D₀ : ℕ) :
    Tendsto (egloRSOscWeightTailBound p M_dir D₀) atTop (nhds 0) := by
  unfold egloRSOscWeightTailBound
  simpa only [add_zero] using
    (tendsto_poly_mul_exp_neg_rpow_zero _ 2 (mul_pos (by norm_num) p.eta1_pos)).add
      (tendsto_poly_mul_exp_neg_sq_log_zero _ 3)

set_option maxHeartbeats 1000000 in
/-- **DISCHARGED SUB-TAIL 1 (`ruleExtBand1LiveOpen`)** at `certScheduleBaseActual`! -/
theorem concretePaperSpecFull_band1LiveOpen_tail_discharged
    {n M_dir D₀ : ℕ} (hn3 : 3 ≤ n)
    {c_cell C_stk : ℝ} (hcCellPos : 0 < c_cell) (hCstk : 0 ≤ C_stk) (A_stk : ℕ)
    (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))))
    (hCovCore : ∀ k pref, ¬ rStop k pref →
      ¬ ruleGloCore (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k pref)
    (hCovExt : ∀ k pref, ¬ rStop k pref →
      ¬ ruleExtActual (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
          certScheduleBaseActual.C0 certScheduleBaseActual.eta1 rExtExtra k pref)
    (hStk : EgloRSDepth1StkBound hn3 M_dir (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ C_stk A_stk rStop)
    (hRB2GeR0 : certScheduleBaseActual.R0 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
    (hLipHalf : certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2)
    (hActBase : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k,
        c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
            (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
            certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k c ∧
        2 ≤ concreteQRef (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k c)
    (hPairCap :
      let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
      let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
      let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
      (Nat.floor (certMass * (n : ℝ)) : ℝ) *
        (((extMomentOrder n : ℝ) ^ 2) * ((2 + M_4cyc) / Q_min)) ≤ 1)
    (hδYHalf : 2 * (n : ℝ) *
      (C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) *
        ((n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 8)))) ≤ 1 / 2)
    (hPthinLe1 : egloRSPthinMax certScheduleBaseActual.C0 certScheduleBaseActual.eta1 n ≤ 1) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let rB1 := ruleExtBand1LiveOpen hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    μ.probOf (fun ω => prefixStop rB1 ω ≤ N ∧ prefixStop rB1 ω ≤ prefixStop rStop ω) ≤
      egloRSBand1LiveTailBound p.R0 M_dir n := by
  intro p hn N RB2 spec μ rB1
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hTol1 : 0 < 1 - certGloCoreRelTol := by linarith [certGloCoreRelTol_le_quarter]
  let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
  let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
  let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
  let δ_Y_max : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) *
    ((n : ℝ) ^ (-(p.eta1 / 8)))
  let rStop' := orFailureRule rStop ruleStateAborted
  have hStopEqPos : ∀ ω, 0 < μ.prob ω → prefixStop rStop' ω = prefixStop rStop ω := fun ω hPos =>
    prefixStop_or_ruleStateAborted_eq_of_prob_pos spec rStop
      (fun k pref hN => not_ruleGloOpenLower_of_not_gloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
        (fun t ht c' hc' => (hActBase t ht c' hc').2) k pref (hCovCore k pref hN)) ω hPos
  have hProbEq : μ.probOf (fun ω => prefixStop rB1 ω ≤ N ∧ prefixStop rB1 ω ≤ prefixStop rStop ω) =
      μ.probOf (fun ω => prefixStop rB1 ω ≤ N ∧ prefixStop rB1 ω ≤ prefixStop rStop' ω) := by
    unfold FinProbSpace.probOf
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hPos : 0 < μ.prob ω
    · simp only [hStopEqPos ω hPos]; split_ifs <;> rfl
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω); simp [h0]
  rw [hProbEq]
  have hStop'Le : ∀ ω, prefixStop rStop' ω ≤ prefixStop rStop ω := fun ω => by
    dsimp only [rStop']; rw [prefixStop_orFailureRule]; exact Nat.min_le_left _ _
  have hGoodAll : ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStop' ω →
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
      0 ≤ spec.hLowMax j ∧
      (∀ u, 0 ≤ spec.pSub j u ∧ spec.hLowMax j + spec.pSub j u ≤ 1) ∧
      (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
        ((allFourCycleMidpoints p.R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc) := by
    intro j hj ω hjI' st
    let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
    have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
    have hNotR' : ¬ rStop' jF (pathPrefix ω jF) := fun hF => by
      have hLe : prefixStop rStop' ω ≤ j := (firstFailure_le_iff _ jF).mpr ⟨jF, le_rfl, hF⟩; omega
    have hNotR : ¬ rStop jF (pathPrefix ω jF) := fun h => hNotR' (Or.inl h)
    have hNotAb : st.aborted = false := by
      have hN : ¬ ruleStateAborted jF (pathPrefix ω jF) := fun h => hNotR' (Or.inr h)
      unfold ruleStateAborted at hN; rw [hPtJ] at hN; exact Bool.eq_false_iff.mpr hN
    have hNotMacro : ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) :=
      fun h => hCovCore jF (pathPrefix ω jF) hNotR (Or.inl h)
    have hNot4C : ¬ ruleExtFourCycle p.R0 jF (pathPrefix ω jF) :=
      fun h => hCovExt jF (pathPrefix ω jF) hNotR (Or.inr (Or.inl (Or.inl h)))
    refine ⟨hNotAb, fun c hc => ?_,
      by
        change 0 ≤ concreteHLowMax p.C0 p.uMax p.eta1 n j
        unfold concreteHLowMax
        have h1 := p.C0_pos.le
        have h2 := p.eta1_pos.le
        have h3 : (0 : ℝ) ≤ p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
        positivity,
      fun u => ⟨concretePSubGen_nonneg _ _ _ _ hn p.R0 M_dir RB2 j u, ?_⟩,
      fun u _ v _ huv => by by_contra hGt; push Not at hGt; exact hNot4C ⟨u, v, huv, by rw [hPtJ]; exact hGt⟩⟩
    · have hAbs : |((st.openSet ∩ spec.cellPts c).card : ℝ) -
          concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c| ≤
          certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c := by
        by_contra hGt; push Not at hGt; exact hNotMacro ⟨hj, c, hc, by rw [hPtJ]; exact hGt⟩
      have hQRefGe := (hActBase j hj c hc).1
      dsimp only [Q_min, c_qRef_eff]
      nlinarith [(abs_le.mp hAbs).1, hQRefGe, certGloCoreRelTol_le_quarter,
        Real.rpow_pos_of_pos hnPos (1 + (96 / 100 : ℝ) * certEps0)]
    · have hPSub : spec.pSub j u ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
        concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le u
      have hLowEq : spec.hLowMax j = 20 * p.C0 * 165000 * p.eta1 * (Real.log (n : ℝ) / (n : ℝ)) := by
        change concreteHLowMax p.C0 165000 p.eta1 n j = _; unfold concreteHLowMax; ring
      unfold egloRSPthinMax at hPthinLe1
      linarith
  have hMain := concretePaperSpecFull_band1LiveOpen_firstFailure_tail hn3 p.R0 M_dir RB2 hRB2GeR0
    p.C0 p.uMax p.eta1 rStop' (Q_min := Q_min) (M_4cyc := M_4cyc) (E_b3 := 1)
    (mul_pos (mul_pos hTol1 hcCellPos) (Real.rpow_pos_of_pos hnPos _))
    (Real.rpow_nonneg hnPos.le _) Real.exp_one_lt_three.le hPairCap hGoodAll
    (fun k hk c hcFin hcLive hkEx =>
      concretePaperSpecFull_hHazTrack_band1LiveOpen hn3 p.R0 M_dir RB2
        (C0 := p.C0) (uMax := p.uMax) (eta1 := p.eta1) (δ_Y := δ_Y_max)
        hδYHalf hLipHalf rStop'
        (fun j hj ω hjI' u huO => by
          have h1 := hStk.hB3Pt j hj ω (lt_of_lt_of_le hjI' (hStop'Le ω)) u huO
          have hE := (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1
          exact le_trans h1 (mul_le_mul_of_nonneg_left hE (by positivity)))
        k hk c hcFin hcLive hkEx)
  refine le_trans hMain ?_
  have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have h2 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith
  have hLineCard := card_paperBand1LineIdx_le n p.R0
  have hLineR : (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) ≤
      (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (((4 * p.R0 + 1 : ℕ) : ℝ) * (n : ℝ)) := by
    have h1 : 4 * (p.R0 : ℝ) * (n : ℝ) + 1 ≤ ((4 * p.R0 + 1 : ℕ) : ℝ) * (n : ℝ) := by
      push_cast; nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    exact le_trans hLineCard (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
  have hProd : (N : ℝ) * (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) ≤
      (2 * ((4 * p.R0 + 1 : ℕ) : ℝ) * (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)) * ((n : ℝ) ^ 2) := by
    calc (N : ℝ) * (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ)
        ≤ (2 * (n : ℝ)) * ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (((4 * p.R0 + 1 : ℕ) : ℝ) * (n : ℝ))) :=
          mul_le_mul hNLe2n hLineR (Nat.cast_nonneg _) (by positivity)
      _ = (2 * ((4 * p.R0 + 1 : ℕ) : ℝ) * (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)) * ((n : ℝ) ^ 2) := by ring
  unfold egloRSBand1LiveTailBound
  dsimp only [N] at hProd
  have h1 := mul_le_mul_of_nonneg_right hProd
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg ((paperRefinedCellFinset p.R0 M_dir).card)) (Real.exp_pos 1).le)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (extMomentOrder n)))
  linarith only [h1,
    show ((Nat.floor (certMass * (n : ℝ)) : ℝ) * (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) *
      ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * Real.exp 1) * ((1 / 4 : ℝ) ^ extMomentOrder n) =
      ((Nat.floor (certMass * (n : ℝ)) : ℝ) * (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ)) *
      (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * Real.exp 1 * ((1 / 4 : ℝ) ^ extMomentOrder n)) by ring,
    show (2 * ((4 * p.R0 + 1 : ℕ) : ℝ) * (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) *
      ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * Real.exp 1) * ((n : ℝ) ^ 2) *
      ((1 / 4 : ℝ) ^ extMomentOrder n) =
      ((2 * ((4 * p.R0 + 1 : ℕ) : ℝ) * (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)) * ((n : ℝ) ^ 2)) *
      (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * Real.exp 1 * ((1 / 4 : ℝ) ^ extMomentOrder n)) by ring]

set_option maxHeartbeats 1000000 in
/-- **DISCHARGED SUB-TAIL 2 (`ruleExtBand2CornerGrazingLive`)** at `certScheduleBaseActual`! -/
theorem concretePaperSpecFull_band2CornerGrazingLive_tail_discharged
    {n M_dir D₀ : ℕ} (hn3 : 3 ≤ n)
    {c_cell C_stk : ℝ} (hcCellPos : 0 < c_cell) (hCstk : 0 ≤ C_stk) (A_stk : ℕ)
    (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))))
    (hCovCore : ∀ k pref, ¬ rStop k pref →
      ¬ ruleGloCore (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k pref)
    (hCovExt : ∀ k pref, ¬ rStop k pref →
      ¬ ruleExtActual (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
          certScheduleBaseActual.C0 certScheduleBaseActual.eta1 rExtExtra k pref)
    (hStk : EgloRSDepth1StkBound hn3 M_dir (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ C_stk A_stk rStop)
    (hRB2Pos : 1 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
    (hRB2GeR0 : certScheduleBaseActual.R0 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
    (hRB2LeN : Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) ≤ n)
    (hLipHalf : certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2)
    (hActBase : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k,
        c_cell * ((n : ℝ) ^ 2) ≤
          ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) *
          ∏ d : PaperBand1DirIdx certScheduleBaseActual.R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d.1 (c.band1Band d) ∧
        c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
            (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
            certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k c ∧
        2 ≤ concreteQRef (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k c)
    (hPairCap :
      let p := certScheduleBaseActual
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
      let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
      let p_col_max : ℝ := ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) *
          ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
        ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff) *
          ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))
      let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
      (Nat.floor (certMass * (n : ℝ)) : ℝ) *
        (((extMomentOrder n : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min)) ≤ 1)
    (hδYHalf : 2 * (n : ℝ) *
      (C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) *
        ((n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 8)))) ≤ 1 / 2)
    (hPthinLe1 : egloRSPthinMax certScheduleBaseActual.C0 certScheduleBaseActual.eta1 n ≤ 1) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let rGrz := ruleExtBand2CornerGrazingLive hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    μ.probOf (fun ω => prefixStop rGrz ω ≤ N ∧ prefixStop rGrz ω ≤ prefixStop rStop ω) ≤
      egloRSBand2GrazLiveTailBound p.R0 M_dir n := by
  intro p hn N RB2 spec μ rGrz
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hTol1 : 0 < 1 - certGloCoreRelTol := by linarith [certGloCoreRelTol_le_quarter]
  let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
  let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
  let p_col_max : ℝ := ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) *
      ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
    ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff) *
      ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))
  let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
  let δ_Y_max : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) *
    ((n : ℝ) ^ (-(p.eta1 / 8)))
  have hδ0 : 0 ≤ δ_Y_max := by dsimp only [δ_Y_max]; positivity
  let rStop' := orFailureRule rStop ruleStateAborted
  have hStopEqPos : ∀ ω, 0 < μ.prob ω → prefixStop rStop' ω = prefixStop rStop ω := fun ω hPos =>
    prefixStop_or_ruleStateAborted_eq_of_prob_pos spec rStop
      (fun k pref hN => not_ruleGloOpenLower_of_not_gloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
        (fun t ht c' hc' => (hActBase t ht c' hc').2.2) k pref (hCovCore k pref hN)) ω hPos
  have hProbEq : μ.probOf (fun ω => prefixStop rGrz ω ≤ N ∧ prefixStop rGrz ω ≤ prefixStop rStop ω) =
      μ.probOf (fun ω => prefixStop rGrz ω ≤ N ∧ prefixStop rGrz ω ≤ prefixStop rStop' ω) := by
    unfold FinProbSpace.probOf
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hPos : 0 < μ.prob ω
    · simp only [hStopEqPos ω hPos]; split_ifs <;> rfl
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω); simp [h0]
  rw [hProbEq]
  have hStop'Le : ∀ ω, prefixStop rStop' ω ≤ prefixStop rStop ω := fun ω => by
    dsimp only [rStop']; rw [prefixStop_orFailureRule]; exact Nat.min_le_left _ _
  have hGoodAll : ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStop' ω →
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
      (∀ u, spec.pSub j u ≤ 1) ∧
      (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
        RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
          (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
      (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
        ((allFourCycleMidpoints p.R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc) := by
    intro j hj ω hjI' st
    let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
    have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
    have hNotR' : ¬ rStop' jF (pathPrefix ω jF) := fun hF => by
      have hLe : prefixStop rStop' ω ≤ j := (firstFailure_le_iff _ jF).mpr ⟨jF, le_rfl, hF⟩; omega
    have hNotR : ¬ rStop jF (pathPrefix ω jF) := fun h => hNotR' (Or.inl h)
    have hNotAb : st.aborted = false := by
      have hN : ¬ ruleStateAborted jF (pathPrefix ω jF) := fun h => hNotR' (Or.inr h)
      unfold ruleStateAborted at hN; rw [hPtJ] at hN; exact Bool.eq_false_iff.mpr hN
    have hNotCore := hCovCore jF (pathPrefix ω jF) hNotR
    have hNotMacro : ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) :=
      fun h => hNotCore (Or.inl h)
    have hNotHS : ¬ ruleExtHighSlopeLineOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
      fun h => hCovExt jF (pathPrefix ω jF) hNotR (Or.inl h)
    have hNot4C : ¬ ruleExtFourCycle p.R0 jF (pathPrefix ω jF) :=
      fun h => hCovExt jF (pathPrefix ω jF) hNotR (Or.inr (Or.inl (Or.inl h)))
    refine ⟨hNotAb, fun c hc => ?_, fun u => ?_, fun u _ v _ huv hHS => ?_,
      fun u _ v _ huv => by by_contra hGt; push Not at hGt; exact hNot4C ⟨u, v, huv, by rw [hPtJ]; exact hGt⟩⟩
    · have hAbs : |((st.openSet ∩ spec.cellPts c).card : ℝ) -
          concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c| ≤
          certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c := by
        by_contra hGt; push Not at hGt; exact hNotMacro ⟨hj, c, hc, by rw [hPtJ]; exact hGt⟩
      have hQRefGe := (hActBase j hj c hc).2.1
      dsimp only [Q_min, c_qRef_eff]
      nlinarith [(abs_le.mp hAbs).1, hQRefGe, certGloCoreRelTol_le_quarter,
        Real.rpow_pos_of_pos hnPos (1 + (96 / 100 : ℝ) * certEps0)]
    · have hPSub : spec.pSub j u ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
        concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le u
      have hLowNN : 0 ≤ 20 * p.C0 * 165000 * p.eta1 * (Real.log (n : ℝ) / (n : ℝ)) := by
        have := p.C0_pos.le; have := p.eta1_pos.le; positivity
      unfold egloRSPthinMax at hPthinLe1; linarith
    · have hC := not_ruleExtHighSlopeLineOpen_implies_colHit_le hn p.R0 M_dir RB2 hRB2Pos p.C0 165000 p.eta1
        hcCellPos (mul_pos (mul_pos hTol1 hcCellPos) (Real.rpow_pos_of_pos hnPos _)) jF hj (pathPrefix ω jF)
        hNotCore hNotHS (fun c hc => (hActBase j hj c hc).1)
        (fun c hc => by
          have h1 := (hActBase j hj c hc).2.1
          rw [certScheduleBaseActual_uMax] at h1
          have hPowPos := Real.rpow_pos_of_pos hnPos (1 + (96 / 100 : ℝ) * certEps0)
          have h96 : (96 / 100 : ℝ) = 24 / 25 := by norm_num
          rw [h96] at h1 hPowPos
          have hTolLe1 : 1 - certGloCoreRelTol ≤ 1 := by linarith only [certGloCoreRelTol_pos]
          dsimp only [p, RB2, jF, c_qRef_eff]
          calc (1 - certGloCoreRelTol) * c_cell * (n : ℝ) ^ (1 + (24 / 25 : ℝ) * certEps0)
              ≤ 1 * c_cell * (n : ℝ) ^ (1 + (24 / 25 : ℝ) * certEps0) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTolLe1 hcCellPos.le) hPowPos.le
            _ = c_cell * (n : ℝ) ^ (1 + (24 / 25 : ℝ) * certEps0) := by ring
            _ ≤ _ := h1)
        huv hHS
      dsimp only at hC; rw [hPtJ] at hC
      have hSpecEq : spec = concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1 := by
        dsimp only [spec, p]; rw [certScheduleBaseActual_uMax]
      rw [hSpecEq]
      refine le_trans hC ?_
      have hRB2PosR : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2Pos
      have hRB2LeN : (RB2 : ℝ) ≤ (n : ℝ) := by
        calc (RB2 : ℝ) ≤ (n : ℝ) ^ p.eta1 := Nat.floor_le (Real.rpow_nonneg hnPos.le _)
          _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
              (le_trans certScheduleBaseActual_eta1_le_small.1 (by norm_num))
          _ = (n : ℝ) := Real.rpow_one _
      have h2DivGe2 : (2 : ℝ) ≤ 2 / (1 - certGloCoreRelTol) := by
        rw [le_div_iff₀ hTol1]; linarith only [certGloCoreRelTol_pos]
      have hPart1 : 64 / (3 * c_cell) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / (n : ℝ) ^ 2) ≤
          2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32 / c_cell * ((n : ℝ) / ((RB2 : ℝ) * (n : ℝ) ^ 2)) := by
        have hInvLe : 1 / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) * (RB2 : ℝ)) := by
          rw [sq]; exact one_div_le_one_div_of_le (mul_pos hnPos hRB2PosR) (mul_le_mul_of_nonneg_left hRB2LeN hnPos.le)
        have hSumLe : 2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / (n : ℝ) ^ 2 ≤ 3 * ((n : ℝ) / ((RB2 : ℝ) * (n : ℝ) ^ 2)) := by
          have hEq : 3 * ((n : ℝ) / ((RB2 : ℝ) * (n : ℝ) ^ 2)) = 3 / ((n : ℝ) * (RB2 : ℝ)) := by
            field_simp [hnPos.ne', hRB2PosR.ne']
          rw [hEq]; linarith only [hInvLe, show (3 : ℝ) / ((n : ℝ) * (RB2 : ℝ)) = 2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) * (RB2 : ℝ)) by ring]
        have hCLe : 64 / c_cell ≤ 2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32 / c_cell :=
          div_le_div_of_nonneg_right (by linarith only [h2DivGe2]) hcCellPos.le
        calc 64 / (3 * c_cell) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / (n : ℝ) ^ 2)
            ≤ 64 / (3 * c_cell) * (3 * ((n : ℝ) / ((RB2 : ℝ) * (n : ℝ) ^ 2))) :=
              mul_le_mul_of_nonneg_left hSumLe (by positivity)
          _ = (64 / c_cell) * ((n : ℝ) / ((RB2 : ℝ) * (n : ℝ) ^ 2)) := by field_simp [hcCellPos.ne']
          _ ≤ 2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32 / c_cell * ((n : ℝ) / ((RB2 : ℝ) * (n : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hCLe (by positivity)
      have hPart2 : 64 / 3 * (extMomentOrder n : ℝ) / (c_qRef_eff * (n : ℝ) ^ (1 + (24 / 25 : ℝ) * certEps0)) ≤
          2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16 / c_qRef_eff *
            ((extMomentOrder n : ℝ) / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := by
        have h96 : (24 / 25 : ℝ) = 96 / 100 := by norm_num
        rw [h96]
        have hEqL : 64 / 3 * (extMomentOrder n : ℝ) / (c_qRef_eff * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) =
            (64 / 3 / c_qRef_eff) * ((extMomentOrder n : ℝ) / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := by ring
        rw [hEqL]
        have hCLe : 64 / 3 / c_qRef_eff ≤ 2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16 / c_qRef_eff :=
          div_le_div_of_nonneg_right (by linarith only [h2DivGe2]) (mul_pos hTol1 hcCellPos).le
        exact mul_le_mul_of_nonneg_right hCLe (by positivity)
      dsimp only [p_col_max]; linarith only [hPart1, hPart2]
  have hMain := concretePaperSpecFull_band2CornerGrazingLive_firstFailure_tail hn3 p.R0 M_dir RB2 p.R0_pos hRB2GeR0
    p.C0 p.uMax p.eta1 p.C0_pos.le (by rw [certScheduleBaseActual_uMax]; norm_num) p.eta1_pos.le certScheduleBaseActual_band2_budget_sharp
    rStop' (Q_min := Q_min) (p_col_max := p_col_max) (M_4cyc := M_4cyc) (E_b3 := 1)
    (mul_pos (mul_pos hTol1 hcCellPos) (Real.rpow_pos_of_pos hnPos _))
    (by dsimp only [p_col_max, c_qRef_eff]; positivity)
    (Real.rpow_nonneg hnPos.le _) Real.exp_one_lt_three.le hPairCap hGoodAll
    (extHLo hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 δ_Y_max)
    (fun j _ u => extHLo_nonneg hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 δ_Y_max j u)
    (fun j hj u => extHLo_le_max hn3 p.R0 M_dir RB2 hδ0 hj u)
    (fun j hj ω hjI' u huO => extHLo_le_band3_add_pSubLive hn p.R0 M_dir RB2 j _ u
      (le_trans (hStk.hB3Pt j hj ω (lt_of_lt_of_le hjI' (hStop'Le ω)) u huO)
        (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))))
    (fun j hj c _ hcLive hjEx z hz =>
      concretePaperSpecFull_hCancel_live_of_pointwiseY hn3 p.R0 M_dir RB2
        (C0 := p.C0) (uMax := p.uMax) (eta1 := p.eta1) hδYHalf hLipHalf j hj c hcLive hjEx z hz)
  refine le_trans hMain ?_
  have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have h2 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith
  have hRB2Sq : (RB2 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hRB2LeN) 2
  have hProd : (N : ℝ) * ((n : ℝ) ^ 2) * (4 * ((RB2 : ℝ) ^ 2)) ≤ 8 * ((n : ℝ) ^ 5) := by
    calc (N : ℝ) * ((n : ℝ) ^ 2) * (4 * ((RB2 : ℝ) ^ 2))
        ≤ (2 * (n : ℝ)) * ((n : ℝ) ^ 2) * (4 * ((n : ℝ) ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hNLe2n (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hRB2Sq (by norm_num)) (by positivity) (by positivity)
      _ = 8 * ((n : ℝ) ^ 5) := by ring
  unfold egloRSBand2GrazLiveTailBound
  dsimp only [N] at hProd
  have h1 := mul_le_mul_of_nonneg_right hProd
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg ((paperRefinedCellFinset p.R0 M_dir).card)) (Real.exp_pos 1).le)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (extMomentOrder n)))
  linarith only [h1,
    show ((Nat.floor (certMass * (n : ℝ)) : ℝ) * ((n : ℝ) ^ 2) * (4 * ((RB2 : ℝ) ^ 2)) *
      ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * Real.exp 1) * ((1 / 4 : ℝ) ^ extMomentOrder n) =
      ((Nat.floor (certMass * (n : ℝ)) : ℝ) * ((n : ℝ) ^ 2) * (4 * ((RB2 : ℝ) ^ 2))) *
      (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * Real.exp 1 * ((1 / 4 : ℝ) ^ extMomentOrder n)) by ring,
    show (8 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * Real.exp 1) * ((n : ℝ) ^ 5) *
      ((1 / 4 : ℝ) ^ extMomentOrder n) =
      (8 * ((n : ℝ) ^ 5)) *
      (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * Real.exp 1 * ((1 / 4 : ℝ) ^ extMomentOrder n)) by ring]

set_option maxHeartbeats 1200000 in
/-- **DISCHARGED SUB-TAIL 3 (`ruleGloOscWeight`)** at `certScheduleBaseActual`!
    Returns `∃ N_oscW`, so for all `n ≥ N_oscW` the first-failure probability of `ruleGloOscWeight`
    is bounded by `egloRSOscWeightTailBound certScheduleBaseActual M_dir D₀ n → 0`! -/
theorem concretePaperSpecFull_oscWeight_tail_discharged
    {M_dir D₀ : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir) (hD₀ : 0 < D₀)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    {N_qSl : ℕ} (hNqSl3 : 3 ≤ N_qSl)
    (hQSlLive : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let p := certScheduleBaseActual
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c)
    (C_stk : ℝ) (hCstk : 0 ≤ C_stk) (A_stk : ℕ) :
    let p := certScheduleBaseActual
    ∃ N_oscW : ℕ, 3 ≤ N_oscW ∧ ∀ n ≥ N_oscW, ∀ (hn3 : 3 ≤ n),
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      ∀ (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtActual hn p.R0 M_dir RB2 p.C0 p.eta1 rExtExtra k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloEgloRSWithOsc p hn M_dir RB2 D₀ (egloCR n) (egloCS p q n) k pref) →
        EgloRSDepth1StkBound hn3 M_dir RB2 D₀ C_stk A_stk rStop →
        let rOsc := ruleGloOscWeight p hn M_dir RB2 D₀
        μ.probOf (fun ω => prefixStop rOsc ω ≤ N ∧ prefixStop rOsc ω ≤ prefixStop rStop ω) ≤
          egloRSOscWeightTailBound p M_dir D₀ n := by
  intro p
  have hC00 := p.C0_pos.le
  have hEtaPos := p.eta1_pos
  have hEtaSmall := certScheduleBaseActual_eta1_le_small
  obtain ⟨c_cell, C_area, hcCellPos, _, N_cal, hNcal3, hCal⟩ :=
    exists_N_egloRS_base_calibrations hM hDiv80k hD₀ hMSize q hNqSl3 hQSlLive C_stk hCstk A_stk
  -- Additional thresholds strictly for `hDampLog`, `hBias`, `hRatio` of `oscWeight`:
  let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
  let C_aff : ℝ := egloRSBaffConst p.R0 M_dir p.C0 p.eta1
  let C_A_osc : ℝ := 2 * (D_r * certBand1RateConst +
      20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + 1)
  let C_den : ℝ := 2 * (20 * C_aff * C_A_osc + 2 * C_aff)
  obtain ⟨N_damp, _, hNdamp⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 16 * ((20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) *
      (D_r * certBand1RateConst + 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + 1) +
      certAlphaDiscStepLip / 2)) (δ := (1 : ℝ)) zero_lt_one 2
  obtain ⟨N_stk4, _, hNstk4⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 16 * C_stk) (δ := p.eta1 / 8) (by positivity) (A_stk + 1)
  obtain ⟨N_bias, _, hNbias⟩ := exists_N_poly_mul_exp_neg_sq_log_le_one 768 7
  obtain ⟨N_rat, _, hNrat⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (64 / 3 : ℝ) * C_den) (δ := (435 / 1000 : ℝ) * p.eta1) (by positivity) 2
  let N_oscW : ℕ := max N_cal (max (max N_damp N_stk4) (max N_bias N_rat))
  refine ⟨N_oscW, le_trans hNcal3 (le_max_left _ _), fun n hnGe hn3 => ?_⟩
  have hn : 0 < n := by omega
  have hnCal : N_cal ≤ n := le_trans (le_max_left _ _) hnGe
  have hnDamp : N_damp ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe))
  have hnStk4 : N_stk4 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe))
  have hnBias : N_bias ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hnRat : N_rat ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases hCal n hnCal hn with ⟨hBase1, hBase2, hBase3, hOscN⟩
  rcases hBase1 with ⟨hRB2Pos, hRB2GeR0, hRB2LeN, hRB2Lo, hRB2Hi, hLogGe2, hmPos, hMLeN,
    hMGePow, hMLe2Pow, hScaleLe4, _, hnSize, _⟩
  rcases hBase2 with ⟨hQSlN, hActN, hTgtLt1, hLineSum, hGeomN, _, hScaleSumN, _, hTolCalN⟩
  rcases hBase3 with ⟨hGrazN, _, ⟨hδYHalf, hδYLeLog, _, hEps1Le1⟩,
    ⟨hDel3, hPthinLe1, hB1Sub, hB2Sub, hMvSub, hInvLogQ⟩⟩
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  intro hn' N RB2 spec μ rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk rOsc
  let m := egloMicroGridM p n
  let qSl_min : ℝ := (1 / 2 : ℝ) * Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))
  let B_del : ℝ := egloRSBaff p.R0 M_dir p.C0 p.eta1 n
  let R1_max : ℝ := certBand1RateConst / (n : ℝ)
  let H_sl_max : ℝ := egloRSHslMax p.C0 p.eta1 n
  let P_thin_max : ℝ := egloRSPthinMax p.C0 p.eta1 n
  let δ_Y_max : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) *
    ((n : ℝ) ^ (-(p.eta1 / 8)))
  let Δ_max : ℝ := egloRSDeltaMax p.C0 p.eta1 n
  let p_bad : ℝ := 2 * Real.exp (-((Real.log (n : ℝ)) ^ 2))
  let R_F : ℝ := (n : ℝ) ^ ((50 / 100 : ℝ) * p.eta1)
  have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have h2 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith
  -- Check `hΔmaxLe1`, `hStepΔ`, `hDampLog`, `hBias`, `hRatio`:
  have hΔmaxLeLog2 : Δ_max ≤ Real.log 2 := by
    have hLog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hΔ0 : 0 ≤ Δ_max := by dsimp only [Δ_max]; unfold egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
    linarith
  have hStepΔ : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, ∀ j < N,
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c) * Real.log (n : ℝ) ≤ Δ_max := by
    intro c _ j hj
    have h1 := concreteAlphaTotGen_step_le hn3 p.R0 M_dir RB2 (C0 := p.C0) (uMax := p.uMax) (eta1 := p.eta1) hj.le c
    have hLipN : certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ certAlphaDiscStepLip :=
      div_le_self (by unfold certAlphaDiscStepLip; norm_num) (by linarith only [hnGe1])
    dsimp only [Δ_max]; unfold egloRSDeltaMax
    have hU : p.uMax = 165000 := certScheduleBaseActual_uMax
    rw [hU] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (by linarith only [hLipN]) (div_nonneg hLogPos.le hnPos.le))
  have hDampLog :
      (N : ℝ) * (2 * (δ_Y_max + P_thin_max * (D_r * R1_max + H_sl_max) +
        (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)))) ≤ Real.log 2 := by
    have hLog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hStkPowPos : 0 < (n : ℝ) ^ (p.eta1 / 8) := Real.rpow_pos_of_pos hnPos _
    have hTerm1 : 4 * (n : ℝ) * δ_Y_max ≤ 1 / 4 := by
      have h1 := hNstk4 n hnStk4
      have hEq : 4 * (n : ℝ) * δ_Y_max = (4 * C_stk * (Real.log (n : ℝ)) ^ (A_stk + 1)) / ((n : ℝ) ^ (p.eta1 / 8)) := by
        dsimp only [δ_Y_max]; rw [Real.rpow_neg hnPos.le, pow_succ]; field_simp [hnPos.ne', hStkPowPos.ne']
      rw [hEq, div_le_iff₀ hStkPowPos]; linarith only [h1]
    have hTerm2 : 4 * (n : ℝ) * (P_thin_max * (D_r * R1_max + H_sl_max) +
        (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) ≤ 1 / 4 := by
      have hR1Log : R1_max ≤ certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)) := by
        dsimp only [R1_max]
        have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hLogGe2]
        calc certBand1RateConst / (n : ℝ)
            ≤ (certBand1RateConst * Real.log (n : ℝ)) / (n : ℝ) :=
              div_le_div_of_nonneg_right
                (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 certBand1RateConst_pos.le) hnPos.le
          _ = certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)) := by ring
      have hSum : D_r * R1_max + H_sl_max ≤
          (D_r * certBand1RateConst + 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + 1) *
            (Real.log (n : ℝ) / (n : ℝ)) := by
        dsimp only [H_sl_max]; unfold egloRSHslMax
        have h1 := mul_le_mul_of_nonneg_left hR1Log (Nat.cast_nonneg (α := ℝ) (Fintype.card (PaperBand1DirIdx p.R0)))
        linarith only [h1]
      have hLogLeSq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
        have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hLogGe2]
        rw [sq]; exact by simpa only [mul_one] using mul_le_mul_of_nonneg_left hLogGe1 hLogPos.le
      have hInner : P_thin_max * (D_r * R1_max + H_sl_max) +
          (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) ≤
          ((20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) *
            (D_r * certBand1RateConst + 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + 1) +
            certAlphaDiscStepLip / 2) * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2)) := by
        have hP0 : 0 ≤ P_thin_max := by dsimp only [P_thin_max]; unfold egloRSPthinMax certAlphaDiscDerivMax; positivity
        have h1 : P_thin_max * (D_r * R1_max + H_sl_max) ≤
            ((20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) *
              (D_r * certBand1RateConst + 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + 1)) *
              ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2)) := by
          calc P_thin_max * (D_r * R1_max + H_sl_max)
              ≤ P_thin_max * ((D_r * certBand1RateConst + 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + 1) *
                  (Real.log (n : ℝ) / (n : ℝ))) := mul_le_mul_of_nonneg_left hSum hP0
            _ = ((20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) *
                  (D_r * certBand1RateConst + 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + 1)) *
                  ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2)) := by dsimp only [P_thin_max]; unfold egloRSPthinMax; ring
        have h2 : (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) ≤
            (certAlphaDiscStepLip / 2) * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLogLeSq (sq_nonneg _))
            (by unfold certAlphaDiscStepLip; norm_num)
        linarith only [h1, h2]
      have hD := hNdamp n hnDamp; rw [Real.rpow_one] at hD
      calc 4 * (n : ℝ) * (P_thin_max * (D_r * R1_max + H_sl_max) +
              (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)))
          ≤ 4 * (n : ℝ) * (((20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) *
              (D_r * certBand1RateConst + 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + 1) +
              certAlphaDiscStepLip / 2) * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left hInner (by positivity)
        _ = (4 * ((20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) *
              (D_r * certBand1RateConst + 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + 1) +
              certAlphaDiscStepLip / 2) * (Real.log (n : ℝ)) ^ 2) / (n : ℝ) := by
            field_simp [hnPos.ne']
        _ ≤ 1 / 4 := by rw [div_le_iff₀ hnPos]; linarith only [hD]
    have hDampNN : 0 ≤ 2 * (δ_Y_max + P_thin_max * (D_r * R1_max + H_sl_max) +
        (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) := by
      dsimp only [δ_Y_max, P_thin_max, R1_max, H_sl_max]
      unfold egloRSPthinMax egloRSHslMax certAlphaDiscDerivMax certAlphaDiscStepLip
      have := certBand1RateConst_pos.le; positivity
    have hNStep := mul_le_mul_of_nonneg_right hNLe2n hDampNN
    linarith only [hNStep, hTerm1, hTerm2, hLog2]
  have hBias :
      let thresh := 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) * egloRScale n m
      let M_W := 2 * egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1)
      let M_abs := ((n : ℝ) ^ 2) * M_W
      (N : ℝ) * (M_abs / qSl_min) * p_bad ≤ thresh / 24 := by
    intro thresh M_W M_abs
    have hMWLe : M_W ≤ 24 * ((n : ℝ) ^ 3) := by
      have hDiv : ((n / RB2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n RB2
      have h1 : 2 * ((n / RB2 : ℕ) : ℝ) + 1 ≤ 3 * (n : ℝ) := by linarith only [hDiv, hnGe1]
      calc M_W ≤ 2 * (4 * ((n : ℝ) ^ 2)) * (3 * (n : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hScaleLe4 (by norm_num)) h1 (by positivity) (by positivity)
        _ = 24 * ((n : ℝ) ^ 3) := by ring
    have hInvQLeN : 1 / qSl_min ≤ 2 * (n : ℝ) := by
      dsimp only [qSl_min]
      have h1 : 1 / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤ (n : ℝ) := by
        rw [one_div, ← Real.exp_neg, neg_neg, mul_comm _ (Real.log (n : ℝ)), ← Real.rpow_def_of_pos hnPos]
        have h2 : (n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hnGe1 (by unfold certEps0; norm_num)
        simpa only [Real.rpow_one] using h2
      have hEq : 1 / ((1 / 2 : ℝ) * Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))) =
          2 * (1 / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))) := by ring
      rw [hEq]; linarith only [h1]
    have hThreshGe : (1 / 4 : ℝ) ≤ thresh / 24 := by
      have hScGe1 : (1 : ℝ) ≤ egloScaleB n m := by
        unfold egloScaleB; exact_mod_cast Nat.one_le_pow 2 (n / m + 1) (Nat.succ_pos _)
      have hRScaleGe : 2 * ((n : ℝ) ^ 2) ≤ egloRScale n m := by
        unfold egloRScale
        have h2 : (2 : ℝ) ≤ Real.log (n : ℝ) * egloScaleB n m := by
          have := mul_le_mul hLogGe2 hScGe1 zero_le_one hLogPos.le
          linarith only [this]
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (n : ℝ))
        linarith only [h3, show (n : ℝ) ^ 2 * 2 = 2 * (n : ℝ) ^ 2 by ring,
          show (n : ℝ) ^ 2 * (Real.log (n : ℝ) * egloScaleB n m) = (n : ℝ) ^ 2 * Real.log (n : ℝ) * egloScaleB n m by ring]
      have hPowGe : (1 : ℝ) ≤ (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) * ((n : ℝ) ^ 2) := by
        have hEq : (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) * ((n : ℝ) ^ 2) = (n : ℝ) ^ (2 - (0.065 : ℝ) * p.eta1) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnPos]; push_cast; congr 1; ring
        rw [hEq]; exact Real.one_le_rpow hnGe1 (by linarith only [hEtaSmall.1])
      have hTGe6 : (6 : ℝ) ≤ thresh := by
        dsimp only [thresh]
        have h1 := mul_le_mul_of_nonneg_left hRScaleGe
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Real.rpow_nonneg hnPos.le (-(0.065 : ℝ) * p.eta1)))
        linarith only [h1, hPowGe,
          show 3 * (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) * (2 * (n : ℝ) ^ 2) =
            6 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) * ((n : ℝ) ^ 2)) by ring]
      linarith only [hTGe6]
    have hLHS : (N : ℝ) * (M_abs / qSl_min) * p_bad ≤ 192 * ((n : ℝ) ^ 7) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
      have hMabsLe : M_abs ≤ 24 * ((n : ℝ) ^ 5) := by
        dsimp only [M_abs]
        have h1 := mul_le_mul_of_nonneg_left hMWLe (sq_nonneg (n : ℝ))
        linarith only [h1, show (n : ℝ) ^ 2 * (24 * (n : ℝ) ^ 3) = 24 * (n : ℝ) ^ 5 by ring]
      have hDivLe : M_abs / qSl_min ≤ 48 * ((n : ℝ) ^ 6) := by
        rw [div_eq_mul_one_div]
        calc M_abs * (1 / qSl_min) ≤ (24 * ((n : ℝ) ^ 5)) * (2 * (n : ℝ)) :=
              mul_le_mul hMabsLe hInvQLeN (by positivity) (by positivity)
          _ = 48 * ((n : ℝ) ^ 6) := by ring
      have hScaleNN' : 0 ≤ egloScaleB n m := (egloScaleB_pos n m).le
      have hDivNN : 0 ≤ M_abs / qSl_min := by dsimp only [M_abs, M_W, qSl_min]; positivity
      calc (N : ℝ) * (M_abs / qSl_min) * p_bad
          ≤ (2 * (n : ℝ)) * (48 * ((n : ℝ) ^ 6)) * (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hNLe2n hDivLe hDivNN (by positivity))
              (by dsimp only [p_bad]; positivity)
        _ = 192 * ((n : ℝ) ^ 7) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by ring
    have hB := hNbias n hnBias
    linarith only [hLHS, hB, hThreshGe]
  have hRatio :
      let thresh := 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) * egloRScale n m
      let M_W := 2 * egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1)
      let B_norm := M_W * B_del
      let A_step := 2 * (D_r * R1_max +
        concreteHLowMax p.C0 p.uMax p.eta1 n 0 +
        certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) + δ_Y_max) * thresh
      let lam := thresh / 8
      R_F ≤ lam ^ 2 / (2 * (max 1 (N : ℝ) * (B_norm * A_step) + (2 / 3) * (2 * B_norm) * lam)) := by
    intro thresh M_W B_norm A_step lam
    have hScalePos : 0 < egloScaleB n m := egloScaleB_pos n m
    have hRScalePos : 0 < egloRScale n m := egloRScale_pos (by omega) m
    have hThreshPos : 0 < thresh := by dsimp only [thresh]; positivity
    have hBdelPos : 0 < B_del := egloRSBaff_pos p.R0 M_dir hC00 hEtaPos.le hn3
    have hMWPos : 0 < M_W := by dsimp only [M_W]; positivity
    have hBnormPos : 0 < B_norm := mul_pos hMWPos hBdelPos
    have hAstepPos : 0 < A_step := by
      have hLowNN : 0 ≤ concreteHLowMax p.C0 p.uMax p.eta1 n 0 := by
        unfold concreteHLowMax
        have : (0 : ℝ) ≤ p.uMax := by dsimp only [p]; rw [certScheduleBaseActual_uMax]; norm_num
        have := p.C0_pos.le; have := p.eta1_pos.le; positivity
      have hR1NN : 0 ≤ D_r * R1_max := by dsimp only [D_r, R1_max]; have := certBand1RateConst_pos.le; positivity
      have hδNN : 0 ≤ δ_Y_max := by dsimp only [δ_Y_max]; positivity
      have hMidPos : 0 < certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold certAlphaDiscDerivMax; positivity
      dsimp only [A_step]; nlinarith only [hLowNN, hR1NN, hδNN, hMidPos, hThreshPos]
    have hLamPos : 0 < lam := by dsimp only [lam]; positivity
    have hDenPos : 0 < 2 * (max 1 (N : ℝ) * (B_norm * A_step) + (2 / 3) * (2 * B_norm) * lam) := by
      have : (0 : ℝ) < max 1 (N : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _); positivity
    have hMWLe : M_W ≤ 10 * ((n : ℝ) ^ (1 - p.eta1)) * egloScaleB n m := by
      have hRB2PosR : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2Pos
      have hDiv1 : ((n / RB2 : ℕ) : ℝ) ≤ (n : ℝ) / (RB2 : ℝ) := Nat.cast_div_le
      have hDiv2 : (n : ℝ) / (RB2 : ℝ) ≤ 2 * (n : ℝ) ^ (1 - p.eta1) := by
        have hPowPos : 0 < (n : ℝ) ^ p.eta1 := Real.rpow_pos_of_pos hnPos _
        have hEq : 2 * (n : ℝ) ^ (1 - p.eta1) = (n : ℝ) / ((n : ℝ) ^ p.eta1 / 2) := by
          rw [Real.rpow_sub hnPos, Real.rpow_one]; field_simp [hPowPos.ne']
        rw [hEq]; exact div_le_div_of_nonneg_left hnPos.le (by positivity) hRB2Lo
      have h1Le : (1 : ℝ) ≤ (n : ℝ) ^ (1 - p.eta1) := Real.one_le_rpow hnGe1 (by linarith only [hEtaSmall.1])
      have hBr : 2 * ((n / RB2 : ℕ) : ℝ) + 1 ≤ 5 * (n : ℝ) ^ (1 - p.eta1) := by linarith only [hDiv1, hDiv2, h1Le]
      calc M_W = 2 * egloScaleB n m * (2 * ((n / RB2 : ℕ) : ℝ) + 1) := rfl
        _ ≤ 2 * egloScaleB n m * (5 * (n : ℝ) ^ (1 - p.eta1)) := mul_le_mul_of_nonneg_left hBr (by positivity)
        _ = 10 * ((n : ℝ) ^ (1 - p.eta1)) * egloScaleB n m := by ring
    have hBnormLe : B_norm ≤ (10 * C_aff) * ((n : ℝ) ^ (2 - p.eta1)) * ((Real.log (n : ℝ)) ^ 2) * egloScaleB n m := by
      have hPow : (n : ℝ) ^ (1 - p.eta1) * (n : ℝ) = (n : ℝ) ^ (2 - p.eta1) := by
        rw [show (n : ℝ) ^ (1 - p.eta1) * (n : ℝ) = (n : ℝ) ^ (1 - p.eta1) * (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hnPos]
        congr 1; ring
      calc B_norm = M_W * (C_aff * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) := rfl
        _ ≤ (10 * ((n : ℝ) ^ (1 - p.eta1)) * egloScaleB n m) * (C_aff * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hMWLe (by dsimp only [C_aff]; have := egloRSBaffConst_pos p.R0 M_dir hC00 hEtaPos.le; positivity)
        _ = (10 * C_aff) * (((n : ℝ) ^ (1 - p.eta1)) * (n : ℝ)) * ((Real.log (n : ℝ)) ^ 2) * egloScaleB n m := by ring
        _ = (10 * C_aff) * ((n : ℝ) ^ (2 - p.eta1)) * ((Real.log (n : ℝ)) ^ 2) * egloScaleB n m := by rw [hPow]
    have hAstepLe : A_step ≤ C_A_osc * (Real.log (n : ℝ) / (n : ℝ)) * thresh := by
      have hR1Log : R1_max ≤ certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)) := by
        dsimp only [R1_max]
        have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hLogGe2]
        calc certBand1RateConst / (n : ℝ) ≤ (certBand1RateConst * Real.log (n : ℝ)) / (n : ℝ) :=
              div_le_div_of_nonneg_right
                (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hLogGe1 certBand1RateConst_pos.le) hnPos.le
          _ = certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)) := by ring
      have hLowEq : concreteHLowMax p.C0 p.uMax p.eta1 n 0 =
          20 * p.C0 * 165000 * p.eta1 * (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold concreteHLowMax; rw [certScheduleBaseActual_uMax]; ring
      have hSum : D_r * R1_max + concreteHLowMax p.C0 p.uMax p.eta1 n 0 +
          certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) + δ_Y_max ≤
          (D_r * certBand1RateConst + 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + 1) *
            (Real.log (n : ℝ) / (n : ℝ)) := by
        rw [hLowEq]
        have h1 := mul_le_mul_of_nonneg_left hR1Log (Nat.cast_nonneg (α := ℝ) (Fintype.card (PaperBand1DirIdx p.R0)))
        linarith only [h1, hδYLeLog]
      calc A_step = 2 * (D_r * R1_max + concreteHLowMax p.C0 p.uMax p.eta1 n 0 +
            certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) + δ_Y_max) * thresh := rfl
        _ ≤ 2 * ((D_r * certBand1RateConst + 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + 1) *
            (Real.log (n : ℝ) / (n : ℝ))) * thresh :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSum (by norm_num)) hThreshPos.le
        _ = C_A_osc * (Real.log (n : ℝ) / (n : ℝ)) * thresh := by dsimp only [C_A_osc]; ring
    have hMaxN : max 1 (N : ℝ) ≤ 2 * (n : ℝ) := max_le (by linarith only [hnGe1]) hNLe2n
    have hDenLe : 2 * (max 1 (N : ℝ) * (B_norm * A_step) + (2 / 3) * (2 * B_norm) * lam) ≤
        C_den * ((n : ℝ) ^ (2 - p.eta1)) * ((Real.log (n : ℝ)) ^ 3) * egloScaleB n m * thresh := by
      have hTerm1 : max 1 (N : ℝ) * (B_norm * A_step) ≤
          (20 * C_aff * C_A_osc) * ((n : ℝ) ^ (2 - p.eta1)) * ((Real.log (n : ℝ)) ^ 3) * egloScaleB n m * thresh := by
        calc max 1 (N : ℝ) * (B_norm * A_step)
            ≤ (2 * (n : ℝ)) * (((10 * C_aff) * ((n : ℝ) ^ (2 - p.eta1)) * ((Real.log (n : ℝ)) ^ 2) * egloScaleB n m) *
                (C_A_osc * (Real.log (n : ℝ) / (n : ℝ)) * thresh)) :=
              mul_le_mul hMaxN (mul_le_mul hBnormLe hAstepLe hAstepPos.le (by dsimp only [C_aff]; have := egloRSBaffConst_pos p.R0 M_dir hC00 hEtaPos.le; positivity))
                (by positivity) (by positivity)
          _ = (20 * C_aff * C_A_osc) * ((n : ℝ) ^ (2 - p.eta1)) * ((Real.log (n : ℝ)) ^ 3) * egloScaleB n m * thresh := by
              field_simp [hnPos.ne']; ring
      have hTerm2 : (2 / 3 : ℝ) * (2 * B_norm) * lam ≤
          (2 * C_aff) * ((n : ℝ) ^ (2 - p.eta1)) * ((Real.log (n : ℝ)) ^ 3) * egloScaleB n m * thresh := by
        have h1 : (2 / 3 : ℝ) * (2 * B_norm) * lam = (1 / 6 : ℝ) * B_norm * thresh := by dsimp only [lam]; ring
        rw [h1]
        have h2 : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by
          have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hLogGe2]
          calc (Real.log (n : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hLogGe1 (sq_nonneg _)
            _ = (Real.log (n : ℝ)) ^ 3 := (pow_succ _ 2).symm
        calc (1 / 6 : ℝ) * B_norm * thresh
            ≤ (1 / 6 : ℝ) * ((10 * C_aff) * ((n : ℝ) ^ (2 - p.eta1)) * ((Real.log (n : ℝ)) ^ 2) * egloScaleB n m) * thresh :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBnormLe (by norm_num)) hThreshPos.le
          _ ≤ (2 * C_aff) * ((n : ℝ) ^ (2 - p.eta1)) * ((Real.log (n : ℝ)) ^ 3) * egloScaleB n m * thresh := by
              have hC0' := egloRSBaffConst_pos p.R0 M_dir hC00 hEtaPos.le
              have hPowNN : 0 ≤ ((n : ℝ) ^ (2 - p.eta1)) * egloScaleB n m * thresh := by positivity
              have hA : (10 / 6 : ℝ) * C_aff * ((Real.log (n : ℝ)) ^ 2) ≤ (2 * C_aff) * ((Real.log (n : ℝ)) ^ 3) := by
                have h3 : (10 / 6 : ℝ) * C_aff ≤ 2 * C_aff := by linarith only [hC0']
                exact mul_le_mul h3 h2 (sq_nonneg _) (by linarith only [hC0'])
              have hB := mul_le_mul_of_nonneg_right hA hPowNN
              linarith only [hB, show (1 / 6 : ℝ) * ((10 * C_aff) * ((n : ℝ) ^ (2 - p.eta1)) * ((Real.log (n : ℝ)) ^ 2) * egloScaleB n m) * thresh =
                  ((10 / 6 : ℝ) * C_aff * ((Real.log (n : ℝ)) ^ 2)) * (((n : ℝ) ^ (2 - p.eta1)) * egloScaleB n m * thresh) by ring,
                show (2 * C_aff) * ((n : ℝ) ^ (2 - p.eta1)) * ((Real.log (n : ℝ)) ^ 3) * egloScaleB n m * thresh =
                  ((2 * C_aff) * ((Real.log (n : ℝ)) ^ 3)) * (((n : ℝ) ^ (2 - p.eta1)) * egloScaleB n m * thresh) by ring]
      dsimp only [C_den]; linarith only [hTerm1, hTerm2]
    -- Combine numerator `lam^2 = (3/64) * n^{2 - 0.065 η} * ln n * egloScaleB * thresh` with `hDenLe`!
    rw [le_div_iff₀ hDenPos]
    have hLamSqEq : lam ^ 2 = (3 / 64 : ℝ) * ((n : ℝ) ^ (2 - (0.065 : ℝ) * p.eta1)) *
        Real.log (n : ℝ) * egloScaleB n m * thresh := by
      have hPow : (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) * ((n : ℝ) ^ 2) = (n : ℝ) ^ (2 - (0.065 : ℝ) * p.eta1) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnPos]; push_cast; congr 1; ring
      calc lam ^ 2 = (1 / 64 : ℝ) * thresh * thresh := by dsimp only [lam]; ring
        _ = (3 / 64 : ℝ) * (((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) * ((n : ℝ) ^ 2)) *
              Real.log (n : ℝ) * egloScaleB n m * thresh := by dsimp only [thresh]; unfold egloRScale; ring
        _ = (3 / 64 : ℝ) * ((n : ℝ) ^ (2 - (0.065 : ℝ) * p.eta1)) *
              Real.log (n : ℝ) * egloScaleB n m * thresh := by rw [hPow]
    have hRatN := hNrat n hnRat
    have hPowProd : (n : ℝ) ^ ((50 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ (2 - p.eta1) * (n : ℝ) ^ ((435 / 1000 : ℝ) * p.eta1) =
        (n : ℝ) ^ (2 - (0.065 : ℝ) * p.eta1) := by
      rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
    have hRFLHS : R_F * (C_den * ((n : ℝ) ^ (2 - p.eta1)) * ((Real.log (n : ℝ)) ^ 3) * egloScaleB n m * thresh) ≤
        lam ^ 2 := by
      rw [hLamSqEq]
      have hC1 : C_den * ((Real.log (n : ℝ)) ^ 2) ≤ (3 / 64 : ℝ) * (n : ℝ) ^ ((435 / 1000 : ℝ) * p.eta1) := by
        linarith only [hRatN]
      have hMul := mul_le_mul_of_nonneg_right hC1
        (show 0 ≤ R_F * ((n : ℝ) ^ (2 - p.eta1)) * Real.log (n : ℝ) * egloScaleB n m * thresh by
          dsimp only [R_F]; positivity)
      have hEqL : R_F * (C_den * ((n : ℝ) ^ (2 - p.eta1)) * ((Real.log (n : ℝ)) ^ 3) * egloScaleB n m * thresh) =
          (C_den * ((Real.log (n : ℝ)) ^ 2)) * (R_F * ((n : ℝ) ^ (2 - p.eta1)) * Real.log (n : ℝ) * egloScaleB n m * thresh) := by ring
      have hEqR : ((3 / 64 : ℝ) * (n : ℝ) ^ ((435 / 1000 : ℝ) * p.eta1)) *
            (R_F * ((n : ℝ) ^ (2 - p.eta1)) * Real.log (n : ℝ) * egloScaleB n m * thresh) =
          (3 / 64 : ℝ) * ((n : ℝ) ^ (2 - (0.065 : ℝ) * p.eta1)) * Real.log (n : ℝ) * egloScaleB n m * thresh := by
        dsimp only [R_F]; rw [← hPowProd]; ring
      linarith only [hMul, hEqL, hEqR]
    exact le_trans (mul_le_mul_of_nonneg_left hDenLe (by dsimp only [R_F]; positivity)) hRFLHS
  -- Build `hGood` from `egloRS_state_good_of_lt_stop`!
  have hMain := concretePaperSpecFull_oscWeight_firstFailure_tail p hn3 hRB2Pos hRB2GeR0 rStop
    (fun c₁ c₂ B₃ => ⟨(hOscN c₁ c₂ B₃).1, (hOscN c₁ c₂ B₃).2.1, (hOscN c₁ c₂ B₃).2.2.1⟩)
    (qSl_min := qSl_min) (B_del := B_del) (R1_max := R1_max) (H_sl_max := H_sl_max)
    (P_thin_max := P_thin_max) (δ_Y := δ_Y_max) (Δ_max := Δ_max) (p_bad := p_bad) (R_F := R_F)
    (mul_pos (by norm_num) (Real.exp_pos _)) (egloRSBaff_pos p.R0 M_dir hC00 hEtaPos.le hn3)
    (div_nonneg certBand1RateConst_pos.le hnPos.le)
    (by dsimp only [H_sl_max]; unfold egloRSHslMax certAlphaDiscDerivMax; positivity)
    (by dsimp only [P_thin_max]; unfold egloRSPthinMax certAlphaDiscDerivMax; positivity)
    (by dsimp only [δ_Y_max]; positivity)
    hΔmaxLeLog2 (by dsimp only [p_bad]; positivity)
    (fun c _ hcLive j hjEx => by
      -- First show `paperRefinedCellExitTick n p.R0 c ≤ N + 1`!
      have hExitLeN1 : paperRefinedCellExitTick n p.R0 c ≤ N + 1 := by
        have hTickTop : certTick (unifiedCumMassNumNat 10594) n ≤ N + 1 := by
          unfold certTick
          have hDenPos : (0 : ℝ) < (certMassDen : ℝ) := by unfold certMassDen; norm_num
          have hDenNat : 0 < certMassDen := by unfold certMassDen; omega
          have hTopEq : (unifiedCumMassNumNat 10594 : ℝ) / (certMassDen : ℝ) = certMass := by
            rw [← unifiedCumMassNum_eq_nat ⟨10594, by omega⟩]; exact unifiedCumMassNum_final_div_eq_certMass
          have hDivLeN : (unifiedCumMassNumNat 10594 * n) / certMassDen ≤ N := by
            refine Nat.le_floor ?_
            have h1 : (((unifiedCumMassNumNat 10594 * n) / certMassDen : ℕ) : ℝ) ≤
                ((unifiedCumMassNumNat 10594 * n : ℕ) : ℝ) / (certMassDen : ℝ) := Nat.cast_div_le
            rw [Nat.cast_mul, ← div_mul_eq_mul_div, hTopEq] at h1
            exact h1
          have hStep : (unifiedCumMassNumNat 10594 * n + certMassDen - 1) / certMassDen ≤
              (unifiedCumMassNumNat 10594 * n) / certMassDen + 1 := by
            calc (unifiedCumMassNumNat 10594 * n + certMassDen - 1) / certMassDen
                ≤ (unifiedCumMassNumNat 10594 * n + certMassDen) / certMassDen :=
                  Nat.div_le_div_right (by omega)
              _ = (unifiedCumMassNumNat 10594 * n) / certMassDen + 1 :=
                  Nat.add_div_right _ hDenNat
          exact le_trans hStep (Nat.add_le_add_right hDivLeN 1)
        have hMonoTick : ∀ b ≤ 10594, certTick (unifiedCumMassNumNat b) n ≤ certTick (unifiedCumMassNumNat 10594) n := fun b hb => by
          unfold certTick
          have hNumLe : unifiedCumMassNumNat b ≤ unifiedCumMassNumNat 10594 := by
            rw [← unifiedCumMassNum_eq_nat ⟨b, by omega⟩, ← unifiedCumMassNum_eq_nat ⟨10594, by omega⟩]
            exact unifiedCumMassNum_strictMono.monotone (show (⟨b, by omega⟩ : Fin 10595) ≤ ⟨10594, by omega⟩ by exact hb)
          have hMul : unifiedCumMassNumNat b * n ≤ unifiedCumMassNumNat 10594 * n := Nat.mul_le_mul_right n hNumLe
          exact Nat.div_le_div_right (by omega)
        unfold paperRefinedCellExitTick
        unfold paperRefinedCellIsLive at hcLive
        cases hSl : c.phase1Slice with
        | some j0 => exact le_trans (hMonoTick (j0.1 + 1) (by omega)) hTickTop
        | none =>
          rw [hSl] at hcLive
          exact le_trans (hMonoTick (10000 + gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1) (by omega)) hTickTop
      by_cases hjN : j ≤ N
      · have h1 := hQSlN c hcLive j hjN hjEx
        dsimp only [qSl_min]; linarith only [h1, Real.exp_pos (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))]
      · have hjEq : j = N + 1 := by omega
        subst hjEq
        have hNEx : N ≤ paperRefinedCellExitTick n p.R0 c := by omega
        have h1 := hQSlN c hcLive N le_rfl hNEx
        have hΔ := concreteAlphaTotGen_step_le hn3 p.R0 M_dir RB2 (C0 := p.C0) (uMax := p.uMax) (eta1 := p.eta1) le_rfl c
        have hLipN : certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ certAlphaDiscStepLip :=
          div_le_self (by unfold certAlphaDiscStepLip; norm_num) (by linarith only [hnGe1])
        have hΔExactLe : (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (N + 1) c -
          concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 N c) * Real.log (n : ℝ) ≤
            egloRSDeltaMax p.C0 p.eta1 n := by
          have h1 : (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) *
              (Real.log (n : ℝ) / (n : ℝ)) ≤ egloRSDeltaMax p.C0 p.eta1 n := by
            unfold egloRSDeltaMax; dsimp only [p]; rw [certScheduleBaseActual_uMax]
            exact mul_le_mul_of_nonneg_right (by linarith only [hLipN]) (div_nonneg hLogPos.le hnPos.le)
          exact le_trans hΔ h1
        have hΔLe1 : (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (N + 1) c -
          concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 N c) * Real.log (n : ℝ) ≤ 1 := by
          have hD0 : 0 ≤ egloRSDeltaMax p.C0 p.eta1 n := by unfold egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
          linarith only [hΔExactLe, hDel3, hD0]
        have hRatRaw := (concreteQSlHatGen_step_ratio_le hn3 p.R0 M_dir RB2 hC00 (by rw [certScheduleBaseActual_uMax]; norm_num) hEtaPos.le N c hΔLe1).2.2.2.2.2
        dsimp only at hRatRaw
        have hRat : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 N c /
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (N + 1) c ≤ 2 := by
          linarith only [hRatRaw, hΔExactLe, hDel3]
        have hqNextPos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (N + 1) c := Real.exp_pos _
        have hHalf := (div_le_iff₀ hqNextPos).mp hRat
        dsimp only [qSl_min]; linarith only [h1, hHalf])
    hStepΔ hDampLog hBias hRatio
    (fun j hj ω hjI hProb => by
      have hG := egloRS_state_good_of_lt_stop hn3 hM hDiv80k hMSize q hcCellPos hCstk A_stk
        rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk hRB2Pos hRB2GeR0 hRB2LeN hLogGe2 hnSize
        hQSlN hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN hδYLeLog hEps1Le1 hDel3 hPthinLe1
        hB1Sub hB2Sub hMvSub hInvLogQ hScaleSumN j hj ω hjI hProb
      rcases hG with ⟨hNotAb, _, hNonempty, _, _, _, _, _, hSlackAll, hSlAll, hCellAffBad⟩
      refine ⟨hNotAb, hNonempty, hSlackAll, fun c hcFin hcLive hjEx => ?_⟩
      refine ⟨fun d => band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le d _,
        fun v hv => ?_, ?_⟩
      · have hvO := (Finset.mem_inter.mp hv).1
        have hvC := (Finset.mem_inter.mp hv).2
        have hSl := hSlAll v hvO
        have hB3 := le_trans (hStk.hB3Pt j hj ω hjI v hvO)
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
        exact ⟨mem_livePts_of_live_le_exitTick hn p.C0 p.uMax p.eta1 hcLive hjEx hvC,
          hSl.1, hSl.2.1, hSl.2.2.1, hSl.2.2.2, hB3⟩
      · let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
        refine le_trans (μ.condExp_mono ℱ j (fun ω' => ?_) ω) (hCellAffBad c hcFin hcLive hjEx)
        set qNext := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c
        have hSub := openSet_sdiff_subset_cellAffectedSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)
          (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (paperRefinedCellPts hn p.R0 M_dir c)
        have hCardLe : (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet \
            (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet) ∩ paperRefinedCellPts hn p.R0 M_dir c).card ≤
            (cellAffectedSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)
              (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (paperRefinedCellPts hn p.R0 M_dir c)).card :=
          Finset.card_le_card hSub
        have hDivLe : ((((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet \
            (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet) ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) / qNext ≤
            ((cellAffectedSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)
              (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (paperRefinedCellPts hn p.R0 M_dir c)).card : ℝ) / qNext :=
          div_le_div_of_nonneg_right (by exact_mod_cast hCardLe) (Real.exp_pos _).le
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (lt_of_lt_of_le h1 hDivLe) h2
        · norm_num
        · exact le_rfl)
    (fun j hj ω hjI => by
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hNotStop : ¬ rStop jF (pathPrefix ω jF) := fun hF => by
        have hLe : prefixStop rStop ω ≤ j := (firstFailure_le_iff _ jF).mpr ⟨jF, le_rfl, hF⟩; omega
      exact fun hOscF => hCovRS jF (pathPrefix ω jF) hNotStop (Or.inr (Or.inl hOscF)))
  refine le_trans hMain ?_
  have hCard := card_egloOscWtIdx_le p.R0 M_dir m D₀
  have hmSq : (m : ℝ) ^ 2 ≤ 4 * ((n : ℝ) ^ 2) := by
    have h1 : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hMLeN
    have h2 : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    linarith only [h2, sq_nonneg (n : ℝ)]
  have hCardN : (Fintype.card (EgloOscWtIdx p.R0 M_dir m D₀) : ℝ) ≤
      (4 * (2 + 4 * ((D₀ : ℝ) ^ 2)) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)) * ((n : ℝ) ^ 2) := by
    calc (Fintype.card (EgloOscWtIdx p.R0 M_dir m D₀) : ℝ)
        ≤ (2 + 4 * ((D₀ : ℝ) ^ 2)) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) * ((m : ℝ) ^ 2) := hCard
      _ ≤ (2 + 4 * ((D₀ : ℝ) ^ 2)) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) * (4 * ((n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hmSq (by positivity)
      _ = (4 * (2 + 4 * ((D₀ : ℝ) ^ 2)) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)) * ((n : ℝ) ^ 2) := by ring
  unfold egloRSOscWeightTailBound
  refine add_le_add ?_ ?_
  · exact mul_le_mul_of_nonneg_right hCardN (Real.exp_pos _).le
  · have hProd : (Fintype.card (EgloOscWtIdx p.R0 M_dir m D₀) : ℝ) * ((N : ℝ) * p_bad) ≤
        (4 * (4 * (2 + 4 * ((D₀ : ℝ) ^ 2)) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3))) *
          ((n : ℝ) ^ 3) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
      have hNp : (N : ℝ) * p_bad ≤ 4 * (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
        dsimp only [p_bad]
        have h1 := mul_le_mul_of_nonneg_right hNLe2n (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_pos (-((Real.log (n : ℝ)) ^ 2))).le)
        linarith only [h1, show 2 * (n : ℝ) * (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2))) = 4 * (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) by ring]
      calc (Fintype.card (EgloOscWtIdx p.R0 M_dir m D₀) : ℝ) * ((N : ℝ) * p_bad)
          ≤ ((4 * (2 + 4 * ((D₀ : ℝ) ^ 2)) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)) * ((n : ℝ) ^ 2)) *
              (4 * (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) :=
            mul_le_mul hCardN hNp (by dsimp only [p_bad]; positivity) (by positivity)
        _ = _ := by ring
    exact hProd

end NoThreeInLine.Closure
