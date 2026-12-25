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
import NoThreeInLine.Closure.ConcreteGloRSTail
import NoThreeInLine.Closure.ConcreteStkEnsembleInst
import NoThreeInLine.Closure.ConcreteMissingHelpers
import NoThreeInLine.Closure.ConcreteMissingHelpers3

/-!
# Complete Actual `I_glo` First-Failure Tail Closure (`ConcreteGloFinalDischarge`)

Discharges the **ENTIRE** actual `I_glo` stopping rule `ruleGloFullActual` directly on
`markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` at `certScheduleBaseActual`
(`uMax = 165000`, `RB2 = ⌊n^{eta1}⌋`) with **ZERO `sorry`, ZERO `native_decide`, strictly
standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Deterministic Band-3 Character Helpers (`ds_hat_abs_err_le_of_not_egloSHat`,
   `egloWhRhoHat_sum_err_le`, `egloT2_L2_sum_le`, `t2Hat_err_le_of_charEnergy`)**:
   - Exact inside-abs `DS_hat` bound from `¬ ruleGloEgloSHat`;
   - Exact `O(1 / n)` bound on `egloWhRhoHat` via `egloScaleB_sum_egloT1_le` + `egloEClock_rpow_sum_le`;
   - Pure integer/box `L²` kernel bound `∑ (egloT2)² N_{B₂} ≤ 29952 n² (egloScaleB)² (1 + ln n)³`
     from `band3CollinearPairs_box_univ_le` + `band3CollinearPairs_far_box_univ_le` + `harmonic_sum_bounds`;
   - Section 7.2(4) character migration bound from `charEnergyStage_controls_weighted_sum` +
     `charEnergyStage_pointwise_Qhat_dominance`.
2. **Vanishing Tail Bounds**: `egloQTailBound`, `egloQHatTailBound`, `gloFullTailBound` with
   `tendsto_gloFullTailBound_zero`.
3. **Complete `ruleGloEgloQ` First-Failure Tail (`concretePaperSpecFull_egloQ_tail_discharged`)**:
   - Consumes `exists_Mdir_osc2_bound`, `egloBand3_signed_drift_decomp_clean`,
     `ds_clean_err_le_of_not_egloS`, `eglo_rho_clean_err_le`, `concreteAlphaDiscDerivGen_microCell_osc_le`,
     `concretePaperSpecFull_egloQ_stepDrift_discharge`, and `concretePaperSpecFull_egloQ_firstFailure_tail`.
4. **Complete `ruleGloEgloQHat` First-Failure Tail (`concretePaperSpecFull_egloQHat_tail_discharged`)**:
   - Consumes `egloBand3_char_drift_decomp`, `ds_hat_abs_err_le_of_not_egloSHat`,
     `egloWhRhoHat_sum_err_le`, `t2Hat_err_le_of_charEnergy`, `concreteAlphaDiscDerivGen_microCell_osc_le`,
     `concretePaperSpecFull_egloQHat_stepDrift_discharge`, and `concretePaperSpecFull_egloQHat_firstFailure_tail`.
5. **Master `ruleGloFullActual` Discharge (`concretePaperSpecFull_gloFull_tail_discharged`)** plus
   deterministic `not_ruleGloCore_of_not_gloFull` discharging all three deterministic obligations
   (`hTrackImpliesNoEmpty`, `hTrackImpliesSlack`, `hTrackImpliesTarget`) of `ConcretePaperFullFourTails`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Deterministic Helpers for `ruleGloEgloQ` and `ruleGloEgloQHat` -/

/-- Inside-abs `DS_hat` error bound from `¬ ruleGloEgloSHat`, matching Term 1 of
    `egloBand3_char_drift_decomp` verbatim! -/
theorem ds_hat_abs_err_le_of_not_egloSHat (p : ScheduleBase)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 D₀ : ℕ) {c_S ε_area c_beta : ℝ}
    (hcS0 : 0 ≤ c_S) (hεHalf : ε_area ≤ 1 / 2) (hcBetaPos : 0 < c_beta)
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (hkLt : k.1 < Nat.floor (certMass * (n : ℝ)))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotSHat : ¬ ruleGloEgloSHat p hn M_dir RB2 D₀ c_S k pref)
    (hAreaAcc : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
      0 < polyArea p.R0 M_dir c ∧
      |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) /
          ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) - 1| ≤ ε_area)
    (hBetaLo : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k.1 d.1 (c.band1Band d))
    (hOpenLo : ∀ c ∈ (concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1).A_cur k.1,
      (1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c ≤
      (((pref (Fin.last k.1)).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ∧
      ((pref (Fin.last k.1)).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0)
    (B₃ : LiveMicroCellIdx p.R0 M_dir (egloMicroGridM p n))
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (hkEx3 : k.1 ≤ paperRefinedCellExitTick n p.R0 B₃.1.cell) :
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st := pref (Fin.last k.1)
    let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
    let qSl3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 B₃.1.cell
    (∑ σ₃ : Band1StateSig p.R0, ∑ c₂ ∈ spec.A_cur k.1,
      (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
          |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B₃.1 σ₂ σ₃ a isIm -
           egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃.1 σ₂ σ₃ a isIm|)) ≤
      (K_ref ^ 2 * (640000 / c_beta)) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
        (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
  intro m hm spec st K_ref qSl3
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hqSl3Pos : 0 < qSl3 := Real.exp_pos _
  rw [Finset.sum_comm]
  have hPerC2 : ∀ c₂ ∈ spec.A_cur k.1,
      (∑ σ₃ : Band1StateSig p.R0,
        (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
            |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B₃.1 σ₂ σ₃ a isIm -
             egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃.1 σ₂ σ₃ a isIm|)) ≤
        K_ref * (640000 / c_beta) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
    intro c₂ hc₂
    have hc₂Prop := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hkLt hc₂
    have hc₂Fin : c₂ ∈ paperRefinedCellFinset p.R0 M_dir := hc₂Prop.1
    have hc₂Live : paperRefinedCellIsLive p.R0 c₂ := hc₂Prop.2.2.1
    have hkEx2 : k.1 ≤ paperRefinedCellExitTick n p.R0 c₂ := hc₂Prop.2.2.2
    have hLo2 := (hOpenLo c₂ hc₂).1
    have hNe2 := (hOpenLo c₂ hc₂).2
    have hQ2Pos : (0 : ℝ) < ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe2)
    have hC2Ne : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 :=
      fun h0 => hNe2 (by simp [Finset.card_eq_zero.mp h0])
    have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
    let qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₂
    have hqSl2Pos : 0 < qSl2 := Real.exp_pos _
    have hProd2Ge := hBetaLo c₂ hc₂Fin
    have hPCell2 : spec.pCell k.1 c₂ =
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n k.1) c₂ * polyArea p.R0 M_dir c₂ :=
      unifiedStagePCellGen_eq_vel_mul_polyArea
        (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass p.R0 M_dir (certStageOfStep n k.1) hc₂
    have hVelLe : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n k.1) c₂ ≤ 160000 :=
      stage_cell_velocity_le (certStageOfStep n k.1) c₂
    have hAreaDiv : polyArea p.R0 M_dir c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤ 2 / ((n : ℝ) ^ 2) := by
      have hAcc := (hAreaAcc c₂ hc₂Fin hC2Ne).2
      have hUp : polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤ 2 := by
        linarith [(abs_le.mp hAcc).2, hεHalf]
      rw [div_le_div_iff₀ hN2Pos (sq_pos_of_pos hnPos)]
      have := (div_le_iff₀ hN2Pos).mp hUp; linarith
    have hPrefLe : (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qSl2 ≤
        (640000 / c_beta) / ((n : ℝ) ^ 2) := by
      have hQHatEq : concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₂ =
          (∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k.1 d.1 (c₂.band1Band d)) * qSl2 := rfl
      have hQ2Ge : (1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) * (c_beta * qSl2) ≤
          ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := by
        rw [hQHatEq] at hLo2
        have h1 := mul_le_mul_of_nonneg_right hProd2Ge hqSl2Pos.le
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ))
        linarith
      have hInvQ : qSl2 / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤
          (2 / c_beta) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := by
        rw [div_le_div_iff₀ hQ2Pos hN2Pos]
        have hMul := mul_le_mul_of_nonneg_left hQ2Ge (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hcBetaPos.le)
        have hLhs : (2 / c_beta) * ((1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) * (c_beta * qSl2)) =
            qSl2 * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := by field_simp [hcBetaPos.ne']
        linarith
      have hp2NN : 0 ≤ spec.pCell k.1 c₂ := spec.hp0 k.1 c₂ hc₂
      calc (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qSl2
          = spec.pCell k.1 c₂ * (qSl2 / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) := by ring
        _ ≤ spec.pCell k.1 c₂ * ((2 / c_beta) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hInvQ hp2NN
        _ = (2 / c_beta) * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n k.1) c₂ *
            (polyArea p.R0 M_dir c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) := by
              change spec.pCell k.1 c₂ * _ = _; rw [hPCell2]; ring
        _ ≤ (2 / c_beta) * 160000 * (2 / ((n : ℝ) ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hVelLe (by positivity)) hAreaDiv
              (div_nonneg (hAreaAcc c₂ hc₂Fin hC2Ne).1.le hN2Pos.le) (by positivity)
        _ = (640000 / c_beta) / ((n : ℝ) ^ 2) := by ring
    have hPerC1 : ∀ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
        (∑ σ₃ : Band1StateSig p.R0, ∑ σ₂ : Band1StateSig p.R0,
          |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B₃.1 σ₂ σ₃ a isIm -
           egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃.1 σ₂ σ₃ a isIm|) ≤
        (qSl2 * qSl3) * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m) := by
      intro c₁ hc₁
      rw [Finset.sum_comm]
      by_contra hGt; push Not at hGt
      exact hNotSHat ⟨((⟨c₁, hc₁⟩, ⟨c₂, hc₂Fin⟩, B₃), a, isIm), ⟨hc₂Live, B₃.isLive⟩, le_min hkEx2 hkEx3, hGt⟩
    have hSumAbs : (∑ σ₃ : Band1StateSig p.R0,
          ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
            |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B₃.1 σ₂ σ₃ a isIm -
             egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃.1 σ₂ σ₃ a isIm|) ≤
        K_ref * ((qSl2 * qSl3) * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m)) := by
      rw [Finset.sum_comm]
      calc ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₃ : Band1StateSig p.R0, ∑ σ₂ : Band1StateSig p.R0,
              |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B₃.1 σ₂ σ₃ a isIm -
               egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃.1 σ₂ σ₃ a isIm|
          ≤ ∑ _c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
              ((qSl2 * qSl3) * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m)) :=
            Finset.sum_le_sum hPerC1
        _ = K_ref * ((qSl2 * qSl3) * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have hpDivNN : 0 ≤ spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
      div_nonneg (spec.hp0 k.1 c₂ hc₂) hQ2Pos.le
    calc _ ≤ (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
              (K_ref * ((qSl2 * qSl3) * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m))) :=
            mul_le_mul_of_nonneg_left hSumAbs hpDivNN
      _ = ((spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qSl2) *
            (K_ref * c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m * qSl3) := by ring
      _ ≤ ((640000 / c_beta) / ((n : ℝ) ^ 2)) *
            (K_ref * c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m * qSl3) := by
          refine mul_le_mul_of_nonneg_right hPrefLe ?_
          have hE := (egloEClock_pos p n k.1).le
          have hS : 0 ≤ egloSScale n m := by unfold egloSScale; have := egloScaleB_pos n m; positivity
          positivity
      _ = K_ref * (640000 / c_beta) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
          unfold egloSScale; field_simp [hnPos.ne'] <;> ring
  have hActSub : spec.A_cur k.1 ⊆ paperRefinedCellFinset p.R0 M_dir := fun c hc =>
    (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hkLt hc).1
  have hCardLe : ((spec.A_cur k.1).card : ℝ) ≤ K_ref := Nat.cast_le.mpr (Finset.card_le_card hActSub)
  have hTermNN : 0 ≤ K_ref * (640000 / c_beta) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
      (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
    have hE := (egloEClock_pos p n k.1).le
    have hB := (egloScaleB_pos n m).le
    positivity
  calc _ ≤ ∑ _c₂ ∈ spec.A_cur k.1,
            (K_ref * (640000 / c_beta) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
              (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3) :=
          Finset.sum_le_sum hPerC2
    _ = ((spec.A_cur k.1).card : ℝ) *
          (K_ref * (640000 / c_beta) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K_ref *
          (K_ref * (640000 / c_beta) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3) :=
          mul_le_mul_of_nonneg_right hCardLe hTermNN
    _ = (K_ref ^ 2 * (640000 / c_beta)) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by ring

/-- **COMPLETE `O(1 / n)` BOUND ON `egloWhRhoHat` (Term 3 of `egloBand3_char_drift_decomp`)**:
    Combines `abs_egloT1Hat_le_egloT1`, `egloScaleB_sum_egloT1_le`, `egloBTrip_le_24_egloRScale`,
    and `egloEClock_rpow_sum_le` to gain a full `1 / Real.log n` factor over `ln n / n`! -/
theorem egloWhRhoHat_sum_err_le (p : ScheduleBase)
    {n N : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 D₀ : ℕ) (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2)
    (k : Fin (N + 1)) (hkLt : k.1 < Nat.floor (certMass * (n : ℝ)))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    {c_Q ε_area c_beta : ℝ} (hcQ0 : 0 ≤ c_Q) (hεHalf : ε_area ≤ 1 / 2) (hcBetaPos : 0 < c_beta)
    (hScaleRatio : egloScaleB n (egloMicroGridM p n) ≤ 2 * (((n / egloMicroGridM p n) ^ 2 : ℕ) : ℝ))
    (hAreaAcc : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card ≠ 0 →
      0 < polyArea p.R0 M_dir c ∧
      |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) /
          ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) - 1| ≤ ε_area)
    (hBetaLo : ∀ j : Fin (k.1 + 1), ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n j.1 d.1 (c.band1Band d))
    (hOpenLo : ∀ j : Fin (k.1 + 1),
      ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).A_cur j.1,
        (1 / 2 : ℝ) * ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) *
          concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j.1 c ≤
        (((pref j).openSet ∩ paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) ∧
        ((pref j).openSet ∩ paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card ≠ 0)
    (hQHat : ∀ j : Fin k.1,
      ∀ c₁ ∈ (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).A_cur j.1,
      ∀ ij : Fin (egloMicroGridM p n) × Fin (egloMicroGridM p n),
      ∀ (a : NonTrivCharIdx D₀) (isIm : Bool),
        (∑ σ₁ : Band1StateSig p.R0,
          |egloQHat (by omega : 0 < n) p.R0 M_dir (egloMicroGridM_pos p n) D₀
            (pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm|) ≤
        c_Q * egloScaleB n (egloMicroGridM p n) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j.1 c₁ *
          (egloEClock p n j.1) ^ ((6 : ℝ) / 5))
    (B₃ : MicroSubCell p.R0 (egloMicroGridM p n)) (a : NonTrivCharIdx D₀) (isIm : Bool)
    {q3 : ℝ} (hq3NN : 0 ≤ q3) :
    let hn : 0 < n := by omega
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st := pref (Fin.last k.1)
    let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
    let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
    (∑ c₂ ∈ spec.A_cur k.1,
      (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          |egloWhRhoHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃ a isIm| *
          concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₂ * q3)) ≤
      ((K_ref ^ 2 * (640000 : ℝ) * (640000 / c_beta)) / ((6 / 5 : ℝ) * p.c0)) *
        c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) *
        (48 * (1 / (n : ℝ)) * egloScaleB n m +
         (K_bdy : ℝ) * (m : ℝ) *
           ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
            (((n : ℝ) ^ 3) * Real.log (n : ℝ))) * egloScaleB n m) * q3 := by
  intro hn m hm spec st K_bdy K_ref
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  -- Step 1: Uniform bound on `(pCell j c / Q_j(c)) * qHat_j(c) ≤ 640000 / n²` and `* qSl_j(c) ≤ (640000 / c_beta) / n²`
  have hPickQHat : ∀ (j : Fin (k.1 + 1)) (c : PaperRefinedCell p.R0) (hc : c ∈ spec.A_cur j.1),
      (spec.pCell j.1 c / (((pref j).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j.1 c ≤
        (640000 : ℝ) / ((n : ℝ) ^ 2) := by
    intro j c hc
    have hjLt : j.1 < Nat.floor (certMass * (n : ℝ)) := lt_of_le_of_lt (Nat.le_of_lt_succ j.2) hkLt
    have hcFin : c ∈ paperRefinedCellFinset p.R0 M_dir :=
      (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hjLt hc).1
    have hLo := (hOpenLo j c hc).1
    have hNe := (hOpenLo j c hc).2
    have hQPos : (0 : ℝ) < (((pref j).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe)
    have hCNe : (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 :=
      fun h0 => hNe (by simp [Finset.card_eq_zero.mp h0])
    have hNPos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hCNe)
    have hpNN : 0 ≤ spec.pCell j.1 c := spec.hp0 j.1 c hc
    have hDiv : concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j.1 c /
        (((pref j).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ≤
        2 / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := by
      rw [div_le_div_iff₀ hQPos hNPos]; linarith
    have hPCell : spec.pCell j.1 c =
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n j.1) c * polyArea p.R0 M_dir c :=
      unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n j.1) hc
    have hVelLe : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n j.1) c ≤ 160000 :=
      stage_cell_velocity_le (certStageOfStep n j.1) c
    have hAreaDiv : polyArea p.R0 M_dir c / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ≤ 2 / ((n : ℝ) ^ 2) := by
      have hUp : polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ≤ 2 := by
        linarith [(abs_le.mp (hAreaAcc c hcFin hCNe).2).2, hεHalf]
      rw [div_le_div_iff₀ hNPos (sq_pos_of_pos hnPos)]
      have := (div_le_iff₀ hNPos).mp hUp; linarith
    calc _ = spec.pCell j.1 c *
              (concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j.1 c /
               (((pref j).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) := by ring
      _ ≤ spec.pCell j.1 c * (2 / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hDiv hpNN
      _ = 2 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n j.1) c *
          (polyArea p.R0 M_dir c / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) := by
            change spec.pCell j.1 c * _ = _; rw [hPCell]; ring
      _ ≤ 2 * 160000 * (2 / ((n : ℝ) ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hVelLe (by norm_num)) hAreaDiv
            (div_nonneg (hAreaAcc c hcFin hCNe).1.le hNPos.le) (by positivity)
      _ = (640000 : ℝ) / ((n : ℝ) ^ 2) := by ring
  have hPickQSl : ∀ (j : Fin (k.1 + 1)) (c : PaperRefinedCell p.R0) (hc : c ∈ spec.A_cur j.1),
      (spec.pCell j.1 c / (((pref j).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j.1 c ≤
        (640000 / c_beta) / ((n : ℝ) ^ 2) := by
    intro j c hc
    have hjLt : j.1 < Nat.floor (certMass * (n : ℝ)) := lt_of_le_of_lt (Nat.le_of_lt_succ j.2) hkLt
    have hcFin : c ∈ paperRefinedCellFinset p.R0 M_dir :=
      (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hjLt hc).1
    have hBeta := hBetaLo j c hcFin
    have hQSlPos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j.1 c := Real.exp_pos _
    have hQHatGe : c_beta * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j.1 c ≤
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j.1 c :=
      mul_le_mul_of_nonneg_right hBeta hQSlPos.le
    have hpDivNN : 0 ≤ spec.pCell j.1 c / (((pref j).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) :=
      div_nonneg (spec.hp0 j.1 c hc) (Nat.cast_nonneg _)
    have hMul := mul_le_mul_of_nonneg_left hQHatGe hpDivNN
    have hBase := hPickQHat j c hc
    have hComb : c_beta * ((spec.pCell j.1 c / (((pref j).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j.1 c) ≤
        (640000 : ℝ) / ((n : ℝ) ^ 2) := by linarith only [hMul, hBase]
    rw [show (640000 / c_beta) / ((n : ℝ) ^ 2) = ((640000 : ℝ) / ((n : ℝ) ^ 2)) / c_beta by ring]
    exact (le_div_iff₀ hcBetaPos).mpr (by linarith only [hComb])
  -- Step 2: Sum of `e_j^{6/5}` via `egloEClock_rpow_sum_le`:
  have hEClockSum : (∑ j : Fin k.1, (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) ≤
      ((n : ℝ) / (((6 / 5 : ℝ) * p.c0) * Real.log (n : ℝ))) * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) := by
    have hBase := egloEClock_rpow_sum_le p (by omega : 1 < n) (P := (6 : ℝ) / 5) (by norm_num) k.1
    rw [← Finset.mul_sum, Finset.sum_range] at hBase
    have hRatePos : 0 < Real.log (n : ℝ) / (n : ℝ) := div_pos hLogPos hnPos
    have hDiv := (le_div_iff₀' hRatePos).mpr hBase
    refine le_trans hDiv ?_
    have hDen : ((6 / 5 : ℝ) * p.c0) ≠ 0 := (mul_pos (by norm_num) hc0Pos).ne'
    have hEq : (egloEClock p n k.1) ^ ((6 : ℝ) / 5) / ((6 / 5 : ℝ) * p.c0) / (Real.log (n : ℝ) / (n : ℝ)) =
        ((n : ℝ) / (((6 / 5 : ℝ) * p.c0) * Real.log (n : ℝ))) * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) := by
      field_simp [hnPos.ne', hLogPos.ne', hDen] <;> ring
    exact le_of_eq hEq
  -- Step 3: Per `(c₁, c₂)` bound on `|egloWhRhoHat|`:
  let B_box : ℝ := 8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2
  have hBoxNN : 0 ≤ B_box := by dsimp only [B_box]; positivity
  have hPerPair : ∀ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∀ c₂ ∈ spec.A_cur k.1,
      |egloWhRhoHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃ a isIm| ≤
        ((640000 / c_beta) / ((n : ℝ) ^ 2)) * c_Q *
          (48 * egloRScale n m + egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) * B_box)) *
          (((n : ℝ) / (((6 / 5 : ℝ) * p.c0) * Real.log (n : ℝ))) * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) := by
    intro c₁ _ c₂ _
    have hT1Sum : egloScaleB n m * (∑ ij : Fin m × Fin m, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) ≤
        48 * egloRScale n m + egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) * B_box) := by
      have hS := egloScaleB_sum_egloT1_le (by omega : 2 ≤ n) hM hRB2 hm hScaleRatio c₁ c₂ B₃
      have hBT := egloBTrip_le_24_egloRScale M_dir hn3 hRB2 hm c₁ c₂ B₃
      dsimp only [K_bdy, B_box] at hS ⊢
      linarith only [hS, hBT]
    have hT1SumNN : 0 ≤ 48 * egloRScale n m + egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) * B_box) := by
      have := (egloRScale_pos (by omega : 2 ≤ n) m).le; have := (egloScaleB_pos n m).le; positivity
    unfold egloWhRhoHat
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hEachJ : ∀ j : Fin k.1,
        |if c₁ ∈ spec.A_cur j.1 then
            let stj := pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩
            let Qj := ((stj.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ)
            if Qj = 0 then 0 else
              (spec.pCell j.1 c₁ / Qj) *
                (∑ ij : Fin m × Fin m,
                  egloT1Hat hn p.R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                    (∑ σ₁ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ stj ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm))
          else 0| ≤
        (((640000 / c_beta) / ((n : ℝ) ^ 2)) * c_Q *
          (48 * egloRScale n m + egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) * B_box))) *
          (egloEClock p n j.1) ^ ((6 : ℝ) / 5) := by
      intro j
      by_cases hc₁Act : c₁ ∈ spec.A_cur j.1
      · simp only [hc₁Act, ↓reduceIte]
        set jF : Fin (k.1 + 1) := ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        have hNeJ : ((pref jF).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card ≠ 0 := (hOpenLo jF c₁ hc₁Act).2
        have hQjNe : (((pref jF).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr hNeJ
        simp only [hQjNe, ↓reduceIte]
        have hpDivNN : 0 ≤ spec.pCell j.1 c₁ / (((pref jF).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) :=
          div_nonneg (spec.hp0 j.1 c₁ hc₁Act) (Nat.cast_nonneg _)
        rw [abs_mul, abs_of_nonneg hpDivNN]
        let qSl1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j.1 c₁
        have hqSl1Pos : 0 < qSl1 := Real.exp_pos _
        have hInner : |∑ ij : Fin m × Fin m,
              egloT1Hat hn p.R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                (∑ σ₁ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ (pref jF) ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm)| ≤
            (c_Q * qSl1 * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) *
              (egloScaleB n m * ∑ ij : Fin m × Fin m, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_le_sum fun ij _ => ?_
          rw [abs_mul]
          have hT1Le := abs_egloT1Hat_le_egloT1 (M_dir := M_dir) (RB2 := RB2) hn hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃
          have hT1NN : 0 ≤ egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ :=
            le_trans (abs_nonneg _) hT1Le
          have hQLe : |∑ σ₁ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ (pref jF) ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm| ≤
              c_Q * egloScaleB n m * qSl1 * (egloEClock p n j.1) ^ ((6 : ℝ) / 5) :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (hQHat j c₁ hc₁Act ij a isIm)
          have hM := mul_le_mul hT1Le hQLe (abs_nonneg _) hT1NN
          linarith only [hM, show egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
              (c_Q * egloScaleB n m * qSl1 * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) =
            c_Q * qSl1 * (egloEClock p n j.1) ^ ((6 : ℝ) / 5) * egloScaleB n m *
              egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ by ring]
        have hInner2 : |∑ ij : Fin m × Fin m,
              egloT1Hat hn p.R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                (∑ σ₁ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ (pref jF) ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm)| ≤
            (c_Q * qSl1 * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) *
              (48 * egloRScale n m + egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) * B_box)) :=
          le_trans hInner (mul_le_mul_of_nonneg_left hT1Sum (by have := (egloEClock_pos p n j.1).le; positivity))
        have hPick := hPickQSl jF c₁ hc₁Act
        calc _ ≤ (spec.pCell j.1 c₁ / (((pref jF).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ)) *
                ((c_Q * qSl1 * (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) *
                  (48 * egloRScale n m + egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) * B_box))) :=
              mul_le_mul_of_nonneg_left hInner2 hpDivNN
          _ = ((spec.pCell j.1 c₁ / (((pref jF).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ)) * qSl1) *
                (c_Q * (48 * egloRScale n m + egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) * B_box)) *
                  (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) := by ring
          _ ≤ ((640000 / c_beta) / ((n : ℝ) ^ 2)) *
                (c_Q * (48 * egloRScale n m + egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) * B_box)) *
                  (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) :=
              mul_le_mul_of_nonneg_right hPick (by have := (egloEClock_pos p n j.1).le; positivity)
          _ = _ := by ring
      · simp only [hc₁Act, ↓reduceIte, abs_zero]
        have := (egloEClock_pos p n j.1).le; positivity
    calc ∑ j : Fin k.1, _
        ≤ ∑ j : Fin k.1,
            (((640000 / c_beta) / ((n : ℝ) ^ 2)) * c_Q *
              (48 * egloRScale n m + egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) * B_box))) *
              (egloEClock p n j.1) ^ ((6 : ℝ) / 5) := Finset.sum_le_sum fun j _ => hEachJ j
      _ = (((640000 / c_beta) / ((n : ℝ) ^ 2)) * c_Q *
            (48 * egloRScale n m + egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) * B_box))) *
            (∑ j : Fin k.1, (egloEClock p n j.1) ^ ((6 : ℝ) / 5)) := by rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hEClockSum (by positivity)
  -- Step 4: Sum over `c₂ ∈ spec.A_cur k.1` and `c₁ ∈ paperRefinedCellFinset`!
  let M_pair : ℝ := ((640000 / c_beta) / ((n : ℝ) ^ 2)) * c_Q *
      (48 * egloRScale n m + egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) * B_box)) *
      (((n : ℝ) / (((6 / 5 : ℝ) * p.c0) * Real.log (n : ℝ))) * (egloEClock p n k.1) ^ ((6 : ℝ) / 5))
  have hMpairNN : 0 ≤ M_pair := by
    dsimp only [M_pair]; have := (egloRScale_pos (by omega : 2 ≤ n) m).le
    have := (egloScaleB_pos n m).le; have := (egloEClock_pos p n k.1).le; positivity
  have hPerC2 : ∀ c₂ ∈ spec.A_cur k.1,
      (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          |egloWhRhoHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃ a isIm| *
          concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₂ * q3) ≤
        K_ref * ((640000 : ℝ) / ((n : ℝ) ^ 2)) * M_pair * q3 := by
    intro c₂ hc₂
    have hpDivNN : 0 ≤ spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
      div_nonneg (spec.hp0 k.1 c₂ hc₂) (Nat.cast_nonneg _)
    let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₂
    have hqHat2NN : 0 ≤ qHat2 := (mul_pos (Finset.prod_pos fun _ _ => betaTotOf_band1ParamOfLoad_pos _) (Real.exp_pos _)).le
    have hSumC1 : (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          |egloWhRhoHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃ a isIm| * qHat2 * q3) ≤
        K_ref * M_pair * qHat2 * q3 := by
      calc _ ≤ ∑ _c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (M_pair * qHat2 * q3) :=
            Finset.sum_le_sum fun c₁ hc₁ =>
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hPerPair c₁ hc₁ c₂ hc₂) hqHat2NN) hq3NN
        _ = K_ref * M_pair * qHat2 * q3 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hPick2 := hPickQHat (Fin.last k.1) c₂ hc₂
    calc _ ≤ (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
              (K_ref * M_pair * qHat2 * q3) := mul_le_mul_of_nonneg_left hSumC1 hpDivNN
      _ = K_ref * ((spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qHat2) *
            M_pair * q3 := by ring
      _ ≤ K_ref * ((640000 : ℝ) / ((n : ℝ) ^ 2)) * M_pair * q3 := by
          have h1 := mul_le_mul_of_nonneg_left hPick2 (Nat.cast_nonneg (α := ℝ) (paperRefinedCellFinset p.R0 M_dir).card)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hMpairNN) hq3NN
  have hActSub : spec.A_cur k.1 ⊆ paperRefinedCellFinset p.R0 M_dir := fun c hc =>
    (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hkLt hc).1
  have hCardLe : ((spec.A_cur k.1).card : ℝ) ≤ K_ref := Nat.cast_le.mpr (Finset.card_le_card hActSub)
  calc ∑ c₂ ∈ spec.A_cur k.1, _
      ≤ ∑ _c₂ ∈ spec.A_cur k.1, (K_ref * ((640000 : ℝ) / ((n : ℝ) ^ 2)) * M_pair * q3) :=
        Finset.sum_le_sum hPerC2
    _ = ((spec.A_cur k.1).card : ℝ) * (K_ref * ((640000 : ℝ) / ((n : ℝ) ^ 2)) * M_pair * q3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K_ref * (K_ref * ((640000 : ℝ) / ((n : ℝ) ^ 2)) * M_pair * q3) :=
        mul_le_mul_of_nonneg_right hCardLe (by positivity)
    _ = ((K_ref ^ 2 * (640000 : ℝ) * (640000 / c_beta)) / ((6 / 5 : ℝ) * p.c0)) *
          c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) *
          (48 * (1 / (n : ℝ)) * egloScaleB n m +
           (K_bdy : ℝ) * (m : ℝ) * (B_box / (((n : ℝ) ^ 3) * Real.log (n : ℝ))) * egloScaleB n m) * q3 := by
        dsimp only [M_pair]; unfold egloRScale
        have hDen : ((6 / 5 : ℝ) * p.c0) ≠ 0 := (mul_pos (by norm_num) hc0Pos).ne'
        field_simp [hnPos.ne', hLogPos.ne', hDen, hcBetaPos.ne'] <;> ring

/-- Chebyshev micro-grid distance between micro-square `ij` and `B₃`. -/
def microGridDist {R0 m : ℕ} (ij : Fin m × Fin m) (B₃ : MicroSubCell R0 m) : ℕ :=
  max (Int.natAbs ((ij.1.1 : ℤ) - (B₃.ix.1 : ℤ))) (Int.natAbs ((ij.2.1 : ℤ) - (B₃.iy.1 : ℤ)))

/-- Coordinate separation between points in micro-squares separated by `d ≥ 2`:
    `|u - v| ≥ (d - 1) * (n / m)`. -/
private lemma microCoord_far_sep {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {i j : Fin m} {x y : ℕ} (hx : (m * x) / n = i.1) (hy : (m * y) / n = j.1)
    {d : ℕ} (hd2 : 2 ≤ d) (hDist : d ≤ Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))) :
    (d - 1) * (n / m) ≤ Int.natAbs ((x : ℤ) - (y : ℤ)) := by
  have h1 := microCoord_bounds hn hm hx
  have h2 := microCoord_bounds hn hm hy
  have hMulLe : m * (n / m) ≤ n := Nat.mul_div_le n m
  by_cases hij : i.1 ≤ j.1
  · have hGe : i.1 + d ≤ j.1 := by omega
    have hGap : (d - 1) * n < m * y - m * x ∨ (d - 1) * n ≤ m * y - m * x := by
      right
      have hA : (i.1 + 1 + (d - 1)) * n ≤ j.1 * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul] at hA; omega
    have hMxy : (d - 1) * (m * (n / m)) ≤ m * (y - x) := by
      have hStep : (d - 1) * (m * (n / m)) ≤ (d - 1) * n := Nat.mul_le_mul_left _ hMulLe
      have hSub : m * y - m * x = m * (y - x) := (Nat.mul_sub m y x).symm
      omega
    have hLe : m * ((d - 1) * (n / m)) ≤ m * (y - x) := by
      rw [← mul_assoc, mul_comm m (d - 1), mul_assoc]; exact hMxy
    have hYX : (d - 1) * (n / m) ≤ y - x := Nat.le_of_mul_le_mul_left hLe hm
    have hXY : x ≤ y := by
      by_contra hLt; push Not at hLt
      have : m * y < m * x := Nat.mul_lt_mul_of_pos_left hLt hm
      have hA : (i.1 + 1) * n ≤ j.1 * n := Nat.mul_le_mul_right n (by omega)
      omega
    omega
  · have hGe : j.1 + d ≤ i.1 := by omega
    have hGap : (d - 1) * n ≤ m * x - m * y := by
      have hA : (j.1 + 1 + (d - 1)) * n ≤ i.1 * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul] at hA; omega
    have hMxy : (d - 1) * (m * (n / m)) ≤ m * (x - y) := by
      have hStep : (d - 1) * (m * (n / m)) ≤ (d - 1) * n := Nat.mul_le_mul_left _ hMulLe
      have hSub : m * x - m * y = m * (x - y) := (Nat.mul_sub m x y).symm
      omega
    have hLe : m * ((d - 1) * (n / m)) ≤ m * (x - y) := by
      rw [← mul_assoc, mul_comm m (d - 1), mul_assoc]; exact hMxy
    have hXY : (d - 1) * (n / m) ≤ x - y := Nat.le_of_mul_le_mul_left hLe hm
    have hYX : y ≤ x := by
      by_contra hLt; push Not at hLt
      have : m * x < m * y := Nat.mul_lt_mul_of_pos_left hLt hm
      have hA : (j.1 + 1) * n ≤ i.1 * n := Nat.mul_le_mul_right n (by omega)
      omega
    omega

/-- **POINTWISE DECAYING BOUND ON `egloT2 c₁ ⟨c₂, ij⟩ B₃` IN MICRO-GRID DISTANCE `microGridDist`**:
    Combines `sum_egloT1_le_box_bound` (for `D_ij ≤ 3`) and `band3CollinearPairs_far_box_univ_le`
    (for `4 ≤ D_ij`) with ZERO sliver blow-up! -/
theorem egloT2_le_div_microGridDist {n R0 M_dir RB2 m : ℕ}
    (hn2 : 2 ≤ n) (hRB2 : 1 ≤ RB2) (hm : 0 < m) (hmn : m ≤ n)
    (hRB2Ratio : (n : ℝ) / (RB2 : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ))
    (c₁ c₂ : PaperRefinedCell R0) (ij : Fin m × Fin m) (B₃ : MicroSubCell R0 m) :
    egloT2 (by omega : 0 < n) R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ ≤
      48 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) /
        ((max 1 (microGridDist ij B₃) : ℕ) : ℝ) := by
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have h1LogGe1 : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith only [hLogNN]
  let L : ℕ := n / m + 1
  have hLPos : (0 : ℝ) < (L : ℝ) := by dsimp only [L]; positivity
  have hLLe2n : (L : ℝ) ≤ 2 * (n : ℝ) := by
    have hDivLe : n / m ≤ n := Nat.div_le_self n m
    have hNat : n / m + 1 ≤ 2 * n := by omega
    exact_mod_cast hNat
  let D : ℕ := microGridDist ij B₃
  have hMaxPos : (0 : ℝ) < ((max 1 D : ℕ) : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  by_cases hD4 : 4 ≤ D
  · -- Far regime (`4 ≤ D`): use `band3CollinearPairs_far_box_univ_le` with `R_min = (D - 2) * (n / m)`!
    have hMaxEq : max 1 D = D := max_eq_right (by omega)
    rw [hMaxEq]
    unfold egloT2
    by_cases hCard0 : ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) = 0
    · simp only [hCard0, ↓reduceIte]; positivity
    · simp only [hCard0, ↓reduceIte]
      have hCardPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) :=
        lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hCard0)
      rw [div_le_iff₀ hCardPos]
      by_cases hB3Ne : (microSubCellPts hn R0 M_dir hm B₃).Nonempty
      · -- Construct the tight box `[x₀, x₀ + L) × [y₀, y₀ + L)` anchored at `(px, py) ∈ B₃`:
        let S3 := microSubCellPts hn R0 M_dir hm B₃
        let x₀ := (S3.image fun p => p.1.1).min' (hB3Ne.image _)
        let y₀ := (S3.image fun p => p.2.1).min' (hB3Ne.image _)
        obtain ⟨px, hpxS, hpxEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hB3Ne.image fun p => p.1.1))
        obtain ⟨py, hpyS, hpyEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hB3Ne.image fun p => p.2.1))
        let Box : Finset (Fin n × Fin n) := Finset.univ.filter fun p =>
          x₀ ≤ p.1.1 ∧ p.1.1 < x₀ + L ∧ y₀ ≤ p.2.1 ∧ p.2.1 < y₀ + L
        have hS3Sub : S3 ⊆ Box := fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ p,
          Finset.min'_le _ p.1.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩),
          by
            have h1 := (abs_le.mp (microSubCellPts_coord_diff_le hn R0 M_dir hm B₃ hp hpxS).1).2
            change (p.1.1 : ℤ) - (px.1.1 : ℤ) ≤ (n / m : ℤ) at h1
            have : px.1.1 = x₀ := hpxEq; dsimp only [L]; omega,
          Finset.min'_le _ p.2.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩),
          by
            have h1 := (abs_le.mp (microSubCellPts_coord_diff_le hn R0 M_dir hm B₃ hp hpyS).2).2
            change (p.2.1 : ℤ) - (py.2.1 : ℤ) ≤ (n / m : ℤ) at h1
            have : py.2.1 = y₀ := hpyEq; dsimp only [L]; omega⟩
        let R_min : ℕ := (D - 2) * (n / m)
        have hNM1 : 1 ≤ n / m := Nat.div_pos hmn hm
        have hRmin1 : 1 ≤ R_min := Nat.mul_pos (by omega) hNM1
        -- Reindex `∑ v ∈ S3, band3CollinearPairs RB2 v c₁ B₂ = ∑ w ∈ B₂, band3CollinearPairs RB2 w S3 c₁`:
        have hSwapSum : (∑ v ∈ S3, (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
              (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ)) =
            ∑ w ∈ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
              (band3CollinearPairs RB2 w S3 (paperRefinedCellPts hn R0 M_dir c₁) : ℝ) := by
          have hPerV : ∀ v ∈ S3, (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ) =
              ∑ w ∈ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
                (band3CollinearPairs RB2 v {w} (paperRefinedCellPts hn R0 M_dir c₁) : ℝ) := fun v _ => by
            rw [band3CollinearPairs_symm]
            have hBi := band3CollinearPairs_biUnion RB2 v
              (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) (fun w => {w})
              (fun a _ b _ hNe => Finset.disjoint_singleton.mpr hNe)
              ({0} : Finset (Fin 1)) (fun _ => paperRefinedCellPts hn R0 M_dir c₁) (by simp)
            have hU1 : ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).biUnion fun w => ({w} : Finset _)) =
                microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ := by ext x; simp
            have hU2 : (({0} : Finset (Fin 1)).biUnion fun _ => paperRefinedCellPts hn R0 M_dir c₁) =
                paperRefinedCellPts hn R0 M_dir c₁ := by simp
            rw [hU1, hU2] at hBi
            simpa only [Finset.sum_singleton] using hBi
          rw [Finset.sum_congr rfl hPerV, Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          exact_mod_cast sum_band3CollinearPairs_singleton_eq RB2 S3 (paperRefinedCellPts hn R0 M_dir c₁) w
        rw [hSwapSum]
        have hPerW : ∀ w ∈ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
            (band3CollinearPairs RB2 w S3 (paperRefinedCellPts hn R0 M_dir c₁) : ℝ) ≤
              48 * (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) / (D : ℝ) := by
          intro w hw
          have hwSq := (Finset.mem_filter.mp (microSubCellPts_subset_square hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ hw)).2
          have hwx : (m * w.1.1) / n = ij.1.1 := congrArg (fun q : Fin m × Fin m => q.1.1) hwSq
          have hwy : (m * w.2.1) / n = ij.2.1 := congrArg (fun q : Fin m × Fin m => q.2.1) hwSq
          have hpxSq := (Finset.mem_filter.mp (microSubCellPts_subset_square hn R0 M_dir hm B₃ hpxS)).2
          have hpxx : (m * px.1.1) / n = B₃.ix.1 := congrArg (fun q : Fin m × Fin m => q.1.1) hpxSq
          have hpySq := (Finset.mem_filter.mp (microSubCellPts_subset_square hn R0 M_dir hm B₃ hpyS)).2
          have hpyy : (m * py.2.1) / n = B₃.iy.1 := congrArg (fun q : Fin m × Fin m => q.2.1) hpySq
          have hFar : ∀ v ∈ Box, R_min ≤ rInfVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) := by
            intro v hv
            rcases (Finset.mem_filter.mp hv).2 with ⟨hxlo, hxhi, hylo, hyhi⟩
            have hDCase : D = Int.natAbs ((ij.1.1 : ℤ) - (B₃.ix.1 : ℤ)) ∨
                D = Int.natAbs ((ij.2.1 : ℤ) - (B₃.iy.1 : ℤ)) := max_choice _ _
            rcases hDCase with hDx | hDy
            · have hSep := microCoord_far_sep hn hm hwx hpxx (by omega) (le_of_eq hDx)
              have hvx : x₀ ≤ v.1.1 ∧ v.1.1 ≤ x₀ + (n / m) := by dsimp only [L] at hxhi; omega
              have hEqX : px.1.1 = x₀ := hpxEq
              have hTri : R_min ≤ Int.natAbs ((v.1.1 : ℤ) - (w.1.1 : ℤ)) := by
                have hSub : (D - 2) * (n / m) + (n / m) = (D - 1) * (n / m) := by
                  rw [← Nat.succ_mul]; congr 1; omega
                dsimp only [R_min]; omega
              exact le_trans hTri (le_max_left _ _)
            · have hSep := microCoord_far_sep hn hm hwy hpyy (by omega) (le_of_eq hDy)
              have hvy : y₀ ≤ v.2.1 ∧ v.2.1 ≤ y₀ + (n / m) := by dsimp only [L] at hyhi; omega
              have hEqY : py.2.1 = y₀ := hpyEq
              have hTri : R_min ≤ Int.natAbs ((v.2.1 : ℤ) - (w.2.1 : ℤ)) := by
                have hSub : (D - 2) * (n / m) + (n / m) = (D - 1) * (n / m) := by
                  rw [← Nat.succ_mul]; congr 1; omega
                dsimp only [R_min]; omega
              exact le_trans hTri (le_max_right _ _)
          have hMono : (band3CollinearPairs RB2 w S3 (paperRefinedCellPts hn R0 M_dir c₁) : ℝ) ≤
              (band3CollinearPairs RB2 w Box Finset.univ : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
              (Finset.product_subset_product hS3Sub (Finset.subset_univ _)))
          have hFarBd := band3CollinearPairs_far_box_univ_le hn2 hRB2 hRmin1 x₀ y₀ w hFar
          -- `4 * R_min ≥ D * L` since `2 * (D - 2) ≥ D` (`D ≥ 4`) and `2 * (n / m) ≥ L` (`n / m ≥ 1`)!
          have h4Rmin : (D : ℝ) * (L : ℝ) ≤ 4 * (R_min : ℝ) := by
            have hNat : D * L ≤ 4 * R_min := by
              have hA : D ≤ 2 * (D - 2) := by omega
              have hB : L ≤ 2 * (n / m) := by dsimp only [L]; omega
              calc D * L ≤ (2 * (D - 2)) * (2 * (n / m)) := Nat.mul_le_mul hA hB
                _ = 4 * ((D - 2) * (n / m)) := by ring
            exact_mod_cast hNat
          have hRminPos : (0 : ℝ) < (R_min : ℝ) := Nat.cast_pos.mpr hRmin1
          have hDPos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
          have hFrac : 2 * (n : ℝ) / (R_min : ℝ) ≤ 8 * (n : ℝ) / ((D : ℝ) * (L : ℝ)) := by
            rw [div_le_div_iff₀ hRminPos (mul_pos hDPos hLPos)]
            nlinarith only [h4Rmin, hnPos]
          have hBrack : (L : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) + 2 * (L : ℝ) * ((n : ℝ) / (RB2 : ℝ)) +
                ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ 4 * (L : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) := by
            have h1 : 2 * (L : ℝ) * ((n : ℝ) / (RB2 : ℝ)) ≤ 2 * (L : ℝ) ^ 2 := by
              nlinarith only [hRB2Ratio, hLPos]
            have h2 : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ (L : ℝ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hRB2Ratio 2
            nlinarith only [h1, h2, h1LogGe1, sq_nonneg (L : ℝ)]
          calc (band3CollinearPairs RB2 w S3 (paperRefinedCellPts hn R0 M_dir c₁) : ℝ)
              ≤ (band3CollinearPairs RB2 w Box Finset.univ : ℝ) := hMono
            _ ≤ (2 * (n : ℝ) / (R_min : ℝ)) *
                  ((L : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) + 2 * (L : ℝ) * ((n : ℝ) / (RB2 : ℝ)) +
                    ((n : ℝ) / (RB2 : ℝ)) ^ 2) := hFarBd
            _ ≤ (8 * (n : ℝ) / ((D : ℝ) * (L : ℝ))) * (4 * (L : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) :=
                mul_le_mul hFrac hBrack (by positivity) (by positivity)
            _ = 32 * (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) / (D : ℝ) := by
                field_simp [hDPos.ne', hLPos.ne'] <;> ring
            _ ≤ 48 * (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) / (D : ℝ) := by
                have hNN : 0 ≤ (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) / (D : ℝ) := by positivity
                linarith only [hNN, show 32 * (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) / (D : ℝ) =
                  32 * ((n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) / (D : ℝ)) by ring,
                  show 48 * (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) / (D : ℝ) =
                  48 * ((n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) / (D : ℝ)) by ring]
        calc ∑ w ∈ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
                (band3CollinearPairs RB2 w S3 (paperRefinedCellPts hn R0 M_dir c₁) : ℝ)
            ≤ ∑ _w ∈ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩,
                (48 * (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) / (D : ℝ)) :=
              Finset.sum_le_sum hPerW
          _ = ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) *
                (48 * (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) / (D : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = _ := by ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hB3Ne
        rw [hB3Ne, Finset.sum_empty]; positivity
  · -- Near regime (`D ≤ 3`): reuse `sum_egloT1_le_box_bound` with `A = {c₁}`!
    have hMaxLe3 : ((max 1 D : ℕ) : ℝ) ≤ 3 := by
      have : max 1 D ≤ 3 := by omega
      exact_mod_cast this
    have hBox := sum_egloT1_le_box_bound hn2 R0 M_dir RB2 hRB2 hm ({c₁} : Finset _) ⟨c₂, ij.1, ij.2⟩ B₃
    rw [Finset.sum_singleton, egloT1_eq_egloT2_swap] at hBox
    have hSqLe : 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ 8 * (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) := by
      have h1 : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hRB2Ratio 2
      have h2 : 4 * (L : ℝ) ^ 2 ≤ 8 * (n : ℝ) * (L : ℝ) := by nlinarith only [hLLe2n, hLPos]
      nlinarith only [h1, h2, h1LogGe1, hLPos, hnPos]
    have h16 : egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ ≤
        16 * (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) := by
      dsimp only [L] at hSqLe ⊢; linarith only [hBox, hSqLe]
    rw [le_div_iff₀ hMaxPos]
    have hNN : 0 ≤ (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) := by positivity
    calc egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ * ((max 1 D : ℕ) : ℝ)
        ≤ (16 * (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ))) * 3 :=
          mul_le_mul h16 hMaxLe3 hMaxPos.le (by positivity)
      _ = 48 * (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) := by ring

/-- Exact 2D shell sum `∑ ij : Fin m × Fin m, 1 / (max 1 (microGridDist ij B₃))² ≤ 13 * (1 + ln n)`. -/
theorem sum_inv_sq_max_one_microGridDist_le {n R0 m : ℕ}
    (hn2 : 2 ≤ n) (hm : 0 < m) (hmn : m ≤ n) (B₃ : MicroSubCell R0 m) :
    (∑ ij : Fin m × Fin m, (1 : ℝ) / (((max 1 (microGridDist ij B₃) : ℕ) : ℝ) ^ 2)) ≤
      13 * (1 + Real.log (n : ℝ)) := by
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hMaps : ∀ ij ∈ (Finset.univ : Finset (Fin m × Fin m)), microGridDist ij B₃ ∈ Finset.range m := fun ij _ => by
    refine Finset.mem_range.mpr ?_
    unfold microGridDist
    have h1 := ij.1.2; have h2 := ij.2.2; have h3 := B₃.ix.2; have h4 := B₃.iy.2
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hMaps]
  have hFiber0 : (∑ ij ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => microGridDist ij B₃ = 0),
        (1 : ℝ) / (((max 1 (microGridDist ij B₃) : ℕ) : ℝ) ^ 2)) ≤ 1 := by
    have hSub : (Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => microGridDist ij B₃ = 0) ⊆
        {(B₃.ix, B₃.iy)} := by
      intro ij hij
      have h0 : microGridDist ij B₃ = 0 := (Finset.mem_filter.mp hij).2
      unfold microGridDist at h0
      have h0x : Int.natAbs ((ij.1.1 : ℤ) - (B₃.ix.1 : ℤ)) = 0 :=
        Nat.eq_zero_of_le_zero (h0 ▸ le_max_left _ _)
      have h0y : Int.natAbs ((ij.2.1 : ℤ) - (B₃.iy.1 : ℤ)) = 0 :=
        Nat.eq_zero_of_le_zero (h0 ▸ le_max_right _ _)
      rw [Finset.mem_singleton]
      have hEqX : ij.1.1 = B₃.ix.1 := by omega
      have hEqY : ij.2.1 = B₃.iy.1 := by omega
      exact Prod.ext (Fin.ext hEqX) (Fin.ext hEqY)
    calc _ ≤ ∑ ij ∈ ({(B₃.ix, B₃.iy)} : Finset (Fin m × Fin m)),
              (1 : ℝ) / (((max 1 (microGridDist ij B₃) : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ = 1 := by
          rw [Finset.sum_singleton]; unfold microGridDist; norm_num
  have hFiberPos : ∀ d : ℕ, 1 ≤ d →
      (∑ ij ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => microGridDist ij B₃ = d),
        (1 : ℝ) / (((max 1 (microGridDist ij B₃) : ℕ) : ℝ) ^ 2)) ≤ 12 / (d : ℝ) := by
    intro d hd1
    have hEqVal : (∑ ij ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => microGridDist ij B₃ = d),
          (1 : ℝ) / (((max 1 (microGridDist ij B₃) : ℕ) : ℝ) ^ 2)) =
        (((Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => microGridDist ij B₃ = d)).card : ℝ) *
          ((1 : ℝ) / ((d : ℝ) ^ 2)) := by
      have hCon : ∀ ij ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => microGridDist ij B₃ = d),
          (1 : ℝ) / (((max 1 (microGridDist ij B₃) : ℕ) : ℝ) ^ 2) = (1 : ℝ) / ((d : ℝ) ^ 2) := fun ij hij => by
        rw [(Finset.mem_filter.mp hij).2, max_eq_right hd1]
      rw [Finset.sum_congr rfl hCon, Finset.sum_const, nsmul_eq_mul]
    rw [hEqVal]
    -- Bound the `d`-shell cardinality by `12 * d`:
    let SxEq : Finset (Fin m) := Finset.univ.filter fun i => Int.natAbs ((i.1 : ℤ) - (B₃.ix.1 : ℤ)) = d
    let SyEq : Finset (Fin m) := Finset.univ.filter fun j => Int.natAbs ((j.1 : ℤ) - (B₃.iy.1 : ℤ)) = d
    let SxLe : Finset (Fin m) := Finset.univ.filter fun i => Int.natAbs ((i.1 : ℤ) - (B₃.ix.1 : ℤ)) ≤ d
    let SyLe : Finset (Fin m) := Finset.univ.filter fun j => Int.natAbs ((j.1 : ℤ) - (B₃.iy.1 : ℤ)) ≤ d
    have hCardEq : ∀ (c : Fin m), (Finset.univ.filter fun i : Fin m => Int.natAbs ((i.1 : ℤ) - (c.1 : ℤ)) = d).card ≤ 2 := by
      intro c
      have hInj : Set.InjOn (fun i : Fin m => decide (i.1 < c.1))
          ((Finset.univ.filter fun i : Fin m => Int.natAbs ((i.1 : ℤ) - (c.1 : ℤ)) = d) : Set (Fin m)) := by
        intro a ha b hb hEq
        have ha' : Int.natAbs ((a.1 : ℤ) - (c.1 : ℤ)) = d := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hb' : Int.natAbs ((b.1 : ℤ) - (c.1 : ℤ)) = d := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        have hIff : a.1 < c.1 ↔ b.1 < c.1 := by simpa only [decide_eq_decide] using hEq
        apply Fin.ext
        by_cases hlt : a.1 < c.1
        · have hltB : b.1 < c.1 := hIff.mp hlt; omega
        · have hltB : ¬ b.1 < c.1 := mt hIff.mpr hlt; omega
      calc _ = ((Finset.univ.filter fun i : Fin m => Int.natAbs ((i.1 : ℤ) - (c.1 : ℤ)) = d).image
                  (fun i : Fin m => decide (i.1 < c.1))).card := (Finset.card_image_of_injOn hInj).symm
        _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 2 := by decide
    have hCardLe : ∀ (c : Fin m), (Finset.univ.filter fun i : Fin m => Int.natAbs ((i.1 : ℤ) - (c.1 : ℤ)) ≤ d).card ≤ 2 * d + 1 := by
      intro c
      have hInj : Set.InjOn (fun i : Fin m => i.1 + d - c.1)
          ((Finset.univ.filter fun i : Fin m => Int.natAbs ((i.1 : ℤ) - (c.1 : ℤ)) ≤ d) : Set (Fin m)) := by
        intro a ha b hb hEq
        have ha' : Int.natAbs ((a.1 : ℤ) - (c.1 : ℤ)) ≤ d := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hb' : Int.natAbs ((b.1 : ℤ) - (c.1 : ℤ)) ≤ d := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        dsimp only at hEq
        exact Fin.ext (by omega)
      have hSub : (Finset.univ.filter fun i : Fin m => Int.natAbs ((i.1 : ℤ) - (c.1 : ℤ)) ≤ d).image
            (fun i : Fin m => i.1 + d - c.1) ⊆ Finset.range (2 * d + 1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
        have hi' : Int.natAbs ((i.1 : ℤ) - (c.1 : ℤ)) ≤ d := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (by omega)
      calc _ = ((Finset.univ.filter fun i : Fin m => Int.natAbs ((i.1 : ℤ) - (c.1 : ℤ)) ≤ d).image
                  (fun i : Fin m => i.1 + d - c.1)).card := (Finset.card_image_of_injOn hInj).symm
        _ ≤ (Finset.range (2 * d + 1)).card := Finset.card_le_card hSub
        _ = 2 * d + 1 := Finset.card_range _
    have hShellSub : (Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => microGridDist ij B₃ = d) ⊆
        (SxEq ×ˢ SyLe) ∪ (SxLe ×ˢ SyEq) := by
      intro ij hij
      have hd : microGridDist ij B₃ = d := (Finset.mem_filter.mp hij).2
      unfold microGridDist at hd
      have hLx : Int.natAbs ((ij.1.1 : ℤ) - (B₃.ix.1 : ℤ)) ≤ d := le_trans (le_max_left _ _) (le_of_eq hd)
      have hLy : Int.natAbs ((ij.2.1 : ℤ) - (B₃.iy.1 : ℤ)) ≤ d := le_trans (le_max_right _ _) (le_of_eq hd)
      rcases max_choice (Int.natAbs ((ij.1.1 : ℤ) - (B₃.ix.1 : ℤ)))
          (Int.natAbs ((ij.2.1 : ℤ) - (B₃.iy.1 : ℤ))) with hX | hY
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX.symm.trans hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLy⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY.symm.trans hd⟩⟩)
    have hShellCard : ((Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => microGridDist ij B₃ = d)).card ≤ 12 * d := by
      calc _ ≤ ((SxEq ×ˢ SyLe) ∪ (SxLe ×ˢ SyEq)).card := Finset.card_le_card hShellSub
        _ ≤ (SxEq ×ˢ SyLe).card + (SxLe ×ˢ SyEq).card := Finset.card_union_le _ _
        _ = SxEq.card * SyLe.card + SxLe.card * SyEq.card := by rw [Finset.card_product, Finset.card_product]
        _ ≤ 2 * (2 * d + 1) + (2 * d + 1) * 2 :=
            Nat.add_le_add (Nat.mul_le_mul (hCardEq B₃.ix) (hCardLe B₃.iy))
              (Nat.mul_le_mul (hCardLe B₃.ix) (hCardEq B₃.iy))
        _ ≤ 12 * d := by omega
    have hShellR : (((Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => microGridDist ij B₃ = d)).card : ℝ) ≤
        12 * (d : ℝ) := by exact_mod_cast hShellCard
    have hdPos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    calc _ ≤ (12 * (d : ℝ)) * ((1 : ℝ) / ((d : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hShellR (by positivity)
      _ = 12 / (d : ℝ) := by field_simp [hdPos.ne'] <;> ring
  -- Split `Finset.range m` into `{0}` and `Finset.Icc 1 (m - 1)`:
  have hSplit : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
    ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hSplit, Finset.sum_insert (by simp)]
  by_cases hm1 : m = 1
  · subst hm1
    have hEmp : Finset.Icc 1 0 = ∅ := by decide
    rw [hEmp, Finset.sum_empty]; linarith only [hFiber0, hLogNN]
  · have hmSub1 : 1 ≤ m - 1 := by omega
    have hHarm := (harmonic_sum_bounds hmSub1).2
    have hLogLe : Real.log ((m - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hmSub1) (by exact_mod_cast (by omega : m - 1 ≤ n))
    have hPosSum : (∑ d ∈ Finset.Icc 1 (m - 1),
          ∑ ij ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => microGridDist ij B₃ = d),
            (1 : ℝ) / (((max 1 (microGridDist ij B₃) : ℕ) : ℝ) ^ 2)) ≤ 12 * (1 + Real.log (n : ℝ)) := by
      calc _ ≤ ∑ d ∈ Finset.Icc 1 (m - 1), (12 / (d : ℝ)) :=
            Finset.sum_le_sum fun d hd => hFiberPos d (Finset.mem_Icc.mp hd).1
        _ = 12 * ∑ d ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / (d : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 12 * (1 + Real.log ((m - 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hHarm (by norm_num)
        _ ≤ 12 * (1 + Real.log (n : ℝ)) := by linarith only [hLogLe]
    linarith only [hFiber0, hPosSum, hLogNN]

/-- **ELEMENTARY `L²` KERNEL BOUND FOR `egloT2`** (ZERO integrals, ZERO sliver blow-up):
    `∑ ij ∈ S_ne, (egloT2 c₁ ⟨c₂, ij⟩ B₃)² * N_{B₂} ≤ 29952 * n² * (egloScaleB n m)² * (1 + ln n)³`! -/
theorem egloT2_L2_sum_le {n R0 M_dir RB2 m : ℕ}
    (hn2 : 2 ≤ n) (hRB2 : 1 ≤ RB2) (hm : 0 < m) (hmn : m ≤ n)
    (hRB2Ratio : (n : ℝ) / (RB2 : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    let hn : 0 < n := by omega
    let S_ne := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card ≠ 0
    (∑ ij ∈ S_ne,
      (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ^ 2 *
        ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      29952 * ((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3 := by
  intro hn S_ne
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  let C0 : ℝ := 48 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ))
  have hC0NN : 0 ≤ C0 := by dsimp only [C0]; positivity
  have hPer : ∀ ij ∈ S_ne,
      (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ^ 2 *
        ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) ≤
      (C0 ^ 2 * egloScaleB n m) * ((1 : ℝ) / (((max 1 (microGridDist ij B₃) : ℕ) : ℝ) ^ 2)) := by
    intro ij _
    have hT2NN : 0 ≤ egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ := by
      unfold egloT2; dsimp only; split_ifs
      · exact le_rfl
      · exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hT2Le := egloT2_le_div_microGridDist (M_dir := M_dir) hn2 hRB2 hm hmn hRB2Ratio c₁ c₂ ij B₃
    have hSq : (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ^ 2 ≤
        (C0 / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hT2NN hT2Le 2
    have hCard := microSubCellPts_card_le_scaleB hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩
    calc _ ≤ (C0 / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ)) ^ 2 * egloScaleB n m :=
          mul_le_mul hSq hCard (Nat.cast_nonneg _) (sq_nonneg _)
      _ = (C0 ^ 2 * egloScaleB n m) * ((1 : ℝ) / (((max 1 (microGridDist ij B₃) : ℕ) : ℝ) ^ 2)) := by
          rw [div_pow]; ring
  have hSumInv := sum_inv_sq_max_one_microGridDist_le hn2 hm hmn B₃
  calc ∑ ij ∈ S_ne, _
      ≤ ∑ ij ∈ S_ne, (C0 ^ 2 * egloScaleB n m) * ((1 : ℝ) / (((max 1 (microGridDist ij B₃) : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum hPer
    _ ≤ ∑ ij : Fin m × Fin m, (C0 ^ 2 * egloScaleB n m) * ((1 : ℝ) / (((max 1 (microGridDist ij B₃) : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => mul_nonneg (mul_nonneg (sq_nonneg _) (egloScaleB_pos n m).le) (by positivity))
    _ = (C0 ^ 2 * egloScaleB n m) *
          ∑ ij : Fin m × Fin m, (1 : ℝ) / (((max 1 (microGridDist ij B₃) : ℕ) : ℝ) ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ (C0 ^ 2 * egloScaleB n m) * (13 * (1 + Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hSumInv (mul_nonneg (sq_nonneg _) (egloScaleB_pos n m).le)
    _ = 29952 * ((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3 := by
        dsimp only [C0]; unfold egloScaleB; push_cast; ring

/-- Full interior micro-squares inside refined cell `c` (zero boundary slivers: every `ij ∈ fullMicroSquares`
    has `microSubCellPts = microSquarePts` and `(n / m)² ≤ N_B ≤ egloScaleB n m ≤ 2 * N_B`!). -/
noncomputable def fullMicroSquares {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (c : PaperRefinedCell R0) : Finset (Fin m × Fin m) :=
  (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
    microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c

lemma microSubCellPts_eq_square_of_mem_full {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    {c : PaperRefinedCell R0} {ij : Fin m × Fin m}
    (hij : ij ∈ fullMicroSquares hn R0 M_dir hm c) :
    microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩ = microSquarePts hn hm ij.1 ij.2 := by
  have hSub := (Finset.mem_filter.mp hij).2
  ext p; rw [mem_microSubCellPts_iff]; unfold microSquarePts
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨hSub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), h⟩⟩

/-- **SLIVER-FREE STAGE-WISE `2^D`-STATE `L²` CHARACTER ENERGY (`charEnergyStageInt`)**:
    Identical to `charEnergyStage` restricted to full interior micro-squares `fullMicroSquares c`
    (so every active term satisfies `(n / m)² ≤ N_B ≤ egloScaleB n m ≤ 2 * N_B`, eliminating
    boundary-sliver `egloScaleB / N_B` blowup while retaining exact Cauchy–Schwarz control over
    all interior micro-squares!). -/
noncomputable def charEnergyStageInt {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (idx : CharEnergyIdx D₀) : ℝ :=
  ∑ c ∈ paperRefinedCellFinset R0 M_dir,
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass idx.2.2 c *
    ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
      (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
        ((charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2 +
         ∑ σ : Band1StateSig R0,
           (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2)

lemma charEnergyStageInt_nonneg {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (idx : CharEnergyIdx D₀) :
    0 ≤ charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st idx := by
  unfold charEnergyStageInt
  refine Finset.sum_nonneg fun c _ =>
    mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (Finset.sum_nonneg fun ij _ => ?_)
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Exact weighted Cauchy–Schwarz control of interior micro-square sums by `charEnergyStageInt`! -/
theorem charEnergyStageInt_controls_weighted_sum
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (idx : CharEnergyIdx D₀) (c : PaperRefinedCell R0)
    (hcMem : c ∈ paperRefinedCellFinset R0 M_dir)
    (huPos : 0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass idx.2.2 c)
    (K : Fin m × Fin m → ℝ) :
    let u_s := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass idx.2.2 c
    let qHat := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
    let S_full := (fullMicroSquares hn R0 M_dir hm c).filter fun ij =>
      (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card ≠ 0
    (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
      K ij * ∑ σ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c, ij.1, ij.2⟩ σ idx.1 idx.2.1) ^ 2 ≤
    (∑ ij ∈ S_full,
      (K ij) ^ 2 * (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) * qHat ^ 2 * ((n : ℝ) ^ 2) / u_s)) *
      charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st idx := by
  intro u_s qHat S_full
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hβPos : 0 < charBetaTot M_dir n k c := charBetaTot_pos M_dir n k c
  let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
  have hqSlPos : 0 < qSl := Real.exp_pos _
  have hqHatEq : qHat = charBetaTot M_dir n k c * qSl := rfl
  have hSumRestrict :
      (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
        K ij * ∑ σ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c, ij.1, ij.2⟩ σ idx.1 idx.2.1) =
      ∑ ij ∈ S_full,
        (K ij * (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) * qHat)) *
          charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun ij => (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card ≠ 0) (fullMicroSquares hn R0 M_dir hm c))]
    · refine Finset.sum_congr rfl fun ij hij => ?_
      have hNe : (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card ≠ 0 := (Finset.mem_filter.mp hij).2
      have hNBPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe)
      unfold charTotalW charYVec; dsimp only
      have hSumY : (∑ σ : Band1StateSig R0,
            if (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card = 0 then (0 : ℝ)
            else egloQHat hn R0 M_dir hm D₀ st ⟨c, ij.1, ij.2⟩ σ idx.1 idx.2.1 /
              (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) * qSl)) =
          (∑ σ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c, ij.1, ij.2⟩ σ idx.1 idx.2.1) /
            (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) * qSl) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ite_eq_right_iff.mpr fun h => absurd h hNe
      rw [hSumY, hqHatEq]; field_simp [hNBPos.ne', hqSlPos.ne', hβPos.ne']
    · intro ij hij hNot
      have hZero : (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card = 0 := by
        by_contra hNe; exact hNot (Finset.mem_filter.mpr ⟨hij, hNe⟩)
      have hEmp : microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩ = ∅ := Finset.card_eq_zero.mp hZero
      have hQ0 : ∀ σ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c, ij.1, ij.2⟩ σ idx.1 idx.2.1 = 0 := fun σ => by
        unfold egloQHat stateLabeledOpenSet; rw [hEmp]; simp
      simp [hQ0]
  rw [hSumRestrict]
  let w : Fin m × Fin m → ℝ := fun ij =>
    u_s * (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2))
  have hwPos : ∀ ij ∈ S_full, 0 < w ij := fun ij hij => by
    have hNBPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.mem_filter.mp hij).2)
    dsimp only [w]; positivity
  have hCS := weighted_cauchy_schwarz_pointwise S_full w
    (fun ij => K ij * (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) * qHat))
    (fun ij => charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1)
    hwPos
  have hKSimp :
      (∑ ij ∈ S_full,
        (K ij * (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) * qHat)) ^ 2 / w ij) =
      ∑ ij ∈ S_full,
        (K ij) ^ 2 * (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) * qHat ^ 2 * ((n : ℝ) ^ 2) / u_s) := by
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hNBPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.mem_filter.mp hij).2)
    dsimp only [w]; field_simp [huPos.ne', hNBPos.ne', hnPos.ne']
  have hCellEnergyLe :
      (∑ ij ∈ S_full,
        w ij * (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2) ≤
      charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st idx := by
    have h1 : (∑ ij ∈ S_full,
          w ij * (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2) ≤
        u_s * ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
          (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
            ((charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2 +
             ∑ σ : Band1StateSig R0,
               (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2) := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun ij _ _ => mul_nonneg (mul_nonneg huPos.le (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) (sq_nonneg _))) ?_
      refine Finset.sum_le_sum fun ij _ => ?_
      dsimp only [w]
      have hRNN : 0 ≤ ∑ σ : Band1StateSig R0,
          (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hFacNN : 0 ≤ u_s * (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) :=
        mul_nonneg huPos.le (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      nlinarith
    refine le_trans h1 ?_
    unfold charEnergyStageInt
    exact Finset.single_le_sum
      (f := fun c' =>
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass idx.2.2 c' *
        ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c',
          (((microSubCellPts hn R0 M_dir hm ⟨c', ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
            ((charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c', ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2 +
             ∑ σ : Band1StateSig R0,
               (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c', ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2))
      (fun c' _ => mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))))
      hcMem
  have hKFactorNN : 0 ≤ ∑ ij ∈ S_full,
      (K ij) ^ 2 * (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) * qHat ^ 2 * ((n : ℝ) ^ 2) / u_s) :=
    Finset.sum_nonneg fun ij _ => mul_nonneg (sq_nonneg _) (by positivity)
  rw [hKSimp] at hCS
  exact le_trans hCS (mul_le_mul_of_nonneg_left hCellEnergyLe hKFactorNN)

set_option maxHeartbeats 1600000 in
/-- **SECTION 7.2(4) SLIVER-FREE CHARACTER MIGRATION BOUND (`t2Hat_err_le_of_charEnergyInt`)**:
    Splits `Fin m × Fin m` into interior squares `fullMicroSquares c₂` (controlled by
    `charEnergyStageInt ≤ 2 * Φ²`) and boundary slivers `bdySq` (`≤ K_bdy * m` squares, gaining
    `n^{-η₁ / 6} * √(ln n)` via Cauchy–Schwarz against `sum_inv_sq_max_one_microGridDist_le`!). -/
theorem t2Hat_err_le_of_charEnergyInt (p : ScheduleBase)
    {n N : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 D₀ : ℕ) (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2)
    (hLogGe2 : 2 ≤ Real.log (n : ℝ)) (hMLeN : egloMicroGridM p n ≤ n)
    (hRB2Ratio : (n : ℝ) / (RB2 : ℝ) ≤ ((n / egloMicroGridM p n + 1 : ℕ) : ℝ))
    (k : Fin (N + 1)) (hkLt : k.1 < Nat.floor (certMass * (n : ℝ)))
    (st : FullProcessState n (PaperBand1LineIdx n p.R0))
    {ε_area c_beta c_Q Φ q3 : ℝ} (hεHalf : ε_area ≤ 1 / 2) (hcBeta : 0 < c_beta)
    (hcQ0 : 0 ≤ c_Q) (hΦNN : 0 ≤ Φ) (hq3NN : 0 ≤ q3)
    (hAreaAcc : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card ≠ 0 →
      0 < polyArea p.R0 M_dir c ∧
      |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) /
          ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) - 1| ≤ ε_area)
    (hBetaLo : ∀ c : PaperRefinedCell p.R0,
      c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k.1 d.1 (c.band1Band d))
    (hOpenLo : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).A_cur k.1,
      (1 / 2 : ℝ) * ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c ≤
      ((st.openSet ∩ paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) ∧
      (st.openSet ∩ paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card ≠ 0)
    (B₃ : MicroSubCell p.R0 (egloMicroGridM p n))
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (hQHatCur : ∀ c₂ ∈ (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).A_cur k.1,
      ∀ ij : Fin (egloMicroGridM p n) × Fin (egloMicroGridM p n),
        (∑ σ₂ : Band1StateSig p.R0,
          |egloQHat (by omega : 0 < n) p.R0 M_dir (egloMicroGridM_pos p n) D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm|) ≤
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₂ *
          (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n (egloMicroGridM p n)))
    (hCharEnergy :
      charEnergyStageInt (by omega : 0 < n) p.R0 M_dir RB2 D₀ (egloMicroGridM_pos p n)
        p.C0 p.uMax p.eta1 k.1 st (a, isIm, certStageOfStep n k.1) ≤ 2 * Φ ^ 2) :
    let hn : 0 < n := by omega
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
    let K_bdy : ℝ := ((35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1) : ℕ) : ℝ)
    (∑ c₂ ∈ spec.A_cur k.1,
      (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
            |∑ ij : Fin m × Fin m,
              egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| * q3)) ≤
      (K_ref ^ 2 * (534528000000 : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) * (egloL n * Φ) * egloScaleB n m * q3 +
      (K_ref ^ 2 * (640000 / c_beta) * (320000 : ℝ) * (192 * Real.sqrt (26 * K_bdy))) *
        (Real.log (n : ℝ) / Real.sqrt (m : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) *
        c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * q3 := by
  intro hn m hm spec K_ref K_bdy
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hLPos : 0 < egloL n := egloL_pos (by omega)
  have hSqrtMPos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmPos
  let idx : CharEnergyIdx D₀ := (a, isIm, certStageOfStep n k.1)
  have hOnePlusLog : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hSqrtLog : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
    rw [Real.sqrt_le_iff]; refine ⟨hLogPos.le, ?_⟩; nlinarith only [hLogGe2]
  have hNM1 : ((n / m + 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) / (m : ℝ)) := by
    have hDivPos : 1 ≤ n / m := Nat.div_pos hMLeN hm
    have hNat : n / m + 1 ≤ 2 * (n / m) := by omega
    have hCast : ((n / m + 1 : ℕ) : ℝ) ≤ 2 * ((n / m : ℕ) : ℝ) := by exact_mod_cast hNat
    have hDivLe : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := Nat.cast_div_le
    linarith only [hCast, hDivLe]
  have hSqrtConst : Real.sqrt (29952 * ((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3 * (2 * Φ ^ 2)) ≤
      1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ := by
    have hRHSNN : 0 ≤ 1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ := by
      have := (egloScaleB_pos n m).le; positivity
    rw [Real.sqrt_le_iff]; refine ⟨hRHSNN, ?_⟩
    have hLSq : (egloL n) ^ 2 = Real.log (n : ℝ) := egloL_sq_eq_log (by omega)
    have hCube : (1 + Real.log (n : ℝ)) ^ 3 ≤ 8 * (Real.log (n : ℝ)) ^ 3 := by
      have h1 := pow_le_pow_left₀ (by linarith only [hLogPos]) hOnePlusLog 3
      linarith only [h1, show (2 * Real.log (n : ℝ)) ^ 3 = 8 * (Real.log (n : ℝ)) ^ 3 by ring]
    have hSqRHS : (1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ) ^ 2 =
        1089936 * ((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * (Real.log (n : ℝ)) ^ 3 * Φ ^ 2 := by
      calc (1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ) ^ 2
          = 1089936 * ((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * (Real.log (n : ℝ)) ^ 2 * (egloL n) ^ 2 * Φ ^ 2 := by ring
        _ = 1089936 * ((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * (Real.log (n : ℝ)) ^ 3 * Φ ^ 2 := by rw [hLSq]; ring
    rw [hSqRHS]
    have hFacNN : 0 ≤ ((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * Φ ^ 2 := by positivity
    calc 29952 * ((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3 * (2 * Φ ^ 2)
        = (59904 * (1 + Real.log (n : ℝ)) ^ 3) * (((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * Φ ^ 2) := by ring
      _ ≤ (59904 * (8 * (Real.log (n : ℝ)) ^ 3)) * (((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * Φ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCube (by norm_num)) hFacNN
      _ ≤ (1089936 * (Real.log (n : ℝ)) ^ 3) * (((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * Φ ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hFacNN
          have hL3 : 0 ≤ (Real.log (n : ℝ)) ^ 3 := pow_nonneg hLogPos.le 3
          linarith only [hL3]
      _ = _ := by ring
  have hRhoLe : ∀ c₁ : PaperRefinedCell p.R0,
      unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) n k.1 c₁ ≤ 320000 := fun c₁ =>
    unifiedStepCellDensity_le hn hkLt.le c₁
  have hPerC2 : ∀ c₂ ∈ spec.A_cur k.1,
      (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
            |∑ ij : Fin m × Fin m,
              egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| * q3) ≤
        K_ref * (534528000000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) * (egloL n * Φ) * egloScaleB n m * q3 +
        K_ref * (640000 / c_beta) * (320000 : ℝ) * (192 * Real.sqrt (26 * K_bdy)) *
          (Real.log (n : ℝ) / Real.sqrt (m : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) *
          c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * q3 := by
    intro c₂ hc₂
    have hc₂Fin : c₂ ∈ paperRefinedCellFinset p.R0 M_dir :=
      (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hkLt hc₂).1
    let u₂ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k.1) c₂
    have hu₂NN : 0 ≤ u₂ := unifiedStageCellVelGen_nonneg _ _ _ _ c₂
    have hu₂Le : u₂ ≤ 160000 := stage_cell_velocity_le (certStageOfStep n k.1) c₂
    have hPCell2 : spec.pCell k.1 c₂ = u₂ * polyArea p.R0 M_dir c₂ :=
      unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n k.1) hc₂
    by_cases hu0 : u₂ = 0
    · have hp0 : spec.pCell k.1 c₂ = 0 := by rw [hPCell2, hu0, zero_mul]
      rw [hp0, zero_div, zero_mul]
      have := (egloEClock_pos p n k.1).le; have := (egloScaleB_pos n m).le; positivity
    · have hu₂Pos : 0 < u₂ := lt_of_le_of_ne hu₂NN (Ne.symm hu0)
      have hLo2 := (hOpenLo c₂ hc₂).1
      have hNe2 := (hOpenLo c₂ hc₂).2
      have hQ2Pos : (0 : ℝ) < ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe2)
      have hC2Ne : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 :=
        fun h0 => hNe2 (by simp [Finset.card_eq_zero.mp h0])
      have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
      let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₂
      let qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₂
      have hqSl2Pos : 0 < qSl2 := Real.exp_pos _
      have hqHat2Pos : 0 < qHat2 := mul_pos (Finset.prod_pos fun _ _ => betaTotOf_band1ParamOfLoad_pos _) hqSl2Pos
      have hPickQ2 : (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qHat2 ≤
          4 * u₂ / ((n : ℝ) ^ 2) := by
        have hDiv : qHat2 / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤
            2 / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := by
          rw [div_le_div_iff₀ hQ2Pos hN2Pos]; linarith
        have hAreaDiv : polyArea p.R0 M_dir c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤ 2 / ((n : ℝ) ^ 2) := by
          have hUp : polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤ 2 := by
            linarith [(abs_le.mp (hAreaAcc c₂ hc₂Fin hC2Ne).2).2, hεHalf]
          rw [div_le_div_iff₀ hN2Pos (sq_pos_of_pos hnPos)]
          have := (div_le_iff₀ hN2Pos).mp hUp; linarith
        have hpNN : 0 ≤ spec.pCell k.1 c₂ := spec.hp0 k.1 c₂ hc₂
        calc _ = spec.pCell k.1 c₂ * (qHat2 / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) := by ring
          _ ≤ spec.pCell k.1 c₂ * (2 / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hDiv hpNN
          _ = 2 * u₂ * (polyArea p.R0 M_dir c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) := by
              change spec.pCell k.1 c₂ * _ = _; rw [hPCell2]; ring
          _ ≤ 2 * u₂ * (2 / ((n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hAreaDiv (by positivity)
          _ = 4 * u₂ / ((n : ℝ) ^ 2) := by ring
      have hPickQSl2 : (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qSl2 ≤
          (640000 / c_beta) / ((n : ℝ) ^ 2) := by
        have hqSlLe : qSl2 ≤ qHat2 / c_beta := by
          rw [le_div_iff₀ hcBeta, mul_comm]
          exact mul_le_mul_of_nonneg_right (hBetaLo c₂) hqSl2Pos.le
        have hpDivNN : 0 ≤ spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
          div_nonneg (spec.hp0 k.1 c₂ hc₂) hQ2Pos.le
        calc _ ≤ (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * (qHat2 / c_beta) :=
              mul_le_mul_of_nonneg_left hqSlLe hpDivNN
          _ = ((spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qHat2) / c_beta := by ring
          _ ≤ (4 * u₂ / ((n : ℝ) ^ 2)) / c_beta := div_le_div_of_nonneg_right hPickQ2 hcBeta.le
          _ ≤ (640000 / ((n : ℝ) ^ 2)) / c_beta := by
              refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hu₂Le]) (sq_nonneg _)) hcBeta.le
          _ = (640000 / c_beta) / ((n : ℝ) ^ 2) := by ring
      have hSqrtU : Real.sqrt u₂ ≤ 400 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith only [hu₂Le]⟩
      have hPrefChar : (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
            (qHat2 * (n : ℝ) / Real.sqrt u₂) ≤ 1600 / (n : ℝ) := by
        have hSqPos : 0 < Real.sqrt u₂ := Real.sqrt_pos.mpr hu₂Pos
        have hEq1 : (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
              (qHat2 * (n : ℝ) / Real.sqrt u₂) =
            ((spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qHat2) *
              ((n : ℝ) / Real.sqrt u₂) := by ring
        rw [hEq1]
        calc _ ≤ (4 * u₂ / ((n : ℝ) ^ 2)) * ((n : ℝ) / Real.sqrt u₂) :=
              mul_le_mul_of_nonneg_right hPickQ2 (by positivity)
          _ = 4 * Real.sqrt u₂ / (n : ℝ) := by
              have hSq : Real.sqrt u₂ * Real.sqrt u₂ = u₂ := Real.mul_self_sqrt hu₂Pos.le
              field_simp [hnPos.ne', hSqPos.ne']; nlinarith only [hSq]
          _ ≤ 4 * 400 / (n : ℝ) := div_le_div_of_nonneg_right (by linarith only [hSqrtU]) hnPos.le
          _ = 1600 / (n : ℝ) := by ring
      -- Split each `c₁` sum into `fullMicroSquares c₂` + `bdySq`!
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty
      let bdySq := nonEmptySq.filter fun ij =>
        ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₂)
      have hBdyCard : (bdySq.card : ℝ) ≤ K_bdy * (m : ℝ) := by
        have hNat := card_bdySq_in_cell_le hn p.R0 hM hm c₂
        dsimp only [K_bdy]; exact_mod_cast hNat
      have hInvBdySum : (∑ ij ∈ bdySq, (1 : ℝ) / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ)) ≤
          Real.sqrt (26 * K_bdy) * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
        have hCS := Finset.sum_mul_sq_le_sq_mul_sq bdySq (fun _ => (1 : ℝ))
          (fun ij => (1 : ℝ) / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ))
        have hSum1 : (∑ _ij ∈ bdySq, ((1 : ℝ) ^ 2)) = (bdySq.card : ℝ) := by simp
        have hSumSq : (∑ ij ∈ bdySq, ((1 : ℝ) / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ)) ^ 2) ≤
            13 * (1 + Real.log (n : ℝ)) := by
          have hEq : (∑ ij ∈ bdySq, ((1 : ℝ) / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ)) ^ 2) =
              ∑ ij ∈ bdySq, (1 : ℝ) / (((max 1 (microGridDist ij B₃) : ℕ) : ℝ) ^ 2) :=
            Finset.sum_congr rfl fun _ _ => by rw [one_div_pow]
          rw [hEq]
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity))
            (sum_inv_sq_max_one_microGridDist_le (by omega) hm hMLeN B₃)
        have hProd : (∑ ij ∈ bdySq, (1 : ℝ) / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ)) ^ 2 ≤
            (Real.sqrt (26 * K_bdy) * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (n : ℝ))) ^ 2 := by
          have h1 : (∑ ij ∈ bdySq, (1 : ℝ) * ((1 : ℝ) / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ))) =
              ∑ ij ∈ bdySq, (1 : ℝ) / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun _ _ => one_mul _
          rw [h1, hSum1] at hCS
          have h13 : 13 * (1 + Real.log (n : ℝ)) ≤ 26 * Real.log (n : ℝ) := by linarith only [hOnePlusLog]
          have hRhsSq : (Real.sqrt (26 * K_bdy) * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (n : ℝ))) ^ 2 =
              (K_bdy * (m : ℝ)) * (26 * Real.log (n : ℝ)) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hmPos.le, Real.sq_sqrt hLogPos.le]; ring
          rw [hRhsSq]
          exact le_trans hCS (mul_le_mul hBdyCard (le_trans hSumSq h13)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
        have hLhsNN : 0 ≤ ∑ ij ∈ bdySq, (1 : ℝ) / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hRhsNN : 0 ≤ Real.sqrt (26 * K_bdy) * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by positivity
        nlinarith only [hProd, hLhsNN, hRhsNN]
      have hPerC1 : ∀ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          |∑ ij : Fin m × Fin m,
              egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| ≤
            (qHat2 * (n : ℝ) / Real.sqrt u₂) *
              (1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ) +
            qSl2 * (192 * Real.sqrt (26 * K_bdy)) * ((n : ℝ) ^ 2 / Real.sqrt (m : ℝ)) *
              (Real.log (n : ℝ)) ^ 2 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
        intro c₁ _
        let f : Fin m × Fin m → ℝ := fun ij =>
          egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)
        have hDisjFB : Disjoint (fullMicroSquares hn p.R0 M_dir hm c₂) bdySq := by
          rw [Finset.disjoint_left]; intro ij h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hSplitFB : (∑ ij : Fin m × Fin m, f ij) =
            (∑ ij ∈ fullMicroSquares hn p.R0 M_dir hm c₂, f ij) + (∑ ij ∈ bdySq, f ij) := by
          rw [← Finset.sum_union hDisjFB]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun ij _ hNot => ?_
          have hNotFull : ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₂) :=
            fun h => hNot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          have hEmp : microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ = ∅ := by
            rw [← Finset.not_nonempty_iff_eq_empty]
            intro hNE
            exact hNot (Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNE⟩, hNotFull⟩))
          have hQ0 : ∀ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm = 0 := fun σ₂ => by
            unfold egloQHat stateLabeledOpenSet; rw [hEmp]; simp
          dsimp only [f]; simp [hQ0]
        -- Interior part via `charEnergyStageInt_controls_weighted_sum`:
        have hIntPart : |∑ ij ∈ fullMicroSquares hn p.R0 M_dir hm c₂, f ij| ≤
            (qHat2 * (n : ℝ) / Real.sqrt u₂) *
              (1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ) := by
          have hCS := charEnergyStageInt_controls_weighted_sum hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k.1 st
            idx c₂ hc₂Fin hu₂Pos (fun ij => egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
          dsimp only [idx] at hCS
          let S_full := (fullMicroSquares hn p.R0 M_dir hm c₂).filter fun ij =>
            (microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card ≠ 0
          let S_ne := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
            (microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card ≠ 0
          have hSubNe : S_full ⊆ S_ne := fun ij hij =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩
          have hKFactor : (∑ ij ∈ S_full,
                (egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ^ 2 *
                  (((microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) * qHat2 ^ 2 * ((n : ℝ) ^ 2) / u₂)) ≤
              (qHat2 ^ 2 * ((n : ℝ) ^ 2) / u₂) *
                (29952 * ((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3) := by
            have hStep : (∑ ij ∈ S_full,
                  (egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ^ 2 *
                    (((microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) * qHat2 ^ 2 * ((n : ℝ) ^ 2) / u₂)) ≤
                (qHat2 ^ 2 * ((n : ℝ) ^ 2) / u₂) *
                  (∑ ij ∈ S_ne,
                    (egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ^ 2 *
                      ((microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) := by
              rw [Finset.mul_sum]
              refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSubNe (fun _ _ _ => by positivity)) ?_
              refine Finset.sum_le_sum fun ij _ => ?_
              have hT2Sq : (egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ^ 2 ≤
                  (egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ^ 2 := by
                rw [← sq_abs (egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)]
                exact pow_le_pow_left₀ (abs_nonneg _) (abs_egloT2Hat_le_egloT2 hn hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) 2
              have hWNN : 0 ≤ ((microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) * qHat2 ^ 2 * ((n : ℝ) ^ 2) / u₂ := by
                positivity
              have hM := mul_le_mul_of_nonneg_right hT2Sq hWNN
              linarith only [hM, show (egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ^ 2 *
                  (((microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) * qHat2 ^ 2 * ((n : ℝ) ^ 2) / u₂) =
                (qHat2 ^ 2 * ((n : ℝ) ^ 2) / u₂) *
                  ((egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ^ 2 *
                    ((microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) by ring]
            exact le_trans hStep (mul_le_mul_of_nonneg_left
              (egloT2_L2_sum_le (by omega : 2 ≤ n) hRB2 hm hMLeN hRB2Ratio c₁ c₂ B₃) (by positivity))
          have hSqBd : (∑ ij ∈ fullMicroSquares hn p.R0 M_dir hm c₂, f ij) ^ 2 ≤
              (qHat2 * (n : ℝ) / Real.sqrt u₂) ^ 2 *
                (29952 * ((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3 * (2 * Φ ^ 2)) := by
            have hSqU : (qHat2 * (n : ℝ) / Real.sqrt u₂) ^ 2 = qHat2 ^ 2 * ((n : ℝ) ^ 2) / u₂ := by
              rw [div_pow, mul_pow, Real.sq_sqrt hu₂Pos.le]
            rw [hSqU]
            have hE0 := charEnergyStageInt_nonneg hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k.1 st idx
            calc _ ≤ _ := hCS
              _ ≤ _ := mul_le_mul hKFactor hCharEnergy hE0 (by positivity)
              _ = _ := by ring
          have hTakeSqrt := Real.sqrt_le_sqrt hSqBd
          rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hTakeSqrt
          exact le_trans hTakeSqrt (mul_le_mul_of_nonneg_left hSqrtConst (by positivity))
        -- Boundary-sliver part via `hInvBdySum` + `hQHatCur`!
        have hBdyPart : |∑ ij ∈ bdySq, f ij| ≤
            qSl2 * (192 * Real.sqrt (26 * K_bdy)) * ((n : ℝ) ^ 2 / Real.sqrt (m : ℝ)) *
              (Real.log (n : ℝ)) ^ 2 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
          let Bq : ℝ := qSl2 * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m)
          have hBqNN : 0 ≤ Bq := by
            dsimp only [Bq]; have := (egloEClock_pos p n k.1).le; have := (egloScaleB_pos n m).le; positivity
          have hEach : ∀ ij ∈ bdySq, |f ij| ≤
              (48 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) * Bq) *
                ((1 : ℝ) / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ)) := fun ij _ => by
            dsimp only [f]; rw [abs_mul]
            have h1 := le_trans (abs_egloT2Hat_le_egloT2 (M_dir := M_dir) (RB2 := RB2) hn hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
              (egloT2_le_div_microGridDist (by omega) hRB2 hm hMLeN hRB2Ratio c₁ c₂ ij B₃)
            have h2 := le_trans (Finset.abs_sum_le_sum_abs _ _) (hQHatCur c₂ hc₂ ij)
            have hM := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            linarith only [hM, show (48 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) /
                ((max 1 (microGridDist ij B₃) : ℕ) : ℝ)) * Bq =
              (48 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) * Bq) *
                ((1 : ℝ) / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ)) by ring]
          have hSumB : |∑ ij ∈ bdySq, f ij| ≤
              (48 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) * Bq) *
                (Real.sqrt (26 * K_bdy) * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
            calc |∑ ij ∈ bdySq, f ij| ≤ ∑ ij ∈ bdySq, |f ij| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ ij ∈ bdySq, (48 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) * Bq) *
                    ((1 : ℝ) / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ)) := Finset.sum_le_sum hEach
              _ = (48 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) * Bq) *
                    ∑ ij ∈ bdySq, (1 : ℝ) / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
              _ ≤ _ := mul_le_mul_of_nonneg_left hInvBdySum (by positivity)
          have hNM : ((n / m + 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) ≤ 2 * ((n : ℝ) / Real.sqrt (m : ℝ)) := by
            calc ((n / m + 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)
                ≤ (2 * ((n : ℝ) / (m : ℝ))) * Real.sqrt (m : ℝ) := mul_le_mul_of_nonneg_right hNM1 hSqrtMPos.le
              _ = 2 * ((n : ℝ) / Real.sqrt (m : ℝ)) := by
                  have hSqM : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hmPos.le
                  field_simp [hmPos.ne', hSqrtMPos.ne']; nlinarith only [hSqM]
          have hLog2 : (1 + Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) ≤ 2 * (Real.log (n : ℝ)) ^ 2 := by
            have h1 := mul_le_mul hOnePlusLog hSqrtLog (Real.sqrt_nonneg _) (by positivity)
            linarith only [h1, show 2 * Real.log (n : ℝ) * Real.log (n : ℝ) = 2 * (Real.log (n : ℝ)) ^ 2 by ring]
          have hComb : ((n / m + 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) * ((1 + Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) ≤
              4 * ((n : ℝ) / Real.sqrt (m : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
            have h1 := mul_le_mul hNM hLog2 (by positivity) (by positivity)
            linarith only [h1, show (2 * ((n : ℝ) / Real.sqrt (m : ℝ))) * (2 * (Real.log (n : ℝ)) ^ 2) =
              4 * ((n : ℝ) / Real.sqrt (m : ℝ)) * (Real.log (n : ℝ)) ^ 2 by ring]
          refine le_trans hSumB ?_
          have hM := mul_le_mul_of_nonneg_left hComb (show 0 ≤ 48 * (n : ℝ) * Real.sqrt (26 * K_bdy) * Bq by positivity)
          dsimp only [Bq] at hM ⊢
          linarith only [hM,
            show (48 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) *
                (qSl2 * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m))) *
                (Real.sqrt (26 * K_bdy) * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (n : ℝ))) =
              (48 * (n : ℝ) * Real.sqrt (26 * K_bdy) * (qSl2 * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m))) *
                (((n / m + 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) * ((1 + Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)))) by ring,
            show (48 * (n : ℝ) * Real.sqrt (26 * K_bdy) * (qSl2 * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m))) *
                (4 * ((n : ℝ) / Real.sqrt (m : ℝ)) * (Real.log (n : ℝ)) ^ 2) =
              qSl2 * (192 * Real.sqrt (26 * K_bdy)) * ((n : ℝ) ^ 2 / Real.sqrt (m : ℝ)) *
                (Real.log (n : ℝ)) ^ 2 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m by ring]
        change |∑ ij : Fin m × Fin m, f ij| ≤ _
        rw [hSplitFB]
        exact le_trans (abs_add_le _ _) (add_le_add hIntPart hBdyPart)
      have hpDivNN : 0 ≤ spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
        div_nonneg (spec.hp0 k.1 c₂ hc₂) hQ2Pos.le
      have hSumC1 : (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
              |∑ ij : Fin m × Fin m,
                egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                  (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| * q3) ≤
          K_ref * ((320000 / (n : ℝ)) *
            ((qHat2 * (n : ℝ) / Real.sqrt u₂) *
              (1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ) +
             qSl2 * (192 * Real.sqrt (26 * K_bdy)) * ((n : ℝ) ^ 2 / Real.sqrt (m : ℝ)) *
              (Real.log (n : ℝ)) ^ 2 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) * q3) := by
        calc _ ≤ ∑ _c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                ((320000 / (n : ℝ)) *
                  ((qHat2 * (n : ℝ) / Real.sqrt u₂) *
                    (1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ) +
                   qSl2 * (192 * Real.sqrt (26 * K_bdy)) * ((n : ℝ) ^ 2 / Real.sqrt (m : ℝ)) *
                    (Real.log (n : ℝ)) ^ 2 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) * q3) := by
              refine Finset.sum_le_sum fun c₁ hc₁ => ?_
              have hRhoDiv : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ) ≤ 320000 / (n : ℝ) :=
                div_le_div_of_nonneg_right (hRhoLe c₁) hnPos.le
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hRhoDiv (hPerC1 c₁ hc₁) (abs_nonneg _) (by positivity)) hq3NN
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hMulP := mul_le_mul_of_nonneg_left hSumC1 hpDivNN
      have hPart1 := mul_le_mul_of_nonneg_right hPrefChar
        (show 0 ≤ K_ref * (320000 / (n : ℝ)) * (1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ) * q3 by
          have := (egloScaleB_pos n m).le; positivity)
      have hPart2 := mul_le_mul_of_nonneg_right hPickQSl2
        (show 0 ≤ K_ref * (320000 / (n : ℝ)) * ((192 * Real.sqrt (26 * K_bdy)) * ((n : ℝ) ^ 2 / Real.sqrt (m : ℝ)) *
            (Real.log (n : ℝ)) ^ 2 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) * q3 by
          have := (egloEClock_pos p n k.1).le; have := (egloScaleB_pos n m).le; positivity)
      have hEq1 : (1600 / (n : ℝ)) *
            (K_ref * (320000 / (n : ℝ)) * (1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ) * q3) =
          K_ref * (534528000000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) * (egloL n * Φ) * egloScaleB n m * q3 := by
        field_simp [hnPos.ne'] <;> ring
      have hEq2 : ((640000 / c_beta) / ((n : ℝ) ^ 2)) *
            (K_ref * (320000 / (n : ℝ)) * ((192 * Real.sqrt (26 * K_bdy)) * ((n : ℝ) ^ 2 / Real.sqrt (m : ℝ)) *
              (Real.log (n : ℝ)) ^ 2 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) * q3) =
          K_ref * (640000 / c_beta) * (320000 : ℝ) * (192 * Real.sqrt (26 * K_bdy)) *
            (Real.log (n : ℝ) / Real.sqrt (m : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) *
            c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * q3 := by
        field_simp [hnPos.ne', hSqrtMPos.ne', hcBeta.ne'] <;> ring
      refine le_trans hMulP ?_
      linarith only [hPart1, hPart2, hEq1, hEq2,
        show (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
            (K_ref * ((320000 / (n : ℝ)) *
              ((qHat2 * (n : ℝ) / Real.sqrt u₂) *
                (1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ) +
               qSl2 * (192 * Real.sqrt (26 * K_bdy)) * ((n : ℝ) ^ 2 / Real.sqrt (m : ℝ)) *
                (Real.log (n : ℝ)) ^ 2 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) * q3)) =
          ((spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
              (qHat2 * (n : ℝ) / Real.sqrt u₂)) *
            (K_ref * (320000 / (n : ℝ)) * (1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ) * q3) +
          ((spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qSl2) *
            (K_ref * (320000 / (n : ℝ)) * ((192 * Real.sqrt (26 * K_bdy)) * ((n : ℝ) ^ 2 / Real.sqrt (m : ℝ)) *
              (Real.log (n : ℝ)) ^ 2 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) * q3) by ring]
  have hActSub : spec.A_cur k.1 ⊆ paperRefinedCellFinset p.R0 M_dir := fun c hc =>
    (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hkLt hc).1
  have hCardLe : ((spec.A_cur k.1).card : ℝ) ≤ K_ref := Nat.cast_le.mpr (Finset.card_le_card hActSub)
  calc ∑ c₂ ∈ spec.A_cur k.1, _
      ≤ ∑ _c₂ ∈ spec.A_cur k.1,
          (K_ref * (534528000000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) * (egloL n * Φ) * egloScaleB n m * q3 +
           K_ref * (640000 / c_beta) * (320000 : ℝ) * (192 * Real.sqrt (26 * K_bdy)) *
             (Real.log (n : ℝ) / Real.sqrt (m : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) *
             c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * q3) :=
        Finset.sum_le_sum hPerC2
    _ = ((spec.A_cur k.1).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K_ref * _ := mul_le_mul_of_nonneg_right hCardLe (by have := (egloEClock_pos p n k.1).le; have := (egloScaleB_pos n m).le; positivity)
    _ = _ := by ring

/-- **SECTION 7.2(4) CHARACTER MIGRATION BOUND (`t2Hat_err_le_of_charEnergy`)**:
    Bounds Term 4 of `egloBand3_char_drift_decomp` directly from `charEnergyStage ≤ 2 * Φ²`
    via `charEnergyStage_controls_weighted_sum` + `egloT2_L2_sum_le`! -/
theorem t2Hat_err_le_of_charEnergy (p : ScheduleBase)
    {n N : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 D₀ : ℕ) (hRB2 : 1 ≤ RB2)
    (hLogGe2 : 2 ≤ Real.log (n : ℝ)) (hMLeN : egloMicroGridM p n ≤ n)
    (hRB2Ratio : (n : ℝ) / (RB2 : ℝ) ≤ ((n / egloMicroGridM p n + 1 : ℕ) : ℝ))
    (k : Fin (N + 1)) (hkLt : k.1 < Nat.floor (certMass * (n : ℝ)))
    (st : FullProcessState n (PaperBand1LineIdx n p.R0))
    {ε_area Φ q3 : ℝ} (hεHalf : ε_area ≤ 1 / 2) (hΦNN : 0 ≤ Φ) (hq3NN : 0 ≤ q3)
    (hAreaAcc : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card ≠ 0 →
      0 < polyArea p.R0 M_dir c ∧
      |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) /
          ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) - 1| ≤ ε_area)
    (hOpenLo : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).A_cur k.1,
      (1 / 2 : ℝ) * ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c ≤
      ((st.openSet ∩ paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) ∧
      (st.openSet ∩ paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card ≠ 0)
    (B₃ : MicroSubCell p.R0 (egloMicroGridM p n))
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (hCharEnergy :
      charEnergyStage (by omega : 0 < n) p.R0 M_dir RB2 D₀ (egloMicroGridM_pos p n)
        p.C0 p.uMax p.eta1 k.1 st (a, isIm, certStageOfStep n k.1) ≤ 2 * Φ ^ 2) :
    let hn : 0 < n := by omega
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
    (∑ c₂ ∈ spec.A_cur k.1,
      (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
            |∑ ij : Fin m × Fin m,
              egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| * q3)) ≤
      (K_ref ^ 2 * (534528000000 : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) * (egloL n * Φ) * egloScaleB n m * q3 := by
  intro hn m hm spec K_ref
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hLPos : 0 < egloL n := egloL_pos (by omega)
  let idx : CharEnergyIdx D₀ := (a, isIm, certStageOfStep n k.1)
  have hOnePlusLog : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith only [hLogGe2]
  -- Bound `√(29952 * n² * (egloScaleB)² * (1 + ln n)³ * (2 * Φ²)) ≤ 1044 * n * egloScaleB * ln n * egloL n * Φ`:
  have hSqrtConst : Real.sqrt (29952 * ((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3 * (2 * Φ ^ 2)) ≤
      1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ := by
    have hRHSNN : 0 ≤ 1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ := by
      have := (egloScaleB_pos n m).le; positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hRHSNN, ?_⟩
    have hLSq : (egloL n) ^ 2 = Real.log (n : ℝ) := egloL_sq_eq_log (by omega)
    have hCube : (1 + Real.log (n : ℝ)) ^ 3 ≤ 8 * (Real.log (n : ℝ)) ^ 3 := by
      have h1 := pow_le_pow_left₀ (by linarith only [hLogPos]) hOnePlusLog 3
      linarith only [h1, show (2 * Real.log (n : ℝ)) ^ 3 = 8 * (Real.log (n : ℝ)) ^ 3 by ring]
    have hSqRHS : (1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ) ^ 2 =
        1089936 * ((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * (Real.log (n : ℝ)) ^ 3 * Φ ^ 2 := by
      calc (1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ) ^ 2
          = 1089936 * ((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * (Real.log (n : ℝ)) ^ 2 * (egloL n) ^ 2 * Φ ^ 2 := by ring
        _ = 1089936 * ((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * (Real.log (n : ℝ)) ^ 3 * Φ ^ 2 := by
            rw [hLSq]; ring
    rw [hSqRHS]
    have hFacNN : 0 ≤ ((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * Φ ^ 2 := by positivity
    calc 29952 * ((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3 * (2 * Φ ^ 2)
        = (59904 * (1 + Real.log (n : ℝ)) ^ 3) * (((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * Φ ^ 2) := by ring
      _ ≤ (59904 * (8 * (Real.log (n : ℝ)) ^ 3)) * (((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * Φ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCube (by norm_num)) hFacNN
      _ ≤ (1089936 * (Real.log (n : ℝ)) ^ 3) * (((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * Φ ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hFacNN
          have hL3 : 0 ≤ (Real.log (n : ℝ)) ^ 3 := pow_nonneg hLogPos.le 3
          linarith only [hL3]
      _ = _ := by ring
  -- Bound `ρ₁ ≤ 320000` for every `c₁`:
  have hRhoLe : ∀ c₁ : PaperRefinedCell p.R0,
      unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) n k.1 c₁ ≤ 320000 := fun c₁ =>
    unifiedStepCellDensity_le hn hkLt.le c₁
  -- Per `c₂ ∈ spec.A_cur k.1` bound!
  have hPerC2 : ∀ c₂ ∈ spec.A_cur k.1,
      (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
            |∑ ij : Fin m × Fin m,
              egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| * q3) ≤
        K_ref * (534528000000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) * (egloL n * Φ) * egloScaleB n m * q3 := by
    intro c₂ hc₂
    have hc₂Fin : c₂ ∈ paperRefinedCellFinset p.R0 M_dir :=
      (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hkLt hc₂).1
    let u₂ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k.1) c₂
    have hu₂NN : 0 ≤ u₂ := unifiedStageCellVelGen_nonneg _ _ _ _ c₂
    have hu₂Le : u₂ ≤ 160000 := stage_cell_velocity_le (certStageOfStep n k.1) c₂
    have hPCell2 : spec.pCell k.1 c₂ = u₂ * polyArea p.R0 M_dir c₂ :=
      unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n k.1) hc₂
    by_cases hu0 : u₂ = 0
    · have hp0 : spec.pCell k.1 c₂ = 0 := by rw [hPCell2, hu0, zero_mul]
      rw [hp0, zero_div, zero_mul]; have := (egloScaleB_pos n m).le; positivity
    · have hu₂Pos : 0 < u₂ := lt_of_le_of_ne hu₂NN (Ne.symm hu0)
      have hLo2 := (hOpenLo c₂ hc₂).1
      have hNe2 := (hOpenLo c₂ hc₂).2
      have hQ2Pos : (0 : ℝ) < ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe2)
      have hC2Ne : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 :=
        fun h0 => hNe2 (by simp [Finset.card_eq_zero.mp h0])
      have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
      let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₂
      have hqHat2Pos : 0 < qHat2 := mul_pos (Finset.prod_pos fun _ _ => betaTotOf_band1ParamOfLoad_pos _) (Real.exp_pos _)
      have hPickQ2 : (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qHat2 ≤
          4 * u₂ / ((n : ℝ) ^ 2) := by
        have hDiv : qHat2 / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤
            2 / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := by
          rw [div_le_div_iff₀ hQ2Pos hN2Pos]; linarith
        have hAreaDiv : polyArea p.R0 M_dir c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤ 2 / ((n : ℝ) ^ 2) := by
          have hUp : polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤ 2 := by
            linarith [(abs_le.mp (hAreaAcc c₂ hc₂Fin hC2Ne).2).2, hεHalf]
          rw [div_le_div_iff₀ hN2Pos (sq_pos_of_pos hnPos)]
          have := (div_le_iff₀ hN2Pos).mp hUp; linarith
        have hpNN : 0 ≤ spec.pCell k.1 c₂ := spec.hp0 k.1 c₂ hc₂
        calc _ = spec.pCell k.1 c₂ * (qHat2 / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) := by ring
          _ ≤ spec.pCell k.1 c₂ * (2 / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hDiv hpNN
          _ = 2 * u₂ * (polyArea p.R0 M_dir c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) := by
              change spec.pCell k.1 c₂ * _ = _; rw [hPCell2]; ring
          _ ≤ 2 * u₂ * (2 / ((n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hAreaDiv (by positivity)
          _ = 4 * u₂ / ((n : ℝ) ^ 2) := by ring
      have hSqrtU : Real.sqrt u₂ ≤ 400 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith only [hu₂Le]⟩
      have hPrefChar : (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
            (qHat2 * (n : ℝ) / Real.sqrt u₂) ≤ 1600 / (n : ℝ) := by
        have hSqPos : 0 < Real.sqrt u₂ := Real.sqrt_pos.mpr hu₂Pos
        have hEq1 : (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
              (qHat2 * (n : ℝ) / Real.sqrt u₂) =
            ((spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qHat2) *
              ((n : ℝ) / Real.sqrt u₂) := by ring
        rw [hEq1]
        calc _ ≤ (4 * u₂ / ((n : ℝ) ^ 2)) * ((n : ℝ) / Real.sqrt u₂) :=
              mul_le_mul_of_nonneg_right hPickQ2 (by positivity)
          _ = 4 * Real.sqrt u₂ / (n : ℝ) := by
              have hSq : Real.sqrt u₂ * Real.sqrt u₂ = u₂ := Real.mul_self_sqrt hu₂Pos.le
              field_simp [hnPos.ne', hSqPos.ne']
              nlinarith only [hSq]
          _ ≤ 4 * 400 / (n : ℝ) := div_le_div_of_nonneg_right (by linarith only [hSqrtU]) hnPos.le
          _ = 1600 / (n : ℝ) := by ring
      -- Bound each `c₁` term using `charEnergyStage_controls_weighted_sum` + `egloT2_L2_sum_le`:
      have hPerC1 : ∀ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          |∑ ij : Fin m × Fin m,
              egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| ≤
            (qHat2 * (n : ℝ) / Real.sqrt u₂) *
              (1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ) := by
        intro c₁ _
        have hCS := charEnergyStage_controls_weighted_sum hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k.1 st
          idx c₂ hc₂Fin hu₂Pos (fun ij => egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
        dsimp only [idx] at hCS
        let S_ne := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
          (microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card ≠ 0
        have hKFactor : (∑ ij ∈ S_ne,
              (egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ^ 2 *
                (((microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) * qHat2 ^ 2 * ((n : ℝ) ^ 2) / u₂)) ≤
            (qHat2 ^ 2 * ((n : ℝ) ^ 2) / u₂) *
              (29952 * ((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3) := by
          have hStep : (∑ ij ∈ S_ne,
                (egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ^ 2 *
                  (((microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) * qHat2 ^ 2 * ((n : ℝ) ^ 2) / u₂)) ≤
              (qHat2 ^ 2 * ((n : ℝ) ^ 2) / u₂) *
                (∑ ij ∈ S_ne,
                  (egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ^ 2 *
                    ((microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun ij _ => ?_
            have hT2Sq : (egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ^ 2 ≤
                (egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ^ 2 := by
              rw [← sq_abs (egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_egloT2Hat_le_egloT2 hn hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) 2
            have hWNN : 0 ≤ ((microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) * qHat2 ^ 2 * ((n : ℝ) ^ 2) / u₂ := by
              positivity
            have hM := mul_le_mul_of_nonneg_right hT2Sq hWNN
            linarith only [hM, show (egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ^ 2 *
                (((microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) * qHat2 ^ 2 * ((n : ℝ) ^ 2) / u₂) =
              (qHat2 ^ 2 * ((n : ℝ) ^ 2) / u₂) *
                ((egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ^ 2 *
                  ((microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) by ring]
          exact le_trans hStep (mul_le_mul_of_nonneg_left
            (egloT2_L2_sum_le (by omega : 2 ≤ n) hRB2 hm hMLeN hRB2Ratio c₁ c₂ B₃) (by positivity))
        have hSqBd : (∑ ij : Fin m × Fin m,
              egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)) ^ 2 ≤
            (qHat2 * (n : ℝ) / Real.sqrt u₂) ^ 2 *
              (29952 * ((n : ℝ) ^ 2) * (egloScaleB n m) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3 * (2 * Φ ^ 2)) := by
          have hSqU : (qHat2 * (n : ℝ) / Real.sqrt u₂) ^ 2 = qHat2 ^ 2 * ((n : ℝ) ^ 2) / u₂ := by
            rw [div_pow, mul_pow, Real.sq_sqrt hu₂Pos.le]
          rw [hSqU]
          have hE0 : 0 ≤ charEnergyStage hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k.1 st idx :=
            charEnergyStage_nonneg hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k.1 st idx
          have hMul := mul_le_mul hKFactor hCharEnergy hE0 (by positivity)
          calc _ ≤ _ := hCS
            _ ≤ _ := hMul
            _ = _ := by ring
        have hTakeSqrt := Real.sqrt_le_sqrt hSqBd
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hTakeSqrt
        exact le_trans hTakeSqrt (mul_le_mul_of_nonneg_left hSqrtConst (by positivity))
      have hpDivNN : 0 ≤ spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
        div_nonneg (spec.hp0 k.1 c₂ hc₂) hQ2Pos.le
      have hSumC1 : (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
              |∑ ij : Fin m × Fin m,
                egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                  (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| * q3) ≤
          K_ref * ((320000 / (n : ℝ)) *
            ((qHat2 * (n : ℝ) / Real.sqrt u₂) *
              (1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ)) * q3) := by
        calc _ ≤ ∑ _c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                ((320000 / (n : ℝ)) *
                  ((qHat2 * (n : ℝ) / Real.sqrt u₂) *
                    (1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ)) * q3) := by
              refine Finset.sum_le_sum fun c₁ hc₁ => ?_
              have hRhoDiv : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ) ≤ 320000 / (n : ℝ) :=
                div_le_div_of_nonneg_right (hRhoLe c₁) hnPos.le
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hRhoDiv (hPerC1 c₁ hc₁) (abs_nonneg _) (by positivity)) hq3NN
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                (K_ref * ((320000 / (n : ℝ)) *
                  ((qHat2 * (n : ℝ) / Real.sqrt u₂) *
                    (1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ)) * q3)) :=
            mul_le_mul_of_nonneg_left hSumC1 hpDivNN
        _ = ((spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
              (qHat2 * (n : ℝ) / Real.sqrt u₂)) *
            (K_ref * (320000 / (n : ℝ)) *
              (1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ) * q3) := by ring
        _ ≤ (1600 / (n : ℝ)) *
            (K_ref * (320000 / (n : ℝ)) *
              (1044 * (n : ℝ) * egloScaleB n m * Real.log (n : ℝ) * egloL n * Φ) * q3) :=
            mul_le_mul_of_nonneg_right hPrefChar (by have := (egloScaleB_pos n m).le; positivity)
        _ = K_ref * (534528000000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) * (egloL n * Φ) * egloScaleB n m * q3 := by
            field_simp [hnPos.ne'] <;> ring
  have hActSub : spec.A_cur k.1 ⊆ paperRefinedCellFinset p.R0 M_dir := fun c hc =>
    (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hkLt hc).1
  have hCardLe : ((spec.A_cur k.1).card : ℝ) ≤ K_ref := Nat.cast_le.mpr (Finset.card_le_card hActSub)
  calc ∑ c₂ ∈ spec.A_cur k.1, _
      ≤ ∑ _c₂ ∈ spec.A_cur k.1,
          (K_ref * (534528000000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) * (egloL n * Φ) * egloScaleB n m * q3) :=
        Finset.sum_le_sum hPerC2
    _ = ((spec.A_cur k.1).card : ℝ) *
          (K_ref * (534528000000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) * (egloL n * Φ) * egloScaleB n m * q3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K_ref *
          (K_ref * (534528000000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) * (egloL n * Φ) * egloScaleB n m * q3) :=
        mul_le_mul_of_nonneg_right hCardLe (by have := (egloScaleB_pos n m).le; positivity)
    _ = (K_ref ^ 2 * (534528000000 : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) * (egloL n * Φ) * egloScaleB n m * q3 := by ring

/-! ### 2. Explicit Vanishing Tail Bounds for `ruleGloEgloQ`, `ruleGloEgloQHat` & `ruleGloFullActual` -/

/-- Explicit vanishing tail bound for `ruleGloEgloQ` (`R_F = n^{(1/2) * certEps0}`). -/
noncomputable def egloQTailBound (p : ScheduleBase) (M_dir n : ℕ) : ℝ :=
  (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) *
    (Fintype.card (Band1StateSig p.R0) : ℝ)) * ((n : ℝ) ^ 2) *
    Real.exp (-((n : ℝ) ^ ((1 / 2 : ℝ) * certEps0))) +
  (4 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) *
    (Fintype.card (Band1StateSig p.R0) : ℝ)) * ((n : ℝ) ^ 3) *
    Real.exp (-((Real.log (n : ℝ)) ^ 2))

/-- Explicit vanishing tail bound for `ruleGloEgloQHat` (`R_F = n^{(1/2) * certEps0}`). -/
noncomputable def egloQHatTailBound (p : ScheduleBase) (M_dir D₀ n : ℕ) : ℝ :=
  (4 * ((D₀ : ℝ) ^ 2) * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) *
    (Fintype.card (Band1StateSig p.R0) : ℝ)) * ((n : ℝ) ^ 2) *
    Real.exp (-((n : ℝ) ^ ((1 / 2 : ℝ) * certEps0))) +
  (8 * ((D₀ : ℝ) ^ 2) * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) *
    (Fintype.card (Band1StateSig p.R0) : ℝ)) * ((n : ℝ) ^ 3) *
    Real.exp (-((Real.log (n : ℝ)) ^ 2))

/-- Complete vanishing tail bound for `ruleGloFullActual`. -/
noncomputable def gloFullTailBound (p : ScheduleBase) (M_dir D₀ n : ℕ) : ℝ :=
  band1ODETailBound p.R0 M_dir n +
  2 * band1LineOpenTailBound p.R0 M_dir n +
  egloQTailBound p M_dir n +
  egloQHatTailBound p M_dir D₀ n +
  egloRSWithOscTailBound p M_dir D₀ n

theorem tendsto_egloQTailBound_zero (p : ScheduleBase) (M_dir : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n ≥ N_ε, egloQTailBound p M_dir n < ε := by
  intro ε hε
  have hEpsPos : (0 : ℝ) < (1 / 2 : ℝ) * certEps0 := by unfold certEps0; norm_num
  let C1 : ℝ := 2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (Fintype.card (Band1StateSig p.R0) : ℝ)
  let C2 : ℝ := 4 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (Fintype.card (Band1StateSig p.R0) : ℝ)
  obtain ⟨N1, hN1⟩ := exists_N_const_mul_rpow_exp_neg_rpow_lt (C := C1) (by positivity)
    (α := 2) (β := (1 / 2 : ℝ) * certEps0) hEpsPos (by linarith only [hε] : 0 < ε / 2)
  obtain ⟨N2, hN2⟩ := exists_N_const_mul_rpow_exp_neg_log_sq_lt (C := C2) (by positivity)
    (α := 3) (c := 1) one_pos (by linarith only [hε] : 0 < ε / 2)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_max_right _ _) hn)
  rw [Real.rpow_two] at h1
  rw [show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_mul] at h2
  unfold egloQTailBound; dsimp only [C1, C2] at h1 h2; linarith only [h1, h2]

theorem tendsto_egloQHatTailBound_zero (p : ScheduleBase) (M_dir D₀ : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n ≥ N_ε, egloQHatTailBound p M_dir D₀ n < ε := by
  intro ε hε
  have hEpsPos : (0 : ℝ) < (1 / 2 : ℝ) * certEps0 := by unfold certEps0; norm_num
  let C1 : ℝ := 4 * ((D₀ : ℝ) ^ 2) * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (Fintype.card (Band1StateSig p.R0) : ℝ)
  let C2 : ℝ := 8 * ((D₀ : ℝ) ^ 2) * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (Fintype.card (Band1StateSig p.R0) : ℝ)
  obtain ⟨N1, hN1⟩ := exists_N_const_mul_rpow_exp_neg_rpow_lt (C := C1) (by positivity)
    (α := 2) (β := (1 / 2 : ℝ) * certEps0) hEpsPos (by linarith only [hε] : 0 < ε / 2)
  obtain ⟨N2, hN2⟩ := exists_N_const_mul_rpow_exp_neg_log_sq_lt (C := C2) (by positivity)
    (α := 3) (c := 1) one_pos (by linarith only [hε] : 0 < ε / 2)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_max_right _ _) hn)
  rw [Real.rpow_two] at h1
  rw [show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_mul] at h2
  unfold egloQHatTailBound; dsimp only [C1, C2] at h1 h2; linarith only [h1, h2]

theorem tendsto_gloFullTailBound_zero (p : ScheduleBase) (M_dir D₀ : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n ≥ N_ε, gloFullTailBound p M_dir D₀ n < ε := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp (tendsto_band1ODETailBound_zero p.R0 M_dir) (ε / 5) (by linarith only [hε])
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp (tendsto_band1LineOpenTailBound_zero p.R0 M_dir) (ε / 10) (by linarith only [hε])
  obtain ⟨N3, hN3⟩ := tendsto_egloQTailBound_zero p M_dir (ε / 5) (by linarith only [hε])
  obtain ⟨N4, hN4⟩ := tendsto_egloQHatTailBound_zero p M_dir D₀ (ε / 5) (by linarith only [hε])
  obtain ⟨N5, hN5⟩ := Metric.tendsto_atTop.mp (tendsto_egloRSWithOscTailBound_zero p M_dir D₀) (ε / 5) (by linarith only [hε])
  refine ⟨max N1 (max N2 (max N3 (max N4 N5))), fun n hn => ?_⟩
  have h1 : band1ODETailBound p.R0 M_dir n < ε / 5 := by
    simpa [Real.dist_eq, abs_of_nonneg (band1ODETailBound_nonneg p.R0 M_dir n)] using hN1 n (le_trans (le_max_left _ _) hn)
  have h2 : band1LineOpenTailBound p.R0 M_dir n < ε / 10 := by
    simpa [Real.dist_eq, abs_of_nonneg (band1LineOpenTailBound_nonneg p.R0 M_dir n)] using
      hN2 n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
  have h3 := hN3 n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
  have h4 := hN4 n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))))
  have h5 : egloRSWithOscTailBound p M_dir D₀ n < ε / 5 := by
    simpa [Real.dist_eq, abs_of_nonneg (egloRSWithOscTailBound_nonneg p M_dir D₀ n)] using
      hN5 n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))))
  unfold gloFullTailBound; linarith only [h1, h2, h3, h4, h5]

/-! ### 3. Shared Freedman Calibrations & Complete `ruleGloEgloQ` First-Failure Tail -/

set_option maxHeartbeats 1600000 in
/-- **SHARED FREEDMAN & DRIFT CALIBRATION FOR `ruleGloEgloQ` AND `ruleGloEgloQHat`**:
    For fixed `M_dir` and `D₀`, finds ONE threshold `N_Qcal ≥ 3` such that ALL Freedman parameters
    (`hRatio`, `hBrawGe`, `hVarBudget`, `hMartAbsorb`, `hInitAndMart`) and ALL sub-leading drift
    terms in `hB3Budget` and `hB3HatBudget` hold at `R_F = n^{(1/2) * certEps0}` and `L_ch = (ln n)²`! -/
theorem exists_N_egloQ_calibrations
    {M_dir D₀ : ℕ} (hM : 0 < M_dir) (hD₀ : 0 < D₀)
    (q : certScheduleBaseActual.DEMParams)
    {c_cell C_area : ℝ} (hcCellPos : 0 < c_cell) (_hCarea : 0 ≤ C_area) :
    let p := certScheduleBaseActual
    let c_beta : ℝ := (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
    let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
    let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
    let twoPowD : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
    let R_tot : ℝ := certMass * D_r * certBand1RateConst
    ∃ N_Qcal : ℕ, 3 ≤ N_Qcal ∧ ∀ n ≥ N_Qcal, ∀ (hn3 : 3 ≤ n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let m : ℕ := egloMicroGridM p n
      let c_Q : ℝ := egloCQ p q n
      let c_S : ℝ := egloCS p q n
      let qSl_min : ℝ := Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))
      let B_geom : ℝ := ((n / m + 1 : ℕ) : ℝ) * (2 + (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))
      let M_v : ℝ := 2 * (D_r * certBand1RateConst)
      let M_t : ℝ := egloScaleB n m * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)))
      let L_ch : ℝ := (Real.log (n : ℝ)) ^ 2
      let B_raw : ℝ := B_geom + (D_r * ((n / m + 1 : ℕ) : ℝ)) + ((n / m + 1 : ℕ) : ℝ) * (2 * M_v + L_ch) + (2 * M_t + L_ch)
      let B3_rate : ℝ := (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))
      let U_open : ℝ := 4 * egloScaleB n m
      let stepRate : ℝ := D_r * (certBand1RateConst / (n : ℝ)) +
        (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
      let V_max : ℝ := (2 * (n : ℝ)) * (B_raw * U_open * stepRate / qSl_min)
      let lam : ℝ := ((1 / 8 : ℝ) / ((1 + 2 * R_tot) * twoPowD)) * c_Q *
        (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloScaleB n m
      let R_F : ℝ := (n : ℝ) ^ ((1 / 2 : ℝ) * certEps0)
      let p_bad : ℝ := 2 * Real.exp (-L_ch)
      let N : ℕ := Nat.floor (certMass * (n : ℝ))
      let bias : ℝ := (N : ℝ) * (egloScaleB n m / qSl_min) * p_bad
      -- Preconditions from `exists_N_egloRS_base_calibrations`:
      (1 ≤ RB2 ∧ (n : ℝ) ^ p.eta1 / 2 ≤ (RB2 : ℝ) ∧ (RB2 : ℝ) ≤ (n : ℝ) ^ p.eta1 ∧
       (2 : ℝ) ≤ Real.log (n : ℝ) ∧
       (n : ℝ) ^ (p.eta1 / 3) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) ∧
       m ≤ n ∧ egloScaleB n m ≤ 4 * ((n : ℝ) ^ 2) ∧
       egloScaleB n m ≤ 2 * (((n / m) ^ 2 : ℕ) : ℝ)) →
      -- (A) Freedman ratio, `hMartAbsorb`, `hInitAndMart`, and `n / RB2 ≤ n / m + 1`:
      (R_F * (2 * (V_max + (2 * B_raw / qSl_min) * lam / 3)) ≤ lam ^ 2 ∧
       ((D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)) *
           ((n / m + 1) / D₀ + 2)) : ℕ) : ℝ) +
         (1 + 2 * R_tot) * (twoPowD * (lam + bias)) ≤
         (1 / 2 : ℝ) * c_Q * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloScaleB n m ∧
       (n : ℝ) / (RB2 : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ)) ∧
      -- (B) Drift sub-term budgets (valid uniformly for every `j < N`, since `e_0 ≤ e_j`):
      (let e0Pow : ℝ := (egloEClock p n 0) ^ ((6 : ℝ) / 5)
       let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
       let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
       let p_site : ℝ := (160000 : ℝ) / Q_min
       let R1 : ℝ := certBand1RateConst / (n : ℝ)
       let H_low : ℝ := (20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ))
       let P_sub : ℝ := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))
       let Δ_max : ℝ := egloRSDeltaMax p.C0 p.eta1 n
       let e1 : ℝ := 4 * (certMaxStageRate / (n : ℝ)) ^ 2 / egloRScCap
       let stepB : ℝ := 2 * certMaxStageRate / (egloRScCap * (n : ℝ)) + e1
       let osc_alpha : ℝ := ((Fintype.card FixedMacroKey : ℝ) ^ 2) * (51200000000 : ℝ) *
         (96 * (1 / (m : ℝ)) * ((1 + Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ)) +
          32 * (1 / (RB2 : ℝ)) * ((1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) +
          32 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ)))
       -- (B1) `DS_clean_err` / `DS_hat_err` (`c_S / c_Q = L^{-10}`):
       (K_ref ^ 2 * (640000 / c_beta)) * c_S ≤ (1 / 32 : ℝ) * p.c0 * c_Q ∧
       -- (B2) `self_err`:
       K_ref * ((160000 : ℝ) / Q_min) * 2 ≤ (1 / 32 : ℝ) * p.c0 * c_Q * (Real.log (n : ℝ) / (n : ℝ)) * e0Pow ∧
       -- (B3) `quad_clean_err` / `quad_hat`:
       (K_ref ^ 2 * (640000 : ℝ) * (320000 : ℝ) * 24) * (6 * (c_Q / c_beta) * ((n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1))) ≤
         (1 / 32 : ℝ) * p.c0 ∧
       -- (B4) `rho_clean_err` (both `ε_area` and `O(1 / ln n)` parts):
       (C_area / (n : ℝ)) * (4 * certAlphaDiscDerivMax) ≤ (1 / 64 : ℝ) * p.c0 * c_Q * e0Pow ∧
       ((1 / c_beta) / ((6 / 5 : ℝ) * p.c0)) *
         ((640000 : ℝ) * (640000 : ℝ) * 5 * 12 * ((1 + Real.log (n : ℝ)) / (Real.log (n : ℝ) * (n : ℝ))) +
          K_ref * (K_bdy : ℝ) * (m : ℝ) * (640000 : ℝ) * (640000 : ℝ) *
            ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
              (((n : ℝ) ^ 3) * Real.log (n : ℝ)))) ≤
         (1 / 64 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) ∧
       -- (B5) `egloWhRhoHat` (`O(1 / ln n)`):
       ((K_ref ^ 2 * (640000 : ℝ) * (640000 / c_beta)) / ((6 / 5 : ℝ) * p.c0)) *
         (48 * (1 / (n : ℝ)) +
          (K_bdy : ℝ) * (m : ℝ) *
            ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
              (((n : ℝ) ^ 3) * Real.log (n : ℝ)))) ≤
         (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) ∧
       -- (B6) `ε_area * αAvg` + `osc_alpha`:
       (C_area / (n : ℝ)) * certAlphaDiscDerivMax ≤ (1 / 32 : ℝ) * p.c0 ∧
       2 * osc_alpha ≤ (1 / 32 : ℝ) * p.c0 * c_Q * e0Pow ∧
       -- (B7) Non-B3 site/Euler/qSl-step errors in `hB3Budget` / `hB3HatBudget`:
       4 * (detSiteDriftErrBudget D_r p_site R1 H_low B3_rate P_sub twoPowD +
            Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
         (4 * Δ_max * (D_r * R1)) * 2 +
         twoPowD * (D_r * e1 + (D_r * stepB) ^ 2) ≤
         (1 / 16 : ℝ) * p.c0 * c_Q * (Real.log (n : ℝ) / (n : ℝ)) * e0Pow) := by
  intro p c_beta K_ref K_bdy D_r twoPowD R_tot
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hEtaSmall := certScheduleBaseActual_eta1_le_small
  have hcBetaPos : 0 < c_beta := pow_pos (mul_pos (by norm_num) hEpsDirPos) _
  have hTwoPowPos : 0 < twoPowD := by dsimp only [twoPowD]; exact_mod_cast Fintype.card_pos (α := Band1StateSig p.R0)
  have hRtot0 : 0 ≤ R_tot := by dsimp only [R_tot]; unfold certMass; have := certBand1RateConst_pos.le; positivity
  have hR1Pos : 0 < 1 + 2 * R_tot := by linarith only [hRtot0]
  have hTol1 : 0 < 1 - certGloCoreRelTol := by linarith only [certGloCoreRelTol_le_quarter]
  have hcEffPos : 0 < (1 - certGloCoreRelTol) * c_cell := mul_pos hTol1 hcCellPos
  let c_lam : ℝ := ((1 / 8 : ℝ) / ((1 + 2 * R_tot) * twoPowD))
  have hcLamPos : 0 < c_lam := div_pos (by norm_num) (mul_pos hR1Pos hTwoPowPos)
  let K_h : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax
  have hKhNN : 0 ≤ K_h := by dsimp only [K_h]; unfold certAlphaDiscDerivMax; have := p.C0_pos.le; rw [certScheduleBaseActual_uMax]; positivity
  let M_v : ℝ := 2 * (D_r * certBand1RateConst)
  have hMvNN : 0 ≤ M_v := by dsimp only [M_v]; have := certBand1RateConst_pos.le; positivity
  let C_B : ℝ := 3 + D_r + (2 * M_v + 1) + 4 * K_h + 1
  have hCBPos : 0 < C_B := by dsimp only [C_B]; positivity
  let C_step : ℝ := 2 * (D_r * certBand1RateConst + K_h + (certAlphaDiscDerivMax + 1))
  have hCstepPos : 0 < C_step := by dsimp only [C_step]; unfold certAlphaDiscDerivMax; have := certBand1RateConst_pos.le; positivity
  -- Thresholds for Part (A):
  obtain ⟨N_logB, _, hNlogB⟩ := exists_N_const_mul_log_pow_le_rpow (C := (1 : ℝ)) (δ := (14 / 1000 : ℝ) * certEps0) (by positivity) 2
  obtain ⟨N_Vrat, _, hNVrat⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (32 * 4 * C_B * C_step) / (c_lam / 16) ^ 2) (δ := (40 / 100 : ℝ) * certEps0) (by positivity) 1
  obtain ⟨N_Lrat, _, hNLrat⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (16 * C_B) / (c_lam / 16)) (δ := (40 / 100 : ℝ) * certEps0) (by positivity) 0
  let C_init : ℝ := ((D₀ ^ 2 * (57 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)) : ℕ) : ℝ) * 4
  obtain ⟨N_init, _, hNinit⟩ := exists_N_const_le_rpow (C := 64 * C_init) (δ := (1 / 2 : ℝ)) (by norm_num)
  let C_bias : ℝ := 16 * (1 + 2 * R_tot) * twoPowD * 4
  obtain ⟨N_bias, hNbias⟩ := exists_N_const_mul_rpow_exp_neg_log_sq_lt (C := C_bias) (by positivity)
    (α := 3) (c := 1) one_pos (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨N_rb2, _, hNrb2⟩ := exists_N_const_le_rpow (C := (4 : ℝ)) (δ := (2 / 3 : ℝ) * p.eta1) (by positivity)
  -- Thresholds for Part (B):
  let L_ds : ℝ := 32 * (K_ref ^ 2 * (640000 / c_beta)) / p.c0
  obtain ⟨N_ds, _, hNds⟩ := exists_N_const_le_log_pow (C := L_ds) 5
  obtain ⟨N_self, _, hNself⟩ := exists_N_const_le_rpow
    (C := (32 * K_ref * (160000 / ((1 - certGloCoreRelTol) * c_cell)) * 2) / p.c0)
    (δ := (90 / 100 : ℝ) * certEps0) (by positivity)
  let K_cQ : ℝ := (Nat.ceil (4 * q.Cstate / p.c0) : ℝ)
  have hKcQNN : 0 ≤ K_cQ := Nat.cast_nonneg _
  obtain ⟨N_quad, _, hNquad⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (32 * (K_ref ^ 2 * (640000 : ℝ) * (320000 : ℝ) * 24) * (6 * K_cQ / c_beta)) / p.c0)
    (δ := (3 / 20 : ℝ) * p.eta1) (by positivity) 25
  obtain ⟨N_ar1, _, hNar1⟩ := exists_N_const_le_rpow
    (C := (64 * C_area * (4 * certAlphaDiscDerivMax)) / p.c0) (δ := (1 / 2 : ℝ)) (by norm_num)
  let C_rho1 : ℝ := ((1 / c_beta) / ((6 / 5 : ℝ) * p.c0)) *
    ((640000 : ℝ) * (640000 : ℝ) * 5 * 12 * 2 + K_ref * (K_bdy : ℝ) * (640000 : ℝ) * (640000 : ℝ) * 64)
  obtain ⟨N_rho1, _, hNrho1⟩ := exists_N_const_le_log_pow (C := 64 * C_rho1 / p.c0) 1
  let C_wh : ℝ := ((K_ref ^ 2 * (640000 : ℝ) * (640000 / c_beta)) / ((6 / 5 : ℝ) * p.c0)) *
    (48 + (K_bdy : ℝ) * 64)
  obtain ⟨N_wh, _, hNwh⟩ := exists_N_const_le_log_pow (C := 32 * C_wh / p.c0) 1
  let N_ar2 : ℕ := Nat.ceil (32 * C_area * certAlphaDiscDerivMax / p.c0) + 1
  let C_oscA : ℝ := 2 * ((Fintype.card FixedMacroKey : ℝ) ^ 2) * (51200000000 : ℝ) * (96 * 4 + 32 * 4 + 32 * 4)
  obtain ⟨N_oscA, _, hNoscA⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 32 * C_oscA / p.c0) (δ := (1 / 30 : ℝ) * p.eta1) (by positivity) 1
  -- Threshold for (B7) (non-B3 site/Euler/qSl-step errors):
  let C_ps : ℝ := 160000 / ((1 - certGloCoreRelTol) * c_cell)
  let C_R1 : ℝ := certBand1RateConst
  let C_HL : ℝ := 20 * p.C0 * p.uMax * p.eta1
  let C_B3 : ℝ := certAlphaDiscDerivMax + 1
  let C_PS : ℝ := certAlphaDiscDerivMax
  let C_Δ : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip
  let C_e1 : ℝ := 4 * certMaxStageRate ^ 2 / egloRScCap
  let C_stB : ℝ := 2 * certMaxStageRate / egloRScCap + C_e1
  let C_b7_ps : ℝ := 4 * (D_r + D_r * D_r + twoPowD * (D_r + D_r * D_r)) * C_ps
  let C_b7_sq : ℝ := 4 * ((C_HL + C_B3) * (D_r * C_R1) + D_r * D_r * (3 * C_R1 ^ 2) +
      (C_HL + C_PS) * (D_r * C_R1 + C_HL + C_B3) +
      twoPowD * (D_r * (3 * C_HL + C_B3 + 3 * D_r * C_R1 + 2 * C_PS) * C_R1 + D_r * D_r * (3 * C_R1 ^ 2)) +
      C_Δ ^ 2 + certAlphaDiscStepLip / 2) +
    8 * C_Δ * (D_r * C_R1) + twoPowD * (D_r * C_e1 + (D_r * C_stB) ^ 2)
  obtain ⟨N_b7a, _, hNb7a⟩ := exists_N_const_le_rpow (C := 32 * C_b7_ps / p.c0) (δ := (90 / 100 : ℝ) * certEps0) (by positivity)
  obtain ⟨N_b7b, _, hNb7b⟩ := exists_N_const_mul_log_pow_le_rpow (C := 32 * C_b7_sq / p.c0) (δ := (1 / 2 : ℝ)) (by norm_num) 1
  let N_allA : ℕ := max (max N_logB (max N_Vrat N_Lrat)) (max N_init (max N_bias N_rb2))
  let N_allB1 : ℕ := max (max N_ds N_self) (max N_quad (max N_ar1 N_rho1))
  let N_allB2 : ℕ := max (max N_wh N_ar2) (max N_oscA (max N_b7a N_b7b))
  refine ⟨max 3 (max N_allA (max N_allB1 N_allB2)), le_max_left _ _, fun n hnGe hn3 => ?_⟩
  intro RB2 m c_Q c_S qSl_min B_geom M_v' M_t L_ch B_raw B3_rate U_open stepRate V_max lam R_F p_bad N bias hPre
  rcases hPre with ⟨hRB2Pos, hRB2Lo, hRB2Hi, hLogGe2, hMGePow, hMLe2Pow, hMLeN, hScaleLe4, hScaleRatio⟩
  have hnA : N_allA ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)
  have hnB1 : N_allB1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hnB2 : N_allB2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hLPos : 0 < egloL n := egloL_pos (by omega)
  have hLSq : (egloL n) ^ 2 = Real.log (n : ℝ) := egloL_sq_eq_log (by omega)
  have hLogSqGe1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe2]
  have hCQGe1 : (1 : ℝ) ≤ c_Q := by
    dsimp only [c_Q]; unfold egloCQ egloCS egloCR
    have hCeil1 : (1 : ℝ) ≤ (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) := by
      have : 1 ≤ Nat.ceil (4 * q.Cstate / p.c0) := Nat.ceil_pos.mpr (by have := q.Cstate_pos; positivity)
      exact_mod_cast this
    have hLGe1 : (1 : ℝ) ≤ egloL n := by
      have : (1 : ℝ) ≤ (egloL n) ^ 2 := by rw [hLSq]; linarith only [hLogGe2]
      nlinarith only [this, hLPos]
    have hP10 : (1 : ℝ) ≤ (egloL n) ^ 10 := one_le_pow₀ hLGe1
    have hP40 : (1 : ℝ) ≤ (egloL n) ^ 40 := one_le_pow₀ hLGe1
    have hCP40 : (1 : ℝ) ≤ (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) * (egloL n) ^ 40 := by nlinarith only [hCeil1, hP40]
    nlinarith only [hP10, hCP40]
  have hQSlEq : qSl_min = (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
    dsimp only [qSl_min]; rw [Real.rpow_def_of_pos hnPos]; congr 1; ring
  have hInvQSl : 1 / qSl_min = (n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0) := by
    rw [hQSlEq, one_div, ← Real.rpow_neg hnPos.le]; congr 1; ring
  have hQSlPos : 0 < qSl_min := Real.exp_pos _
  -- Lower bound on `e_0^{6/5} = n^{-(3/10) p.eta1}`:
  have hE0Eq : (egloEClock p n 0) ^ ((6 : ℝ) / 5) = (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) := by
    unfold egloEClock eClock egloPsiStep
    simp only [Nat.cast_zero, zero_div, mul_zero, add_zero]
    rw [← Real.exp_mul, Real.rpow_def_of_pos hnPos]; congr 1; ring
  have hNm1Le : ((n / m + 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) ^ (1 - p.eta1 / 3)) := by
    have h1 : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := Nat.cast_div_le
    have hDiv : (n : ℝ) / (m : ℝ) ≤ (n : ℝ) ^ (1 - p.eta1 / 3) := by
      rw [div_le_iff₀ (lt_of_lt_of_le (Real.rpow_pos_of_pos hnPos _) hMGePow)]
      calc (n : ℝ) = (n : ℝ) ^ ((1 - p.eta1 / 3) + p.eta1 / 3) := by
            rw [show (1 - p.eta1 / 3) + p.eta1 / 3 = 1 by ring, Real.rpow_one]
        _ = (n : ℝ) ^ (1 - p.eta1 / 3) * (n : ℝ) ^ (p.eta1 / 3) := Real.rpow_add hnPos _ _
        _ ≤ (n : ℝ) ^ (1 - p.eta1 / 3) * (m : ℝ) := mul_le_mul_of_nonneg_left hMGePow (Real.rpow_nonneg hnPos.le _)
    have hOneLe : (1 : ℝ) ≤ (n : ℝ) ^ (1 - p.eta1 / 3) :=
      Real.one_le_rpow hn1 (by linarith only [hEtaSmall.1])
    push_cast; linarith only [h1, hDiv, hOneLe]
  have hNm1Ge : (1 / 4 : ℝ) * ((n : ℝ) ^ (1 - p.eta1 / 3)) ≤ ((n / m + 1 : ℕ) : ℝ) := by
    have hDiv : (n : ℝ) / (m : ℝ) - 1 ≤ ((n / m : ℕ) : ℝ) := by
      have hMpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (egloMicroGridM_pos p n)
      have hLt : n < (n / m + 1) * m := by
        have := Nat.lt_div_mul_add (a := n) (egloMicroGridM_pos p n)
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hR : (n : ℝ) < (((n / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hLt
      have hD := (div_lt_iff₀ hMpos).mpr hR
      linarith only [hD]
    have hLo : (1 / 2 : ℝ) * ((n : ℝ) ^ (1 - p.eta1 / 3)) ≤ (n : ℝ) / (m : ℝ) := by
      have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (egloMicroGridM_pos p n)
      rw [le_div_iff₀ hmPos]
      calc (1 / 2 : ℝ) * ((n : ℝ) ^ (1 - p.eta1 / 3)) * (m : ℝ)
          ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ (1 - p.eta1 / 3)) * (2 * (n : ℝ) ^ (p.eta1 / 3)) :=
            mul_le_mul_of_nonneg_left hMLe2Pow (by positivity)
        _ = (n : ℝ) ^ ((1 - p.eta1 / 3) + p.eta1 / 3) := by
            rw [Real.rpow_add hnPos]; ring
        _ = (n : ℝ) := by rw [show (1 - p.eta1 / 3) + p.eta1 / 3 = 1 by ring, Real.rpow_one]
    push_cast; linarith only [hDiv, hLo, Real.rpow_nonneg hnPos.le (1 - p.eta1 / 3)]
  have hScaleGe : (1 / 16 : ℝ) * ((n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1)) ≤ egloScaleB n m := by
    unfold egloScaleB
    have hSq := pow_le_pow_left₀ (by positivity) hNm1Ge 2
    have hPow : ((n : ℝ) ^ (1 - p.eta1 / 3)) ^ 2 = (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]; congr 1; push_cast; ring
    have hCast : ((((n / m + 1) ^ 2 : ℕ) : ℝ)) = ((n / m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
    rw [hCast]
    calc (1 / 16 : ℝ) * ((n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1))
        = ((1 / 4 : ℝ) * ((n : ℝ) ^ (1 - p.eta1 / 3))) ^ 2 := by rw [mul_pow, hPow]; ring
      _ ≤ ((n / m + 1 : ℕ) : ℝ) ^ 2 := hSq
  have hScaleLe : egloScaleB n m ≤ 4 * ((n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1)) := by
    unfold egloScaleB
    have hSq := pow_le_pow_left₀ (Nat.cast_nonneg _) hNm1Le 2
    have hPow : ((n : ℝ) ^ (1 - p.eta1 / 3)) ^ 2 = (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]; congr 1; push_cast; ring
    have hCast : ((((n / m + 1) ^ 2 : ℕ) : ℝ)) = ((n / m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
    rw [hCast]
    calc ((n / m + 1 : ℕ) : ℝ) ^ 2
        ≤ (2 * ((n : ℝ) ^ (1 - p.eta1 / 3))) ^ 2 := hSq
      _ = 4 * ((n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1)) := by rw [mul_pow, hPow]; ring
  have hLogSqLe : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) := by
    have h := hNlogB n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnA))
    simpa only [one_mul] using h
  -- Upper bound on `B_raw ≤ 2 * C_B * n^{1 - p.eta1 / 3 + 0.014 * certEps0}`:
  have hBrawLe : B_raw ≤ 2 * C_B * ((n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0)) := by
    have hPowGe1 : (1 : ℝ) ≤ (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) :=
      Real.one_le_rpow hn1 (by positivity)
    have hLogLe : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) :=
      le_trans (by nlinarith only [hLogGe2]) hLogSqLe
    have hMtLe : M_t ≤ 2 * K_h * ((n / m + 1 : ℕ) : ℝ) * ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) := by
      have hNmLe2n : ((n / m + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hnPos]
        have : n / m + 1 ≤ 2 * n := by have := Nat.div_le_self n m; omega
        exact_mod_cast this
      have hEqMt : M_t = K_h * ((n / m + 1 : ℕ) : ℝ) * (((n / m + 1 : ℕ) : ℝ) / (n : ℝ)) * Real.log (n : ℝ) := by
        dsimp only [M_t, K_h]; unfold egloScaleB; push_cast; field_simp [hnPos.ne'] <;> ring
      rw [hEqMt]
      have h1 := mul_le_mul_of_nonneg_left hNmLe2n (mul_nonneg hKhNN (Nat.cast_nonneg (α := ℝ) (n / m + 1)))
      have h2 := mul_le_mul h1 hLogLe hLogPos.le (by positivity)
      linarith only [h2]
    have hNm1Ge1 : (1 : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (n / m))
    have hB1 : B_raw ≤ C_B * ((n / m + 1 : ℕ) : ℝ) * ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) := by
      dsimp only [B_raw, B_geom, L_ch, M_v', C_B]
      have hP1 : ((n / m + 1 : ℕ) : ℝ) * (2 + (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) ≤
          3 * ((n / m + 1 : ℕ) : ℝ) * (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) := by
        nlinarith only [hPowGe1, hNm1Ge1]
      have hP2 : D_r * ((n / m + 1 : ℕ) : ℝ) ≤ D_r * ((n / m + 1 : ℕ) : ℝ) * (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) := by
        have hDN : 0 ≤ D_r * ((n / m + 1 : ℕ) : ℝ) := by positivity
        nlinarith only [hPowGe1, hDN]
      have hP3 : ((n / m + 1 : ℕ) : ℝ) * (2 * M_v + (Real.log (n : ℝ)) ^ 2) ≤
          (2 * M_v + 1) * ((n / m + 1 : ℕ) : ℝ) * (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) := by
        have hIn : 2 * M_v + (Real.log (n : ℝ)) ^ 2 ≤ (2 * M_v + 1) * (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) := by
          nlinarith only [hPowGe1, hLogSqLe, hMvNN]
        have := mul_le_mul_of_nonneg_left hIn (Nat.cast_nonneg (α := ℝ) (n / m + 1))
        linarith only [this]
      have hP4 : (Real.log (n : ℝ)) ^ 2 ≤ 1 * ((n / m + 1 : ℕ) : ℝ) * (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) := by
        nlinarith only [hLogSqLe, hNm1Ge1, hPowGe1]
      linarith only [hP1, hP2, hP3, hP4, hMtLe]
    calc B_raw ≤ C_B * ((n / m + 1 : ℕ) : ℝ) * ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) := hB1
      _ ≤ C_B * (2 * ((n : ℝ) ^ (1 - p.eta1 / 3))) * ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNm1Le hCBPos.le) (Real.rpow_nonneg hnPos.le _)
      _ = 2 * C_B * (((n : ℝ) ^ (1 - p.eta1 / 3)) * ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))) := by ring
      _ = 2 * C_B * ((n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0)) := by rw [← Real.rpow_add hnPos]
  -- Lower bound on `lam`:
  have hLamGe : (c_lam / 16) * ((n : ℝ) ^ (2 - (29 / 30 : ℝ) * p.eta1)) ≤ lam := by
    have hE0Scale : (1 / 16 : ℝ) * ((n : ℝ) ^ (2 - (29 / 30 : ℝ) * p.eta1)) ≤
        (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
      rw [hE0Eq]
      calc (1 / 16 : ℝ) * ((n : ℝ) ^ (2 - (29 / 30 : ℝ) * p.eta1))
          = ((n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1)) * ((1 / 16 : ℝ) * ((n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1))) := by
              rw [← mul_assoc, mul_comm ((n : ℝ) ^ _) (1 / 16 : ℝ), mul_assoc, ← Real.rpow_add hnPos]; congr 2; ring
        _ ≤ ((n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1)) * egloScaleB n m :=
            mul_le_mul_of_nonneg_left hScaleGe (Real.rpow_nonneg hnPos.le _)
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCQGe1 hcLamPos.le)
      (mul_nonneg (Real.rpow_nonneg (egloEClock_pos p n 0).le ((6 : ℝ) / 5)) (egloScaleB_pos n m).le)
    have h2 := mul_le_mul_of_nonneg_left hE0Scale hcLamPos.le
    dsimp only [lam, c_lam] at h1 h2 ⊢; linarith only [h1, h2]
  have hLamPos : 0 < lam := lt_of_lt_of_le (by positivity) hLamGe
  -- Proof of (A1): `R_F * (2 * (V_max + (2 * B_raw / qSl_min) * lam / 3)) ≤ lam ^ 2`!
  have hA1 : R_F * (2 * (V_max + (2 * B_raw / qSl_min) * lam / 3)) ≤ lam ^ 2 := by
    have hStepRateLe : (2 * (n : ℝ)) * stepRate ≤ C_step * Real.log (n : ℝ) := by
      have h1 : (2 * (n : ℝ)) * (D_r * (certBand1RateConst / (n : ℝ))) = 2 * D_r * certBand1RateConst := by
        field_simp [hnPos.ne'] <;> ring
      have h2 : (2 * (n : ℝ)) * (K_h * (Real.log (n : ℝ) / (n : ℝ))) = 2 * K_h * Real.log (n : ℝ) := by
        field_simp [hnPos.ne'] <;> ring
      have h3 : (2 * (n : ℝ)) * ((certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))) =
          2 * (certAlphaDiscDerivMax + 1) * Real.log (n : ℝ) := by field_simp [hnPos.ne'] <;> ring
      have h4 : 2 * D_r * certBand1RateConst ≤ 2 * D_r * certBand1RateConst * Real.log (n : ℝ) := by
        have hNN : 0 ≤ 2 * D_r * certBand1RateConst := by have := certBand1RateConst_pos.le; positivity
        nlinarith only [hNN, hLogGe2]
      dsimp only [stepRate, B3_rate, K_h, C_step] at h1 h2 h3 ⊢
      have hDist : (2 * (n : ℝ)) * (D_r * (certBand1RateConst / (n : ℝ)) +
          (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) +
          (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))) =
          (2 * (n : ℝ)) * (D_r * (certBand1RateConst / (n : ℝ))) +
          (2 * (n : ℝ)) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) +
          (2 * (n : ℝ)) * ((certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))) := by ring
      rw [hDist, h1, h2, h3]; linarith only [h4]
    have hVmaxLe : V_max ≤ 32 * C_B * C_step * Real.log (n : ℝ) *
        ((n : ℝ) ^ (4 - p.eta1 - (946 / 1000 : ℝ) * certEps0)) := by
      have hEqV : V_max = ((2 * (n : ℝ)) * stepRate) * (B_raw * (U_open * (1 / qSl_min))) := by
        dsimp only [V_max]; ring
      rw [hEqV, hInvQSl]
      have hULe : U_open ≤ 16 * ((n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1)) := by
        dsimp only [U_open]; linarith only [hScaleLe]
      have hProd : B_raw * (U_open * ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0))) ≤
          32 * C_B * ((n : ℝ) ^ (4 - p.eta1 - (946 / 1000 : ℝ) * certEps0)) := by
        have hM1 := mul_le_mul hBrawLe
          (mul_le_mul_of_nonneg_right hULe (Real.rpow_nonneg hnPos.le (1 - (96 / 100 : ℝ) * certEps0)))
          (by dsimp only [U_open]; have := (egloScaleB_pos n m).le; positivity)
          (by positivity)
        refine le_trans hM1 (le_of_eq ?_)
        calc 2 * C_B * ((n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0)) *
              (16 * ((n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1)) * ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)))
            = 32 * C_B * (((n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0)) *
                ((n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1)) * ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0))) := by ring
          _ = 32 * C_B * ((n : ℝ) ^ (4 - p.eta1 - (946 / 1000 : ℝ) * certEps0)) := by
              rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 2; ring
      have hM2 := mul_le_mul hStepRateLe hProd
        (by dsimp only [B_raw, B_geom, U_open, L_ch, M_v', M_t]; have := (egloScaleB_pos n m).le; positivity)
        (by positivity)
      linarith only [hM2, show C_step * Real.log (n : ℝ) * (32 * C_B * (n : ℝ) ^ (4 - p.eta1 - (946 / 1000 : ℝ) * certEps0)) =
        32 * C_B * C_step * Real.log (n : ℝ) * (n : ℝ) ^ (4 - p.eta1 - (946 / 1000 : ℝ) * certEps0) by ring]
    -- Part 1 of `hA1`: `R_F * (2 * V_max) ≤ (1 / 2) * lam ^ 2`
    have hVPart : R_F * (2 * V_max) ≤ (1 / 2 : ℝ) * lam ^ 2 := by
      have hVr := hNVrat n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnA)))
      rw [pow_one] at hVr
      have hVr2 : 32 * 4 * C_B * C_step * Real.log (n : ℝ) ≤
          (c_lam / 16) ^ 2 * ((n : ℝ) ^ ((40 / 100 : ℝ) * certEps0)) := by
        have hM := mul_le_mul_of_nonneg_left hVr (sq_nonneg (c_lam / 16))
        have hLhs : (c_lam / 16) ^ 2 * (32 * 4 * C_B * C_step / (c_lam / 16) ^ 2 * Real.log (n : ℝ)) =
            32 * 4 * C_B * C_step * Real.log (n : ℝ) := by
          field_simp [(div_pos hcLamPos (by norm_num : (0 : ℝ) < 16)).ne']
        rwa [hLhs] at hM
      have hExp : (n : ℝ) ^ ((1 / 2 : ℝ) * certEps0) * ((n : ℝ) ^ (4 - p.eta1 - (946 / 1000 : ℝ) * certEps0)) *
            ((n : ℝ) ^ ((40 / 100 : ℝ) * certEps0)) ≤
          (n : ℝ) ^ (4 - (29 / 15 : ℝ) * p.eta1) := by
        rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaSmall.2, hEpsPos])
      have hLamSqGe : (c_lam / 16) ^ 2 * ((n : ℝ) ^ (4 - (29 / 15 : ℝ) * p.eta1)) ≤ lam ^ 2 := by
        have hSq := pow_le_pow_left₀ (by positivity) hLamGe 2
        have hP : ((n : ℝ) ^ (2 - (29 / 30 : ℝ) * p.eta1)) ^ 2 = (n : ℝ) ^ (4 - (29 / 15 : ℝ) * p.eta1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]; congr 1; push_cast; ring
        rw [mul_pow, hP] at hSq; exact hSq
      calc R_F * (2 * V_max)
          ≤ R_F * (2 * (32 * C_B * C_step * Real.log (n : ℝ) * ((n : ℝ) ^ (4 - p.eta1 - (946 / 1000 : ℝ) * certEps0)))) :=
            mul_le_mul_of_nonneg_left (by linarith only [hVmaxLe]) (Real.rpow_nonneg hnPos.le _)
        _ = (1 / 2 : ℝ) * ((32 * 4 * C_B * C_step * Real.log (n : ℝ)) *
              (R_F * ((n : ℝ) ^ (4 - p.eta1 - (946 / 1000 : ℝ) * certEps0)))) := by ring
        _ ≤ (1 / 2 : ℝ) * (((c_lam / 16) ^ 2 * ((n : ℝ) ^ ((40 / 100 : ℝ) * certEps0))) *
              (R_F * ((n : ℝ) ^ (4 - p.eta1 - (946 / 1000 : ℝ) * certEps0)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hVr2 (by positivity)) (by norm_num)
        _ = (1 / 2 : ℝ) * ((c_lam / 16) ^ 2 * (R_F * ((n : ℝ) ^ (4 - p.eta1 - (946 / 1000 : ℝ) * certEps0)) *
              ((n : ℝ) ^ ((40 / 100 : ℝ) * certEps0)))) := by ring
        _ ≤ (1 / 2 : ℝ) * ((c_lam / 16) ^ 2 * ((n : ℝ) ^ (4 - (29 / 15 : ℝ) * p.eta1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (sq_nonneg _)) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * lam ^ 2 := mul_le_mul_of_nonneg_left hLamSqGe (by norm_num)
    -- Part 2 of `hA1`: `R_F * (2 * ((2 * B_raw / qSl_min) * lam / 3)) ≤ (1 / 2) * lam ^ 2`
    have hLPart : R_F * (2 * ((2 * B_raw / qSl_min) * lam / 3)) ≤ (1 / 2 : ℝ) * lam ^ 2 := by
      have hLr := hNLrat n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnA)))
      rw [pow_zero, mul_one] at hLr
      have hLr2 : 16 * C_B ≤ (c_lam / 16) * ((n : ℝ) ^ ((40 / 100 : ℝ) * certEps0)) := by
        have hM := (div_le_iff₀ (div_pos hcLamPos (by norm_num : (0 : ℝ) < 16))).mp hLr
        exact le_trans hM (le_of_eq (mul_comm _ _))
      have hExp : (n : ℝ) ^ ((1 / 2 : ℝ) * certEps0) * ((n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0)) *
            ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)) * ((n : ℝ) ^ ((40 / 100 : ℝ) * certEps0)) ≤
          (n : ℝ) ^ (2 - (29 / 30 : ℝ) * p.eta1) := by
        rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaSmall.2, hEpsPos])
      have hCoeff : R_F * (4 * B_raw / qSl_min) ≤ (1 / 2 : ℝ) * lam := by
        rw [show 4 * B_raw / qSl_min = 4 * B_raw * (1 / qSl_min) by ring, hInvQSl]
        calc R_F * (4 * B_raw * ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)))
            ≤ R_F * (4 * (2 * C_B * ((n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0))) *
                ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hBrawLe]) (Real.rpow_nonneg hnPos.le _))
                (Real.rpow_nonneg hnPos.le _)
          _ = (1 / 2 : ℝ) * ((16 * C_B) * (R_F * ((n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0)) *
                ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)))) := by ring
          _ ≤ (1 / 2 : ℝ) * (((c_lam / 16) * ((n : ℝ) ^ ((40 / 100 : ℝ) * certEps0))) *
                (R_F * ((n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0)) *
                  ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLr2 (by positivity)) (by norm_num)
          _ = (1 / 2 : ℝ) * ((c_lam / 16) * (R_F * ((n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0)) *
                ((n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0)) * ((n : ℝ) ^ ((40 / 100 : ℝ) * certEps0)))) := by ring
          _ ≤ (1 / 2 : ℝ) * ((c_lam / 16) * ((n : ℝ) ^ (2 - (29 / 30 : ℝ) * p.eta1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (by positivity)) (by norm_num)
          _ ≤ (1 / 2 : ℝ) * lam := mul_le_mul_of_nonneg_left hLamGe (by norm_num)
      have hMul := mul_le_mul_of_nonneg_right hCoeff hLamPos.le
      have hThird : R_F * (2 * ((2 * B_raw / qSl_min) * lam / 3)) ≤ (R_F * (4 * B_raw / qSl_min)) * lam := by
        have hNN : 0 ≤ R_F * (4 * B_raw / qSl_min) * lam := by
          dsimp only [B_raw, B_geom, L_ch, M_v', M_t]; have := (egloScaleB_pos n m).le; positivity
        linarith only [hNN, show R_F * (2 * ((2 * B_raw / qSl_min) * lam / 3)) =
          (1 / 3 : ℝ) * (R_F * (4 * B_raw / qSl_min) * lam) by ring]
      linarith only [hThird, hMul, show (1 / 2 : ℝ) * lam * lam = (1 / 2 : ℝ) * lam ^ 2 by ring]
    linarith only [hVPart, hLPart, show R_F * (2 * (V_max + (2 * B_raw / qSl_min) * lam / 3)) =
      R_F * (2 * V_max) + R_F * (2 * ((2 * B_raw / qSl_min) * lam / 3)) by ring]
  -- Proof of (A2): `hInitAndMart`!
  have hA2 : ((D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)) *
        ((n / m + 1) / D₀ + 2)) : ℕ) : ℝ) +
      (1 + 2 * R_tot) * (twoPowD * (lam + bias)) ≤
      (1 / 2 : ℝ) * c_Q * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
    have hLamTerm : (1 + 2 * R_tot) * (twoPowD * lam) =
        (1 / 8 : ℝ) * c_Q * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
      dsimp only [lam]; field_simp [hR1Pos.ne', hTwoPowPos.ne'] <;> ring
    have hBiasTerm : (1 + 2 * R_tot) * (twoPowD * bias) ≤
        (1 / 8 : ℝ) * c_Q * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
      have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) := by
        dsimp only [N]; have h1 : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ certMass * (n : ℝ) :=
          Nat.floor_le (by unfold certMass; positivity)
        have h2 : certMass ≤ 2 := by unfold certMass; norm_num
        nlinarith only [h1, h2, hnPos]
      have hInvLe : 1 / qSl_min ≤ (n : ℝ) := by
        rw [hInvQSl]
        calc (n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEpsPos])
          _ = (n : ℝ) := Real.rpow_one _
      have hE0Inv : (n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaSmall.1])
          _ = (n : ℝ) := Real.rpow_one _
      have hNb := hNbias n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnA)))
      rw [show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_mul] at hNb
      have hBiasLe : (1 + 2 * R_tot) * (twoPowD * bias) ≤
          (C_bias * ((n : ℝ) ^ 3) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) *
            ((n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) * egloScaleB n m) := by
        have h1 : (N : ℝ) * (1 / qSl_min) * (n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1) ≤ 2 * ((n : ℝ) ^ 3) := by
          have hA := mul_le_mul hNLe2n hInvLe (by positivity) (by positivity)
          have hB := mul_le_mul hA hE0Inv (Real.rpow_nonneg hnPos.le _) (by positivity)
          linarith only [hB, show 2 * (n : ℝ) * (n : ℝ) * (n : ℝ) = 2 * (n : ℝ) ^ 3 by ring]
        have hEqB : (1 + 2 * R_tot) * (twoPowD * bias) =
            ((1 + 2 * R_tot) * twoPowD * 2 * ((N : ℝ) * (1 / qSl_min) * (n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1)) *
              Real.exp (-((Real.log (n : ℝ)) ^ 2))) *
            ((n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) * egloScaleB n m) := by
          dsimp only [bias, p_bad, L_ch]
          have hCancel : (n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1) * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) = 1 := by
            rw [← Real.rpow_add hnPos, show (3 / 10 : ℝ) * p.eta1 + -(3 / 10 : ℝ) * p.eta1 = 0 by ring, Real.rpow_zero]
          calc _ = ((1 + 2 * R_tot) * twoPowD * 2 * ((N : ℝ) * (1 / qSl_min)) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) *
                (1 * egloScaleB n m) := by ring
            _ = _ := by rw [← hCancel]; ring
        rw [hEqB]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.rpow_nonneg hnPos.le _) (egloScaleB_pos n m).le)
        have hMul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 + 2 * R_tot) * twoPowD * 2))
          (Real.exp_pos (-((Real.log (n : ℝ)) ^ 2))).le
        have hLeC : (1 + 2 * R_tot) * twoPowD * 2 * (2 * (n : ℝ) ^ 3) ≤ C_bias * (n : ℝ) ^ 3 := by
          dsimp only [C_bias]; have hNN : 0 ≤ (1 + 2 * R_tot) * twoPowD * (n : ℝ) ^ 3 := by positivity
          linarith only [hNN]
        have hMul2 := mul_le_mul_of_nonneg_right hLeC (Real.exp_pos (-((Real.log (n : ℝ)) ^ 2))).le
        linarith only [hMul, hMul2]
      calc (1 + 2 * R_tot) * (twoPowD * bias)
          ≤ (1 / 8 : ℝ) * ((n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) * egloScaleB n m) :=
            le_trans hBiasLe (mul_le_mul_of_nonneg_right hNb.le
              (mul_nonneg (Real.rpow_nonneg hnPos.le _) (egloScaleB_pos n m).le))
        _ = (1 / 8 : ℝ) * 1 * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloScaleB n m := by rw [hE0Eq]; ring
        _ ≤ (1 / 8 : ℝ) * c_Q * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloScaleB n m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hCQGe1 (by norm_num)) (Real.rpow_nonneg (egloEClock_pos p n 0).le _))
              (egloScaleB_pos n m).le
    have hInitTerm : ((D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)) *
          ((n / m + 1) / D₀ + 2)) : ℕ) : ℝ) ≤
        (1 / 4 : ℝ) * c_Q * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
      have hInitLe : ((D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)) *
            ((n / m + 1) / D₀ + 2)) : ℕ) : ℝ) ≤ C_init * ((n : ℝ) ^ (1 - p.eta1 / 3)) := by
        have hDivLe2 : ((n / m + 1) / D₀ + 2 : ℕ) ≤ 2 * (n / m + 1) := by
          have h1 : (n / m + 1) / D₀ ≤ n / m + 1 := Nat.div_le_self _ _
          have hGe2 : 2 ≤ n / m + 1 := by
            have : 1 ≤ n / m := Nat.div_pos hMLeN (egloMicroGridM_pos p n); omega
          omega
        have hNat2 : D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)) *
              ((n / m + 1) / D₀ + 2)) ≤
            (D₀ ^ 2 * (57 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1))) *
              (2 * (n / m + 1)) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hDivLe2
        have hR2 : ((D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)) *
              ((n / m + 1) / D₀ + 2)) : ℕ) : ℝ) ≤
            ((D₀ ^ 2 * (57 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)) : ℕ) : ℝ) *
              (2 * ((n / m + 1 : ℕ) : ℝ)) := by exact_mod_cast hNat2
        calc _ ≤ ((D₀ ^ 2 * (57 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)) : ℕ) : ℝ) *
              (2 * (2 * ((n : ℝ) ^ (1 - p.eta1 / 3)))) :=
            le_trans hR2 (mul_le_mul_of_nonneg_left (by linarith only [hNm1Le]) (Nat.cast_nonneg _))
          _ = C_init * ((n : ℝ) ^ (1 - p.eta1 / 3)) := by dsimp only [C_init]; ring
      have hIn := hNinit n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnA))
      have hExp : (n : ℝ) ^ (1 - p.eta1 / 3) * ((n : ℝ) ^ (1 / 2 : ℝ)) ≤ (n : ℝ) ^ (2 - (29 / 30 : ℝ) * p.eta1) := by
        rw [← Real.rpow_add hnPos]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaSmall.1])
      have h64 : (1 / 64 : ℝ) * ((n : ℝ) ^ (2 - (29 / 30 : ℝ) * p.eta1)) ≤
          (1 / 4 : ℝ) * c_Q * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
        rw [hE0Eq]
        have h1 : (1 / 16 : ℝ) * ((n : ℝ) ^ (2 - (29 / 30 : ℝ) * p.eta1)) ≤
            ((n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1)) * egloScaleB n m := by
          calc (1 / 16 : ℝ) * ((n : ℝ) ^ (2 - (29 / 30 : ℝ) * p.eta1))
              = ((n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1)) * ((1 / 16 : ℝ) * ((n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1))) := by
                  rw [← mul_assoc, mul_comm ((n : ℝ) ^ _) (1 / 16 : ℝ), mul_assoc, ← Real.rpow_add hnPos]; congr 2; ring
            _ ≤ ((n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1)) * egloScaleB n m :=
                mul_le_mul_of_nonneg_left hScaleGe (Real.rpow_nonneg hnPos.le _)
        have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCQGe1 (by norm_num : (0 : ℝ) ≤ 1 / 4))
          (mul_nonneg (Real.rpow_nonneg hnPos.le (-(3 / 10 : ℝ) * p.eta1)) (egloScaleB_pos n m).le)
        exact le_trans (le_of_eq (by ring))
          (le_trans h2 (le_trans (le_of_eq (by ring)) (le_trans h3 (le_of_eq (by ring)))))
      calc _ ≤ C_init * ((n : ℝ) ^ (1 - p.eta1 / 3)) := hInitLe
        _ = (1 / 64 : ℝ) * ((64 * C_init) * ((n : ℝ) ^ (1 - p.eta1 / 3))) := by ring
        _ ≤ (1 / 64 : ℝ) * (((n : ℝ) ^ (1 / 2 : ℝ)) * ((n : ℝ) ^ (1 - p.eta1 / 3))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hIn (Real.rpow_nonneg hnPos.le _)) (by norm_num)
        _ ≤ (1 / 64 : ℝ) * ((n : ℝ) ^ (2 - (29 / 30 : ℝ) * p.eta1)) :=
            mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact hExp) (by norm_num)
        _ ≤ _ := h64
    linarith only [hLamTerm, hBiasTerm, hInitTerm,
      show (1 + 2 * R_tot) * (twoPowD * (lam + bias)) =
        (1 + 2 * R_tot) * (twoPowD * lam) + (1 + 2 * R_tot) * (twoPowD * bias) by ring]
  -- Proof of (A3): `(n : ℝ) / (RB2 : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ)`!
  have hA3 : (n : ℝ) / (RB2 : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) := by
    have hRB2PosR : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2Pos
    have h4 := hNrb2 n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnA)))
    have hStep1 : (n : ℝ) / (RB2 : ℝ) ≤ 2 * ((n : ℝ) ^ (1 - p.eta1)) := by
      rw [div_le_iff₀ hRB2PosR]
      calc (n : ℝ) = (n : ℝ) ^ (1 - p.eta1) * (n : ℝ) ^ p.eta1 := by
              rw [← Real.rpow_add hnPos, show 1 - p.eta1 + p.eta1 = 1 by ring, Real.rpow_one]
        _ = 2 * ((n : ℝ) ^ (1 - p.eta1)) * ((n : ℝ) ^ p.eta1 / 2) := by ring
        _ ≤ 2 * ((n : ℝ) ^ (1 - p.eta1)) * (RB2 : ℝ) :=
            mul_le_mul_of_nonneg_left hRB2Lo (by positivity)
    have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (egloMicroGridM_pos p n)
    have hLt : n < (n / m + 1) * m := by
      have := Nat.lt_div_mul_add (a := n) (egloMicroGridM_pos p n)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hR : (n : ℝ) < ((n / m + 1 : ℕ) : ℝ) * (m : ℝ) := by exact_mod_cast hLt
    have hD : (n : ℝ) / (m : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) := (div_le_iff₀ hmPos).mpr hR.le
    have hLo : (1 / 2 : ℝ) * ((n : ℝ) ^ (1 - p.eta1 / 3)) ≤ (n : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hmPos]
      calc (1 / 2 : ℝ) * ((n : ℝ) ^ (1 - p.eta1 / 3)) * (m : ℝ)
          ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ (1 - p.eta1 / 3)) * (2 * (n : ℝ) ^ (p.eta1 / 3)) :=
            mul_le_mul_of_nonneg_left hMLe2Pow (by positivity)
        _ = (n : ℝ) := by
            rw [show (1 / 2 : ℝ) * ((n : ℝ) ^ (1 - p.eta1 / 3)) * (2 * (n : ℝ) ^ (p.eta1 / 3)) =
              (n : ℝ) ^ (1 - p.eta1 / 3) * (n : ℝ) ^ (p.eta1 / 3) by ring,
              ← Real.rpow_add hnPos, show (1 - p.eta1 / 3) + p.eta1 / 3 = 1 by ring, Real.rpow_one]
    have hMul := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hnPos.le (1 - p.eta1))
    have hAdd : (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) * (n : ℝ) ^ (1 - p.eta1) = (n : ℝ) ^ (1 - p.eta1 / 3) := by
      rw [← Real.rpow_add hnPos]; congr 1; ring
    rw [hAdd] at hMul
    linarith only [hStep1, hMul, hLo, hD]
  refine ⟨⟨hA1, hA2, hA3⟩, ?_⟩
  -- Part (B): Drift sub-term budgets!
  intro e0Pow c_qRef_eff Q_min p_site R1 H_low P_sub Δ_max e1 stepB osc_alpha
  have hB1 : (K_ref ^ 2 * (640000 / c_beta)) * c_S ≤ (1 / 32 : ℝ) * p.c0 * c_Q := by
    have hDS := hNds n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnB1))
    have hL10 : (egloL n) ^ 10 = (Real.log (n : ℝ)) ^ 5 := by
      rw [← hLSq, ← pow_mul]
    have hCQEq : c_Q = (egloL n) ^ 10 * c_S := rfl
    have hcS0 : 0 ≤ c_S := by dsimp only [c_S]; unfold egloCS egloCR; positivity
    have hM := (div_le_iff₀ hc0Pos).mp hDS
    rw [hCQEq, hL10]
    have hM2 := mul_le_mul_of_nonneg_right hM hcS0
    linarith only [hM2, show (1 / 32 : ℝ) * p.c0 * ((Real.log (n : ℝ)) ^ 5 * c_S) =
      (1 / 32 : ℝ) * (p.c0 * (Real.log (n : ℝ)) ^ 5 * c_S) by ring]
  have hB2 : K_ref * ((160000 : ℝ) / Q_min) * 2 ≤ (1 / 32 : ℝ) * p.c0 * c_Q * (Real.log (n : ℝ) / (n : ℝ)) * e0Pow := by
    have hS := hNself n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnB1))
    have hM := (div_le_iff₀ hc0Pos).mp hS
    have hLog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hLogGe2]
    have hExp : (n : ℝ) ^ ((90 / 100 : ℝ) * certEps0) ≤
        (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) := by
      rw [← Real.rpow_add hnPos]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaSmall.2, hEpsPos])
    have hQMinPos : 0 < Q_min := by dsimp only [Q_min]; positivity
    have hDen : Q_min = c_qRef_eff * ((n : ℝ) * ((n : ℝ) ^ ((96 / 100 : ℝ) * certEps0))) := by
      dsimp only [Q_min]; rw [Real.rpow_add hnPos, Real.rpow_one]
    have hEqL : K_ref * ((160000 : ℝ) / Q_min) * 2 =
        (K_ref * (160000 / c_qRef_eff) * 2) / ((n : ℝ) * ((n : ℝ) ^ ((96 / 100 : ℝ) * certEps0))) := by
      rw [hDen]; field_simp [hcEffPos.ne', hnPos.ne', (Real.rpow_pos_of_pos hnPos _).ne'] <;> ring
    rw [hEqL, div_le_iff₀ (mul_pos hnPos (Real.rpow_pos_of_pos hnPos _))]
    have hRHSGe : (1 / 32 : ℝ) * p.c0 * ((n : ℝ) ^ ((90 / 100 : ℝ) * certEps0)) ≤
        (1 / 32 : ℝ) * p.c0 * c_Q * (Real.log (n : ℝ) / (n : ℝ)) * e0Pow *
          ((n : ℝ) * ((n : ℝ) ^ ((96 / 100 : ℝ) * certEps0))) := by
      have hSimp : (1 / 32 : ℝ) * p.c0 * c_Q * (Real.log (n : ℝ) / (n : ℝ)) * e0Pow *
            ((n : ℝ) * ((n : ℝ) ^ ((96 / 100 : ℝ) * certEps0))) =
          (1 / 32 : ℝ) * p.c0 * (c_Q * Real.log (n : ℝ)) *
            ((n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1)) := by
        dsimp only [e0Pow]; rw [hE0Eq]; field_simp [hnPos.ne'] <;> ring
      rw [hSimp]
      have hCQLog : (1 : ℝ) ≤ c_Q * Real.log (n : ℝ) := by nlinarith only [hCQGe1, hLog1]
      calc (1 / 32 : ℝ) * p.c0 * ((n : ℝ) ^ ((90 / 100 : ℝ) * certEps0))
          ≤ (1 / 32 : ℝ) * p.c0 * (c_Q * Real.log (n : ℝ)) * ((n : ℝ) ^ ((90 / 100 : ℝ) * certEps0)) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hCQLog, hc0Pos]) (Real.rpow_nonneg hnPos.le _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by positivity)
    dsimp only [c_qRef_eff] at hM ⊢; linarith only [hM, hRHSGe]
  have hB3 : (K_ref ^ 2 * (640000 : ℝ) * (320000 : ℝ) * 24) *
        (6 * (c_Q / c_beta) * ((n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1))) ≤ (1 / 32 : ℝ) * p.c0 := by
    have hQ := hNquad n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnB1))
    have hCQEq : c_Q = K_cQ * (Real.log (n : ℝ)) ^ 25 := by
      dsimp only [c_Q, K_cQ]; unfold egloCQ egloCS egloCR
      have h50 : (egloL n) ^ 10 * (egloL n) ^ 40 = (Real.log (n : ℝ)) ^ 25 := by
        rw [← hLSq, ← pow_add, ← pow_mul]
      calc (egloL n) ^ 10 * ((Nat.ceil (4 * q.Cstate / p.c0) : ℝ) * (egloL n) ^ 40)
          = (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) * ((egloL n) ^ 10 * (egloL n) ^ 40) := by ring
        _ = _ := by rw [h50]
    rw [hCQEq, show -(3 / 20 : ℝ) * p.eta1 = -((3 / 20 : ℝ) * p.eta1) by ring, Real.rpow_neg hnPos.le,
        show (K_ref ^ 2 * (640000 : ℝ) * (320000 : ℝ) * 24) * (6 * (K_cQ * (Real.log (n : ℝ)) ^ 25 / c_beta) * ((n : ℝ) ^ ((3 / 20 : ℝ) * p.eta1))⁻¹) =
          ((K_ref ^ 2 * 640000 * 320000 * 24) * (6 * (K_cQ * (Real.log (n : ℝ)) ^ 25 / c_beta))) / (n : ℝ) ^ ((3 / 20 : ℝ) * p.eta1) by ring,
        div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
    have hM := mul_le_mul_of_nonneg_left hQ hc0Pos.le
    have hLhs : p.c0 * ((32 * (K_ref ^ 2 * (640000 : ℝ) * (320000 : ℝ) * 24) * (6 * K_cQ / c_beta)) / p.c0 *
        (Real.log (n : ℝ)) ^ 25) =
        32 * ((K_ref ^ 2 * (640000 : ℝ) * (320000 : ℝ) * 24) * (6 * (K_cQ * (Real.log (n : ℝ)) ^ 25 / c_beta))) := by
      field_simp [hc0Pos.ne', hcBetaPos.ne'] <;> ring
    rw [hLhs] at hM
    linarith only [hM,
      show (1 / 32 : ℝ) * p.c0 * (n : ℝ) ^ ((3 / 20 : ℝ) * p.eta1) =
        (1 / 32 : ℝ) * (p.c0 * (n : ℝ) ^ ((3 / 20 : ℝ) * p.eta1)) by ring]
  have hB4a : (C_area / (n : ℝ)) * (4 * certAlphaDiscDerivMax) ≤ (1 / 64 : ℝ) * p.c0 * c_Q * e0Pow := by
    have hA := hNar1 n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnB1)))
    have hM := (div_le_iff₀ hc0Pos).mp hA
    have hExp : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) := by
      calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 + -(3 / 10 : ℝ) * p.eta1) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaSmall.1])
        _ = (n : ℝ) * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) := by rw [Real.rpow_add hnPos, Real.rpow_one]
    rw [show (C_area / (n : ℝ)) * (4 * certAlphaDiscDerivMax) = (C_area * (4 * certAlphaDiscDerivMax)) / (n : ℝ) by ring,
        div_le_iff₀ hnPos]
    have hRHSGe : (1 / 64 : ℝ) * p.c0 * ((n : ℝ) ^ (1 / 2 : ℝ)) ≤ (1 / 64 : ℝ) * p.c0 * c_Q * e0Pow * (n : ℝ) := by
      dsimp only [e0Pow]; rw [hE0Eq]
      calc (1 / 64 : ℝ) * p.c0 * ((n : ℝ) ^ (1 / 2 : ℝ))
          ≤ (1 / 64 : ℝ) * p.c0 * c_Q * ((n : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hCQGe1, hc0Pos]) (Real.rpow_nonneg hnPos.le _)
        _ ≤ (1 / 64 : ℝ) * p.c0 * c_Q * ((n : ℝ) * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1)) :=
            mul_le_mul_of_nonneg_left hExp (by positivity)
        _ = _ := by ring
    linarith only [hM, hRHSGe]
  -- Shared bound on `m * (8 * n * (n/m+1) * (1 + ln n) + 4 * (n/RB2)²) / (n³ * ln n) ≤ 64 / n`:
  have hBoxDiv : (m : ℝ) *
      ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
        (((n : ℝ) ^ 3) * Real.log (n : ℝ))) ≤ 64 / (n : ℝ) := by
    have hNm1 : (m : ℝ) * ((n / m + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : m * (n / m) ≤ n := Nat.mul_div_le n m
      have hNat : m * (n / m + 1) ≤ 2 * n := by rw [Nat.mul_add, Nat.mul_one]; omega
      exact_mod_cast hNat
    have hOneLog : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith only [hLogGe2]
    have hT1 : (m : ℝ) * (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ))) ≤
        32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
      calc _ = 8 * (n : ℝ) * ((m : ℝ) * ((n / m + 1 : ℕ) : ℝ)) * (1 + Real.log (n : ℝ)) := by ring
        _ ≤ 8 * (n : ℝ) * (2 * (n : ℝ)) * (2 * Real.log (n : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNm1 (by positivity)) hOneLog (by linarith only [hLogPos]) (by positivity)
        _ = 32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by ring
    have hT2 : (m : ℝ) * (4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) ≤ 32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
      have hSq : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ ((n / m + 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hA3 2
      have hNmLe2n : ((n / m + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have : n / m + 1 ≤ 2 * n := by have := Nat.div_le_self n m; omega
        exact_mod_cast this
      calc (m : ℝ) * (4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2)
          ≤ 4 * ((m : ℝ) * ((n / m + 1 : ℕ) : ℝ)) * ((n / m + 1 : ℕ) : ℝ) := by
            have := mul_le_mul_of_nonneg_left hSq (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (by norm_num : (0 : ℝ) ≤ 4))
            linarith only [this]
        _ ≤ 4 * (2 * (n : ℝ)) * (2 * (n : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNm1 (by norm_num)) hNmLe2n (Nat.cast_nonneg _) (by positivity)
        _ = 16 * ((n : ℝ) ^ 2) := by ring
        _ ≤ 32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by nlinarith only [hLogGe2, sq_nonneg (n : ℝ)]
    rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos (pow_pos hnPos 3) hLogPos) hnPos]
    have hSum : (m : ℝ) * (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) ≤
        64 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
      rw [mul_add]; linarith only [hT1, hT2]
    nlinarith only [hSum, hnPos]
  have hB4b : ((1 / c_beta) / ((6 / 5 : ℝ) * p.c0)) *
        ((640000 : ℝ) * (640000 : ℝ) * 5 * 12 * ((1 + Real.log (n : ℝ)) / (Real.log (n : ℝ) * (n : ℝ))) +
         K_ref * (K_bdy : ℝ) * (m : ℝ) * (640000 : ℝ) * (640000 : ℝ) *
           ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
             (((n : ℝ) ^ 3) * Real.log (n : ℝ)))) ≤
        (1 / 64 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := by
    have h1Log : (1 + Real.log (n : ℝ)) / (Real.log (n : ℝ) * (n : ℝ)) ≤ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hLogPos hnPos) hnPos]; nlinarith only [hLogGe2, hnPos]
    have hBox2 : K_ref * (K_bdy : ℝ) * (m : ℝ) * (640000 : ℝ) * (640000 : ℝ) *
          ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
            (((n : ℝ) ^ 3) * Real.log (n : ℝ))) ≤
        (K_ref * (K_bdy : ℝ) * (640000 : ℝ) * (640000 : ℝ) * 64) / (n : ℝ) := by
      have hMul := mul_le_mul_of_nonneg_left hBoxDiv
        (show 0 ≤ K_ref * (K_bdy : ℝ) * (640000 : ℝ) * (640000 : ℝ) by positivity)
      linarith only [hMul, show K_ref * (K_bdy : ℝ) * (640000 : ℝ) * (640000 : ℝ) *
          ((m : ℝ) * ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
            (((n : ℝ) ^ 3) * Real.log (n : ℝ)))) =
        K_ref * (K_bdy : ℝ) * (m : ℝ) * (640000 : ℝ) * (640000 : ℝ) *
          ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
            (((n : ℝ) ^ 3) * Real.log (n : ℝ))) by ring,
        show K_ref * (K_bdy : ℝ) * (640000 : ℝ) * (640000 : ℝ) * (64 / (n : ℝ)) =
          (K_ref * (K_bdy : ℝ) * (640000 : ℝ) * (640000 : ℝ) * 64) / (n : ℝ) by ring]
    have hLhsLe : ((1 / c_beta) / ((6 / 5 : ℝ) * p.c0)) *
          ((640000 : ℝ) * (640000 : ℝ) * 5 * 12 * ((1 + Real.log (n : ℝ)) / (Real.log (n : ℝ) * (n : ℝ))) +
           K_ref * (K_bdy : ℝ) * (m : ℝ) * (640000 : ℝ) * (640000 : ℝ) *
             ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
               (((n : ℝ) ^ 3) * Real.log (n : ℝ)))) ≤ C_rho1 / (n : ℝ) := by
      have hS := add_le_add (mul_le_mul_of_nonneg_left h1Log (show (0 : ℝ) ≤ (640000 : ℝ) * (640000 : ℝ) * 5 * 12 by norm_num)) hBox2
      have hM := mul_le_mul_of_nonneg_left hS (show 0 ≤ (1 / c_beta) / ((6 / 5 : ℝ) * p.c0) by positivity)
      refine le_trans hM (le_of_eq ?_)
      dsimp only [C_rho1]; ring
    have hR := hNrho1 n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnB1)))
    rw [pow_one] at hR
    have hM := (div_le_iff₀ hc0Pos).mp hR
    refine le_trans hLhsLe ?_
    rw [show (1 / 64 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) = ((1 / 64 : ℝ) * p.c0 * Real.log (n : ℝ)) / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith only [hM]) hnPos.le
  have hB5 : ((K_ref ^ 2 * (640000 : ℝ) * (640000 / c_beta)) / ((6 / 5 : ℝ) * p.c0)) *
        (48 * (1 / (n : ℝ)) +
         (K_bdy : ℝ) * (m : ℝ) *
           ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
             (((n : ℝ) ^ 3) * Real.log (n : ℝ)))) ≤
        (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := by
    have hBox2 : (K_bdy : ℝ) * (m : ℝ) *
          ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
            (((n : ℝ) ^ 3) * Real.log (n : ℝ))) ≤ ((K_bdy : ℝ) * 64) / (n : ℝ) := by
      have hM := mul_le_mul_of_nonneg_left hBoxDiv (Nat.cast_nonneg (α := ℝ) K_bdy)
      linarith only [hM, show (K_bdy : ℝ) * ((m : ℝ) * ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) +
          4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) / (((n : ℝ) ^ 3) * Real.log (n : ℝ)))) =
        (K_bdy : ℝ) * (m : ℝ) * ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) +
          4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) / (((n : ℝ) ^ 3) * Real.log (n : ℝ))) by ring,
        show (K_bdy : ℝ) * (64 / (n : ℝ)) = ((K_bdy : ℝ) * 64) / (n : ℝ) by ring]
    have hLhsLe : ((K_ref ^ 2 * (640000 : ℝ) * (640000 / c_beta)) / ((6 / 5 : ℝ) * p.c0)) *
          (48 * (1 / (n : ℝ)) +
           (K_bdy : ℝ) * (m : ℝ) *
             ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
               (((n : ℝ) ^ 3) * Real.log (n : ℝ)))) ≤ C_wh / (n : ℝ) := by
      have hS := add_le_add (le_refl (48 * (1 / (n : ℝ)))) hBox2
      have hM := mul_le_mul_of_nonneg_left hS
        (show 0 ≤ (K_ref ^ 2 * (640000 : ℝ) * (640000 / c_beta)) / ((6 / 5 : ℝ) * p.c0) by positivity)
      refine le_trans hM (le_of_eq ?_)
      dsimp only [C_wh]; ring
    have hW := hNwh n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnB2))
    rw [pow_one] at hW
    have hM := (div_le_iff₀ hc0Pos).mp hW
    refine le_trans hLhsLe ?_
    rw [show (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) = ((1 / 32 : ℝ) * p.c0 * Real.log (n : ℝ)) / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith only [hM]) hnPos.le
  have hB6a : (C_area / (n : ℝ)) * certAlphaDiscDerivMax ≤ (1 / 32 : ℝ) * p.c0 := by
    have hGe : 32 * C_area * certAlphaDiscDerivMax / p.c0 ≤ (n : ℝ) := by
      have hNat : Nat.ceil (32 * C_area * certAlphaDiscDerivMax / p.c0) ≤ n :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnB2))
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hNat)
    have hM := (div_le_iff₀ hc0Pos).mp hGe
    rw [show (C_area / (n : ℝ)) * certAlphaDiscDerivMax = (C_area * certAlphaDiscDerivMax) / (n : ℝ) by ring,
        div_le_iff₀ hnPos]
    linarith only [hM]
  have hB6b : 2 * osc_alpha ≤ (1 / 32 : ℝ) * p.c0 * c_Q * e0Pow := by
    have hOneLog : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith only [hLogGe2]
    have h1 : (1 / (m : ℝ)) * ((1 + Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ)) ≤
        4 * Real.log (n : ℝ) * ((n : ℝ) ^ (-(p.eta1 / 3))) := by
      have hmInv : 1 / (m : ℝ) ≤ (n : ℝ) ^ (-(p.eta1 / 3)) := by
        rw [Real.rpow_neg hnPos.le, ← one_div]
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hnPos _) hMGePow
      have hLogFr : (1 + Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ) ≤ 4 * Real.log (n : ℝ) := by
        rw [div_le_iff₀ hLogPos]; nlinarith only [hOneLog, hLogPos]
      have hM := mul_le_mul hmInv hLogFr (by positivity) (Real.rpow_nonneg hnPos.le _)
      linarith only [hM]
    have hRB2Inv : 1 / (RB2 : ℝ) ≤ 2 * ((n : ℝ) ^ (-(p.eta1 / 3))) := by
      have hPowLe : (n : ℝ) ^ (p.eta1 / 3) ≤ (n : ℝ) ^ p.eta1 :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos])
      have hLo : (n : ℝ) ^ (p.eta1 / 3) / 2 ≤ (RB2 : ℝ) := by linarith only [hPowLe, hRB2Lo]
      rw [div_le_iff₀ (Nat.cast_pos.mpr hRB2Pos), Real.rpow_neg hnPos.le]
      calc (1 : ℝ) = 2 * ((n : ℝ) ^ (p.eta1 / 3))⁻¹ * ((n : ℝ) ^ (p.eta1 / 3) / 2) := by
              field_simp [(Real.rpow_pos_of_pos hnPos _).ne']
        _ ≤ 2 * ((n : ℝ) ^ (p.eta1 / 3))⁻¹ * (RB2 : ℝ) := mul_le_mul_of_nonneg_left hLo (by positivity)
    have h2 : (1 / (RB2 : ℝ)) * ((1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤
        4 * Real.log (n : ℝ) * ((n : ℝ) ^ (-(p.eta1 / 3))) := by
      have hFr : (1 + Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hLogPos]; linarith only [hOneLog]
      have hM := mul_le_mul hRB2Inv hFr (by positivity) (by positivity)
      have hLog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hLogGe2]
      have hNN : 0 ≤ (n : ℝ) ^ (-(p.eta1 / 3)) := Real.rpow_nonneg hnPos.le _
      nlinarith only [hM, hLog1, hNN]
    have h3 : 1 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ)) ≤ 4 * Real.log (n : ℝ) * ((n : ℝ) ^ (-(p.eta1 / 3))) := by
      have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2Pos
      have hStep : 1 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ)) ≤ 1 / (RB2 : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hRB2Pos)) hLogPos) (Nat.cast_pos.mpr hRB2Pos)]
        nlinarith only [hRB2Ge1, hLogGe2]
      have hNN : 0 ≤ (n : ℝ) ^ (-(p.eta1 / 3)) := Real.rpow_nonneg hnPos.le _
      nlinarith only [hStep, hRB2Inv, hLogGe2, hNN]
    have hOscLe : 2 * osc_alpha ≤ C_oscA * Real.log (n : ℝ) * ((n : ℝ) ^ (-(p.eta1 / 3))) := by
      dsimp only [osc_alpha, C_oscA]
      have hIn : 96 * (1 / (m : ℝ)) * ((1 + Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ)) +
            32 * (1 / (RB2 : ℝ)) * ((1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) +
            32 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
          (96 * 4 + 32 * 4 + 32 * 4) * Real.log (n : ℝ) * ((n : ℝ) ^ (-(p.eta1 / 3))) := by
        have h3' : 32 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ)) = 32 * (1 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ))) := by ring
        rw [h3']
        linarith only [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 96),
          mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 32),
          mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 32),
          show 96 * ((1 / (m : ℝ)) * ((1 + Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ))) =
            96 * (1 / (m : ℝ)) * ((1 + Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ)) by ring,
          show 32 * ((1 / (RB2 : ℝ)) * ((1 + Real.log (n : ℝ)) / Real.log (n : ℝ))) =
            32 * (1 / (RB2 : ℝ)) * ((1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) by ring]
      have hM := mul_le_mul_of_nonneg_left hIn
        (show 0 ≤ 2 * ((Fintype.card FixedMacroKey : ℝ) ^ 2) * (51200000000 : ℝ) by positivity)
      linarith only [hM]
    have hO := hNoscA n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnB2))
    rw [pow_one] at hO
    have hM := mul_le_mul_of_nonneg_left hO hc0Pos.le
    have hLhs : p.c0 * (32 * C_oscA / p.c0 * Real.log (n : ℝ)) = 32 * (C_oscA * Real.log (n : ℝ)) := by
      field_simp [hc0Pos.ne'] <;> ring
    rw [hLhs] at hM
    have hExp : (n : ℝ) ^ ((1 / 30 : ℝ) * p.eta1) * (n : ℝ) ^ (-(p.eta1 / 3)) = (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) := by
      rw [← Real.rpow_add hnPos]; congr 1; ring
    calc 2 * osc_alpha ≤ (C_oscA * Real.log (n : ℝ)) * ((n : ℝ) ^ (-(p.eta1 / 3))) := hOscLe
      _ ≤ ((1 / 32 : ℝ) * p.c0 * (n : ℝ) ^ ((1 / 30 : ℝ) * p.eta1)) * ((n : ℝ) ^ (-(p.eta1 / 3))) :=
          mul_le_mul_of_nonneg_right
            (by linarith only [hM, show (1 / 32 : ℝ) * p.c0 * (n : ℝ) ^ ((1 / 30 : ℝ) * p.eta1) =
              (1 / 32 : ℝ) * (p.c0 * (n : ℝ) ^ ((1 / 30 : ℝ) * p.eta1)) by ring])
            (Real.rpow_nonneg hnPos.le _)
      _ = (1 / 32 : ℝ) * p.c0 * 1 * e0Pow := by
          dsimp only [e0Pow]; rw [hE0Eq, mul_assoc, hExp]; ring
      _ ≤ (1 / 32 : ℝ) * p.c0 * c_Q * e0Pow :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCQGe1 (by positivity))
            (Real.rpow_nonneg (egloEClock_pos p n 0).le _)
  have hB7 : 4 * (detSiteDriftErrBudget D_r p_site R1 H_low B3_rate P_sub twoPowD +
        Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
      (4 * Δ_max * (D_r * R1)) * 2 +
      twoPowD * (D_r * e1 + (D_r * stepB) ^ 2) ≤
      (1 / 16 : ℝ) * p.c0 * c_Q * (Real.log (n : ℝ) / (n : ℝ)) * e0Pow := by
    have hLog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hLogGe2]
    have hRate1 : 1 / (n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hLog1 hnPos.le
    have hSq1 : 1 / ((n : ℝ) ^ 2) ≤ (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_right hLogSqGe1 (sq_nonneg _)
    have hLogSqDiv : Real.log (n : ℝ) / ((n : ℝ) ^ 2) ≤ (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_right (by nlinarith only [hLogGe2]) (sq_nonneg _)
    have hR1Le : R1 ≤ C_R1 * (Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp only [R1, C_R1]
      rw [show certBand1RateConst / (n : ℝ) = certBand1RateConst * (1 / (n : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left hRate1 certBand1RateConst_pos.le
    have hΔEq : Δ_max = C_Δ * (Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp only [Δ_max, C_Δ]; unfold egloRSDeltaMax; rw [certScheduleBaseActual_uMax]
    have he1Le : e1 ≤ C_e1 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
      dsimp only [e1, C_e1]
      have hEq : 4 * (certMaxStageRate / (n : ℝ)) ^ 2 / egloRScCap =
          (4 * certMaxStageRate ^ 2 / egloRScCap) * (1 / ((n : ℝ) ^ 2)) := by
        rw [div_pow]; ring
      rw [hEq]; exact mul_le_mul_of_nonneg_left hSq1 (by have := egloRScCap_pos; positivity)
    have hStBLe : stepB ≤ C_stB * (Real.log (n : ℝ) / (n : ℝ)) := by
      have h1 : 2 * certMaxStageRate / (egloRScCap * (n : ℝ)) ≤
          (2 * certMaxStageRate / egloRScCap) * (Real.log (n : ℝ) / (n : ℝ)) := by
        rw [show 2 * certMaxStageRate / (egloRScCap * (n : ℝ)) = (2 * certMaxStageRate / egloRScCap) * (1 / (n : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left hRate1 (by have := certMaxStageRate_pos_rs; have := egloRScCap_pos; positivity)
      have h2 : e1 ≤ C_e1 * (Real.log (n : ℝ) / (n : ℝ)) := by
        have hRateLe1 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one hnPos]; exact le_trans (Real.log_le_sub_one_of_pos hnPos) (by linarith)
        have hSqLe : (Real.log (n : ℝ) / (n : ℝ)) ^ 2 ≤ Real.log (n : ℝ) / (n : ℝ) := by
          nlinarith only [hRateLe1, div_nonneg hLogPos.le hnPos.le]
        exact le_trans he1Le (mul_le_mul_of_nonneg_left hSqLe (by have := egloRScCap_pos; positivity))
      dsimp only [stepB, C_stB]; linarith only [h1, h2]
    have hSplit :
        4 * (detSiteDriftErrBudget D_r p_site R1 H_low B3_rate P_sub twoPowD +
             Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
          (4 * Δ_max * (D_r * R1)) * 2 +
          twoPowD * (D_r * e1 + (D_r * stepB) ^ 2) ≤
        C_b7_ps / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) +
        C_b7_sq * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
      have hpSiteEq : p_site = C_ps / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := by
        dsimp only [p_site, Q_min, C_ps, c_qRef_eff]
        field_simp [hcEffPos.ne', (Real.rpow_pos_of_pos hnPos _).ne'] <;> ring
      have hDetLe : detSiteDriftErrBudget D_r p_site R1 H_low B3_rate P_sub twoPowD ≤
          (D_r + D_r * D_r + twoPowD * (D_r + D_r * D_r)) * p_site +
          ((C_HL + C_B3) * (D_r * C_R1) + D_r * D_r * (3 * C_R1 ^ 2) +
           (C_HL + C_PS) * (D_r * C_R1 + C_HL + C_B3) +
           twoPowD * (D_r * (3 * C_HL + C_B3 + 3 * D_r * C_R1 + 2 * C_PS) * C_R1 +
             D_r * D_r * (3 * C_R1 ^ 2))) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
        have hRateNN : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := div_nonneg hLogPos.le hnPos.le
        have hR1Sq : R1 ^ 2 ≤ C_R1 ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
          have := pow_le_pow_left₀ (by dsimp only [R1]; have := certBand1RateConst_pos.le; positivity) hR1Le 2
          rwa [mul_pow] at this
        have hCH0 : 0 ≤ C_HL := by dsimp only [C_HL]; have := p.C0_pos.le; rw [certScheduleBaseActual_uMax]; positivity
        have hCB30 : 0 ≤ C_B3 := by dsimp only [C_B3]; unfold certAlphaDiscDerivMax; norm_num
        have hCPS0 : 0 ≤ C_PS := by dsimp only [C_PS]; unfold certAlphaDiscDerivMax; norm_num
        have hCR10 : 0 ≤ C_R1 := certBand1RateConst_pos.le
        have hD0 : 0 ≤ D_r := Nat.cast_nonneg _
        unfold detSiteDriftErrBudget
        have hT1 : (H_low + B3_rate) * (D_r * R1) ≤
            (C_HL + C_B3) * (D_r * C_R1) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
          have hA : H_low + B3_rate = (C_HL + C_B3) * (Real.log (n : ℝ) / (n : ℝ)) := by
            dsimp only [H_low, B3_rate, C_HL, C_B3]; ring
          rw [hA]
          have hM := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR1Le hD0)
            (mul_nonneg (add_nonneg hCH0 hCB30) hRateNN)
          linarith only [hM, show (C_HL + C_B3) * (Real.log (n : ℝ) / (n : ℝ)) * (D_r * (C_R1 * (Real.log (n : ℝ) / (n : ℝ)))) =
            (C_HL + C_B3) * (D_r * C_R1) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 by ring]
        have hT2 : D_r * D_r * (3 * R1 ^ 2) ≤ D_r * D_r * (3 * C_R1 ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
          have hM := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR1Sq (by norm_num : (0 : ℝ) ≤ 3)) (mul_nonneg hD0 hD0)
          linarith only [hM, show D_r * D_r * (3 * (C_R1 ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2)) =
            D_r * D_r * (3 * C_R1 ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 by ring]
        have hT3 : (H_low + P_sub) * (D_r * R1 + H_low + B3_rate) ≤
            (C_HL + C_PS) * (D_r * C_R1 + C_HL + C_B3) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
          have hA : H_low + P_sub = (C_HL + C_PS) * (Real.log (n : ℝ) / (n : ℝ)) := by
            dsimp only [H_low, P_sub, C_HL, C_PS]; ring
          have hB : D_r * R1 + H_low + B3_rate ≤ (D_r * C_R1 + C_HL + C_B3) * (Real.log (n : ℝ) / (n : ℝ)) := by
            dsimp only [H_low, B3_rate, C_HL, C_B3]
            have := mul_le_mul_of_nonneg_left hR1Le hD0; linarith only [this]
          rw [hA]
          have hM := mul_le_mul_of_nonneg_left hB (mul_nonneg (add_nonneg hCH0 hCPS0) hRateNN)
          linarith only [hM, show (C_HL + C_PS) * (Real.log (n : ℝ) / (n : ℝ)) *
              ((D_r * C_R1 + C_HL + C_B3) * (Real.log (n : ℝ) / (n : ℝ))) =
            (C_HL + C_PS) * (D_r * C_R1 + C_HL + C_B3) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 by ring]
        have hT4 : D_r * ((3 * H_low + B3_rate + 3 * D_r * R1 + 2 * P_sub) * R1) ≤
            D_r * (3 * C_HL + C_B3 + 3 * D_r * C_R1 + 2 * C_PS) * C_R1 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
          have hA : 3 * H_low + B3_rate + 3 * D_r * R1 + 2 * P_sub ≤
              (3 * C_HL + C_B3 + 3 * D_r * C_R1 + 2 * C_PS) * (Real.log (n : ℝ) / (n : ℝ)) := by
            dsimp only [H_low, B3_rate, P_sub, C_HL, C_B3, C_PS]
            have := mul_le_mul_of_nonneg_left hR1Le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hD0)
            linarith only [this]
          have hM := mul_le_mul_of_nonneg_left
            (mul_le_mul hA hR1Le (by dsimp only [R1]; positivity) (by positivity)) hD0
          linarith only [hM, show D_r * ((3 * C_HL + C_B3 + 3 * D_r * C_R1 + 2 * C_PS) * (Real.log (n : ℝ) / (n : ℝ)) *
              (C_R1 * (Real.log (n : ℝ) / (n : ℝ)))) =
            D_r * (3 * C_HL + C_B3 + 3 * D_r * C_R1 + 2 * C_PS) * C_R1 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 by ring]
        have hT45 : twoPowD * (D_r * (p_site + (3 * H_low + B3_rate + 3 * D_r * R1 + 2 * P_sub) * R1) +
              D_r * D_r * (p_site + 3 * R1 ^ 2)) ≤
            twoPowD * ((D_r + D_r * D_r) * p_site +
              (D_r * (3 * C_HL + C_B3 + 3 * D_r * C_R1 + 2 * C_PS) * C_R1 + D_r * D_r * (3 * C_R1 ^ 2)) *
                (Real.log (n : ℝ) / (n : ℝ)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hTwoPowPos.le
          linarith only [hT2, hT4]
        linarith only [hT1, hT2, hT3, hT45]
      have hΔSq : Δ_max ^ 2 = C_Δ ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by rw [hΔEq, mul_pow]
      have hLip : (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) ≤
          (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hLogSqDiv (by unfold certAlphaDiscStepLip; norm_num)
      have hCross : (4 * Δ_max * (D_r * R1)) * 2 ≤
          (8 * C_Δ * (D_r * C_R1)) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
        rw [hΔEq]
        have hCΔNN : 0 ≤ C_Δ := by dsimp only [C_Δ]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos.le; rw [certScheduleBaseActual_uMax]; positivity
        have hM := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hR1Le (Nat.cast_nonneg (α := ℝ) (Fintype.card (PaperBand1DirIdx p.R0))))
          (show 0 ≤ 8 * C_Δ * (Real.log (n : ℝ) / (n : ℝ)) by positivity)
        linarith only [hM, show (4 * (C_Δ * (Real.log (n : ℝ) / (n : ℝ))) * (D_r * R1)) * 2 =
          8 * C_Δ * (Real.log (n : ℝ) / (n : ℝ)) * (D_r * R1) by ring,
          show 8 * C_Δ * (Real.log (n : ℝ) / (n : ℝ)) * (D_r * (C_R1 * (Real.log (n : ℝ) / (n : ℝ)))) =
          8 * C_Δ * (D_r * C_R1) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 by ring]
      have hEu : twoPowD * (D_r * e1 + (D_r * stepB) ^ 2) ≤
          twoPowD * (D_r * C_e1 + (D_r * C_stB) ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left he1Le (Nat.cast_nonneg (α := ℝ) (Fintype.card (PaperBand1DirIdx p.R0)))
        have h2 : (D_r * stepB) ^ 2 ≤ (D_r * C_stB) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
          have hStNN : 0 ≤ stepB := by dsimp only [stepB, e1]; have := certMaxStageRate_pos_rs; have := egloRScCap_pos; positivity
          have hB := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (PaperBand1DirIdx p.R0))) hStNN)
            (mul_le_mul_of_nonneg_left hStBLe (Nat.cast_nonneg (α := ℝ) (Fintype.card (PaperBand1DirIdx p.R0)))) 2
          linarith only [hB, show (D_r * (C_stB * (Real.log (n : ℝ) / (n : ℝ)))) ^ 2 =
            (D_r * C_stB) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 by ring]
        have hM := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hTwoPowPos.le
        linarith only [hM, show twoPowD * (D_r * (C_e1 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2) +
            (D_r * C_stB) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2) =
          twoPowD * (D_r * C_e1 + (D_r * C_stB) ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 by ring]
      rw [hpSiteEq] at hDetLe ⊢
      have hCpsEq : 4 * ((D_r + D_r * D_r + twoPowD * (D_r + D_r * D_r)) *
            (C_ps / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) =
          C_b7_ps / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := by
        dsimp only [C_b7_ps]; ring
      have hCsqEq : 4 * (((C_HL + C_B3) * (D_r * C_R1) + D_r * D_r * (3 * C_R1 ^ 2) +
              (C_HL + C_PS) * (D_r * C_R1 + C_HL + C_B3) +
              twoPowD * (D_r * (3 * C_HL + C_B3 + 3 * D_r * C_R1 + 2 * C_PS) * C_R1 +
                D_r * D_r * (3 * C_R1 ^ 2))) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 +
            C_Δ ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 +
            (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2) +
          (8 * C_Δ * (D_r * C_R1)) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 +
          twoPowD * (D_r * C_e1 + (D_r * C_stB) ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 =
          C_b7_sq * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
        dsimp only [C_b7_sq]; ring
      linarith only [hDetLe, hΔSq, hLip, hCross, hEu, hCpsEq, hCsqEq]
    -- Bound each of the two pieces by `(1 / 32) * p.c0 * c_Q * (ln n / n) * e0Pow`:
    have hP1 : C_b7_ps / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
        (1 / 32 : ℝ) * p.c0 * c_Q * (Real.log (n : ℝ) / (n : ℝ)) * e0Pow := by
      have hA := hNb7a n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnB2)))
      have hM := (div_le_iff₀ hc0Pos).mp hA
      have hExp : (n : ℝ) ^ ((90 / 100 : ℝ) * certEps0) ≤
          (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) := by
        rw [← Real.rpow_add hnPos]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaSmall.2, hEpsPos])
      rw [Real.rpow_add hnPos, Real.rpow_one, div_le_iff₀ (mul_pos hnPos (Real.rpow_pos_of_pos hnPos _))]
      have hRHSGe : (1 / 32 : ℝ) * p.c0 * ((n : ℝ) ^ ((90 / 100 : ℝ) * certEps0)) ≤
          (1 / 32 : ℝ) * p.c0 * c_Q * (Real.log (n : ℝ) / (n : ℝ)) * e0Pow *
            ((n : ℝ) * (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0)) := by
        have hSimp : (1 / 32 : ℝ) * p.c0 * c_Q * (Real.log (n : ℝ) / (n : ℝ)) * e0Pow *
              ((n : ℝ) * (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0)) =
            (1 / 32 : ℝ) * p.c0 * (c_Q * Real.log (n : ℝ)) *
              ((n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1)) := by
          dsimp only [e0Pow]; rw [hE0Eq]; field_simp [hnPos.ne'] <;> ring
        rw [hSimp]
        have hCQLog : (1 : ℝ) ≤ c_Q * Real.log (n : ℝ) := by nlinarith only [hCQGe1, hLog1]
        calc (1 / 32 : ℝ) * p.c0 * ((n : ℝ) ^ ((90 / 100 : ℝ) * certEps0))
            ≤ (1 / 32 : ℝ) * p.c0 * (c_Q * Real.log (n : ℝ)) * ((n : ℝ) ^ ((90 / 100 : ℝ) * certEps0)) :=
              mul_le_mul_of_nonneg_right (by nlinarith only [hCQLog, hc0Pos]) (Real.rpow_nonneg hnPos.le _)
          _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by positivity)
      linarith only [hM, hRHSGe]
    have hP2 : C_b7_sq * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 ≤
        (1 / 32 : ℝ) * p.c0 * c_Q * (Real.log (n : ℝ) / (n : ℝ)) * e0Pow := by
      have hB := hNb7b n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnB2)))
      rw [pow_one] at hB
      have hM := mul_le_mul_of_nonneg_left hB hc0Pos.le
      have hLhsB : p.c0 * (32 * C_b7_sq / p.c0 * Real.log (n : ℝ)) = 32 * (C_b7_sq * Real.log (n : ℝ)) := by
        field_simp [hc0Pos.ne'] <;> ring
      rw [hLhsB] at hM
      have hExp : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) := by
        calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 + -(3 / 10 : ℝ) * p.eta1) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaSmall.1])
          _ = (n : ℝ) * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) := by rw [Real.rpow_add hnPos, Real.rpow_one]
      have hIn : C_b7_sq * (Real.log (n : ℝ) / (n : ℝ)) ≤ (1 / 32 : ℝ) * p.c0 * c_Q * e0Pow := by
        rw [show C_b7_sq * (Real.log (n : ℝ) / (n : ℝ)) = (C_b7_sq * Real.log (n : ℝ)) / (n : ℝ) by ring,
            div_le_iff₀ hnPos]
        have hRHSGe : (1 / 32 : ℝ) * p.c0 * ((n : ℝ) ^ (1 / 2 : ℝ)) ≤ (1 / 32 : ℝ) * p.c0 * c_Q * e0Pow * (n : ℝ) := by
          dsimp only [e0Pow]; rw [hE0Eq]
          calc (1 / 32 : ℝ) * p.c0 * ((n : ℝ) ^ (1 / 2 : ℝ))
              ≤ (1 / 32 : ℝ) * p.c0 * c_Q * ((n : ℝ) ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right (by nlinarith only [hCQGe1, hc0Pos]) (Real.rpow_nonneg hnPos.le _)
            _ ≤ (1 / 32 : ℝ) * p.c0 * c_Q * ((n : ℝ) * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1)) :=
                mul_le_mul_of_nonneg_left hExp (by positivity)
            _ = _ := by ring
        linarith only [hM, hRHSGe,
          show (1 / 32 : ℝ) * p.c0 * (n : ℝ) ^ (1 / 2 : ℝ) =
            (1 / 32 : ℝ) * (p.c0 * (n : ℝ) ^ (1 / 2 : ℝ)) by ring]
      have hMul := mul_le_mul_of_nonneg_right hIn (div_nonneg hLogPos.le hnPos.le)
      linarith only [hMul, show C_b7_sq * (Real.log (n : ℝ) / (n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) =
        C_b7_sq * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 by ring,
        show (1 / 32 : ℝ) * p.c0 * c_Q * e0Pow * (Real.log (n : ℝ) / (n : ℝ)) =
        (1 / 32 : ℝ) * p.c0 * c_Q * (Real.log (n : ℝ) / (n : ℝ)) * e0Pow by ring]
    linarith only [hSplit, hP1, hP2]
  exact ⟨hB1, hB2, hB3, hB4a, hB4b, hB5, hB6a, hB6b, hB7⟩

/-- Shared `hGoodState` helper for BOTH `concretePaperSpecFull_egloQ_firstFailure_tail` and
    `concretePaperSpecFull_egloQHat_firstFailure_tail` on `rStop' := orFailureRule rStop (orFailureRule ruleStateAborted (ruleNotBand1Inv ...))`,
    valid for EVERY `ω` with `j < prefixStop rStop' ω` (NO `0 < μ.prob ω` required!). -/
private lemma egloQ_goodState_of_lt_stop'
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
    (hStk : EgloRSDepth1StkBound hn3 M_dir (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ C_stk A_stk rStop)
    (hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ))
    (hActN : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k,
        c_cell * ((n : ℝ) ^ 2) ≤ ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) *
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
    (hTolCalN : ∀ k < Nat.floor (certMass * (n : ℝ)),
      3 * egloCQ certScheduleBaseActual q n * (egloEClock certScheduleBaseActual n k) ^ ((6 : ℝ) / 5) ≤
        certGloCoreRelTol * ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)))
    (hδYLeLog : C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) *
        ((n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 8))) ≤ Real.log (n : ℝ) / (n : ℝ))
    (hDel3 : 3 * egloRSDeltaMax certScheduleBaseActual.C0 certScheduleBaseActual.eta1 n ≤ 1)
    (hPthinLe1 : egloRSPthinMax certScheduleBaseActual.C0 certScheduleBaseActual.eta1 n ≤ 1)
    (B : LiveMicroCellIdx certScheduleBaseActual.R0 M_dir (egloMicroGridM certScheduleBaseActual n))
    (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
    (hjEx : j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 B.1.cell)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) →
      FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hjI' : j < prefixStop (orFailureRule rStop (orFailureRule ruleStateAborted
      (ruleNotBand1Inv (by omega : 0 < n) (M_dir := M_dir) (RB2 := Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))) ω) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let A := microSubCellPts hn p.R0 M_dir hm B.1
    st.aborted = false ∧
    (∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0) ∧
    (∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
      (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤
        ((n / m + 1 : ℕ) : ℝ) * (2 + (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))) ∧
    (((st.openSet ∩ A).card : ℝ) *
      ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) ≤
      egloScaleB n m * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)))) ∧
    (((st.openSet ∩ A).card : ℝ) ≤
      (4 * egloScaleB n m) * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) B.1.cell) ∧
    (∀ v ∈ st.openSet ∩ A,
      band2DelProb spec j st v ≤ spec.hLowMax j ∧
      (spec.hLowMax j - band2DelProb spec j st v) + spec.pSub j v ≤ 1 ∧
      band3DelProb spec j st v ≤ (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))) ∧
    (∀ l : PaperBand1LineIdx n p.R0, (st.lineState l).1 < 2 →
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate j l ∧
      spec.targetRate j l ≤ 1 ∧
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1) := by
  intro p hn RB2 m hm spec st A
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith only [hLogGe2]
  have huMaxPos : 0 < p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  let N := Nat.floor (certMass * (n : ℝ))
  let rStop' := orFailureRule rStop (orFailureRule ruleStateAborted
    (ruleNotBand1Inv hn (M_dir := M_dir) (RB2 := RB2) p.C0 p.uMax p.eta1))
  have hjI : j < prefixStop rStop ω := lt_of_lt_of_le hjI' (prefixStop_or_le_left rStop _ ω)
  let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
  have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
  have hNotStop' : ¬ rStop' jF (pathPrefix ω jF) := fun hF => by
    have hLe : prefixStop rStop' ω ≤ j :=
      (firstFailure_le_iff (fun k => rStop' k (pathPrefix ω k)) jF).mpr ⟨jF, le_rfl, hF⟩
    exact Nat.not_le_of_lt hjI' hLe
  have hNotStop : ¬ rStop jF (pathPrefix ω jF) := fun h => hNotStop' (Or.inl h)
  have hNotAb : st.aborted = false := by
    have h1 : ¬ ruleStateAborted jF (pathPrefix ω jF) := fun h => hNotStop' (Or.inr (Or.inl h))
    unfold ruleStateAborted at h1; rw [hPtJ] at h1; exact Bool.eq_false_iff.mpr h1
  have hNotCore := hCovCore jF (pathPrefix ω jF) hNotStop
  have hNotExt := hCovExt jF (pathPrefix ω jF) hNotStop
  have hNotQ := hCovQ jF (pathPrefix ω jF) hNotStop
  have hNotMacro : ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) :=
    fun h => hNotCore (Or.inl h)
  have hNotEmpty : ¬ ruleGloOpenLower spec concreteEmptyThresh jF (pathPrefix ω jF) :=
    not_ruleGloOpenLower_of_not_gloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      (fun t ht c' hc' => (hActN t ht c' hc').2.2) jF (pathPrefix ω jF) hNotCore
  have hNotSlack : ¬ ruleGloBand1Slack spec jF (pathPrefix ω jF) :=
    not_ruleGloBand1Slack_of_not_gloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      (fun t ht c' hc' => (hActN t ht c' hc').2.2) hTgtLt1 hLineSum jF (pathPrefix ω jF) hNotCore
  have hNotHaz : ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 jF (pathPrefix ω jF) :=
    fun h => hNotExt (Or.inr (Or.inr (Or.inl h)))
  have hNotCone : ¬ ruleExtConeJump p.R0 jF (pathPrefix ω jF) :=
    fun h => hNotExt (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hNotGrz : ¬ ruleExtBand2CornerGrazing hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
    fun h => hNotExt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hNotSub : ¬ ruleExtBand2SubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
    fun h => hNotExt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have hNotB2Line : ¬ ruleExtBand2LineBound spec p.R0 RB2 ((21 / 10 : ℝ) * 165000) jF (pathPrefix ω jF) :=
    not_ruleExtBand2Parts_implies_not_ruleExtBand2LineBound hn3 p.R0 M_dir RB2 p.R0_pos hcCellPos hcCellPos
      hCalGraz hGeomAll
      (fun k hk c' hc' =>
        ⟨by
          unfold concreteQRef concreteQRefGen concreteQHatGen
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hActN k hk c' hc').1 (Real.exp_pos _).le,
         (hActN k hk c' hc').2.1⟩)
      hNotMacro hNotGrz hNotSub
  have hNonempty : ∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0 := by
    intro c' hc' h0; apply hNotEmpty
    refine ⟨hj, c', hc', ?_⟩; rw [hPtJ, h0, Nat.cast_zero]; unfold concreteEmptyThresh; norm_num
  have hGeom : ∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
      (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤
        ((n / m + 1 : ℕ) : ℝ) * (2 + (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) := by
    intro c' _ w hw
    have hwO : w ∈ (pathPrefix ω jF (Fin.last j)).openSet := by rw [hPtJ]; exact (Finset.mem_inter.mp hw).1
    have hG := card_microCell_geomBlocked_le_of_not_coneJump (M_dir := M_dir) hn hm hNotCone B.1 hwO
    dsimp only at hG; rwa [hPtJ] at hG
  have hMt : ((st.openSet ∩ A).card : ℝ) *
      ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) ≤
      egloScaleB n m * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) := by
    have hCard : ((st.openSet ∩ A).card : ℝ) ≤ egloScaleB n m :=
      le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
        (microSubCellPts_card_le_scaleB hn p.R0 M_dir hm B.1)
    have hK0 : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) := by
      unfold certAlphaDiscDerivMax; have := p.C0_pos.le; have := p.eta1_pos.le; positivity
    exact mul_le_mul_of_nonneg_right hCard hK0
  have hUopen : ((st.openSet ∩ A).card : ℝ) ≤
      (4 * egloScaleB n m) * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) B.1.cell := by
    have hcQ1 : egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
      have hT := hTolCalN j hj
      have hB : (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) ≤ 1 :=
        pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
      have hB0 : 0 ≤ (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) := by unfold certEpsDir; positivity
      have hTol1 := certGloCoreRelTol_le_quarter
      have hTol0 := certGloCoreRelTol_nonneg
      have hQNN : 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
        mul_nonneg (egloCQ_pos p q (n := n) (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le _)
      nlinarith only [hT, hB, hB0, hTol1, hTol0, hQNN]
    have hOB := eglo_openB3_le_of_not_egloQ p hn M_dir RB2 jF (pathPrefix ω jF) hNotQ hcQ1 B hjEx
    dsimp only at hOB; rw [hPtJ] at hOB
    have hStep := (eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le B.1.cell).2
    have hqNextPos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) B.1.cell := Real.exp_pos _
    have hqLe : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j B.1.cell ≤
        2 * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) B.1.cell :=
      (div_le_iff₀ hqNextPos).mp hStep
    calc ((st.openSet ∩ A).card : ℝ)
        ≤ 2 * egloScaleB n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j B.1.cell := hOB
      _ ≤ 2 * egloScaleB n m * (2 * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) B.1.cell) :=
          mul_le_mul_of_nonneg_left hqLe (by have := (egloScaleB_pos n m).le; positivity)
      _ = _ := by ring
  have hDel : ∀ v ∈ st.openSet ∩ A,
      band2DelProb spec j st v ≤ spec.hLowMax j ∧
      (spec.hLowMax j - band2DelProb spec j st v) + spec.pSub j v ≤ 1 ∧
      band3DelProb spec j st v ≤ (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by
    intro v hv
    have hvO : v ∈ st.openSet := (Finset.mem_inter.mp hv).1
    have hB2Lt := not_ruleExtBand2_implies_band2DelProb_lt_hLowMax (by omega : 1 < n) p.R0 M_dir RB2
      p.C0_pos huMaxPos p.eta1_pos jF hj (pathPrefix ω jF) hNotB2Line hNotHaz v
    dsimp only at hB2Lt; rw [hPtJ] at hB2Lt
    have hB2NN : 0 ≤ band2DelProb spec j st v :=
      (realHitProb_bounds (spec.A_cur j) (spec.pCell j) _ _ (spec.hp0 j) (spec.hpSum j).le).1
    have hPSubLe : spec.pSub j v ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
      concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le v
    have hLowEq : spec.hLowMax j = 20 * p.C0 * 165000 * p.eta1 * (Real.log (n : ℝ) / (n : ℝ)) := by
      change concreteHLowMax p.C0 p.uMax p.eta1 n j = _; unfold concreteHLowMax; rw [certScheduleBaseActual_uMax]; ring
    have hLowPlusSub : spec.hLowMax j + spec.pSub j v ≤ egloRSPthinMax p.C0 p.eta1 n := by
      unfold egloRSPthinMax; rw [hLowEq]; linarith only [hPSubLe]
    have hB3Pt := hStk.hB3Pt j hj ω hjI v hvO
    have hDerivLe := concreteAlphaDiscDerivGen_le_const hn3 p.R0 M_dir RB2 hj.le v
    have hEClockLe : egloEClock p n j ≤ (n : ℝ) ^ (-(p.eta1 / 8)) :=
      (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1
    have hB3ErrLe : C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j ≤
        Real.log (n : ℝ) / (n : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hEClockLe (by positivity)) hδYLeLog
    have hB3Le : band3DelProb spec j st v ≤ (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by
      have h1 := (abs_le.mp hB3Pt).2
      have h2 := mul_le_mul_of_nonneg_right hDerivLe (div_nonneg hLogPos.le hnPos.le)
      linarith only [h1, h2, hB3ErrLe]
    exact ⟨hB2Lt.le, by linarith only [hLowPlusSub, hPthinLe1, hB2NN], hB3Le⟩
  have hSlack : ∀ l : PaperBand1LineIdx n p.R0, (st.lineState l).1 < 2 →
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
  exact ⟨hNotAb, hNonempty, hGeom, hMt, hUopen, hDel, hSlack⟩

set_option maxHeartbeats 6400000 in
/-- **COMPLETE `ruleGloEgloQ` FIRST-FAILURE TAIL (`concretePaperSpecFull_egloQ_tail_discharged`)**:
    First fixes `M_osc2` (independent of `n`) via `exists_Mdir_osc2_bound`, then for EVERY
    `M_dir ≥ M_osc2` (`80000 ∣ M_dir`, `2 * certBandOscConst ≤ certEpsDir * M_dir`), discharges
    `ruleGloEgloQ` with explicit vanishing bound `egloQTailBound certScheduleBaseActual M_dir n → 0`! -/
theorem concretePaperSpecFull_egloQ_tail_discharged :
    let p := certScheduleBaseActual
    ∃ M_osc2 : ℕ, 0 < M_osc2 ∧
      ∀ {M_dir D₀ : ℕ}, M_osc2 ≤ M_dir → 80000 ∣ M_dir → 0 < D₀ →
        2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ) →
        ∀ (q : p.DEMParams) {N_qSl : ℕ}, 3 ≤ N_qSl →
        (∀ n ≥ N_qSl, ∀ (hn : 0 < n),
          let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
          ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
            ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
              Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
                concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c) →
        ∀ (C_stk : ℝ), 0 ≤ C_stk → ∀ (A_stk : ℕ),
        ∃ N_Q : ℕ, 3 ≤ N_Q ∧ ∀ n ≥ N_Q, ∀ (hn3 : 3 ≤ n),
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
            μ.probOf (fun ω =>
                prefixStop (ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n)) ω ≤ N ∧
                prefixStop (ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n)) ω ≤ prefixStop rStop ω) ≤
              egloQTailBound p M_dir n := by
  intro p
  let c_beta : ℝ := (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)
  have hcBetaPos : 0 < c_beta := pow_pos (mul_pos (by norm_num) (by unfold certEpsDir; norm_num)) _
  let ε_osc : ℝ := c_beta * p.c0 / 32
  have hεOscPos : 0 < ε_osc := by dsimp only [ε_osc]; have := p.c0_pos; positivity
  obtain ⟨M_osc2, hMosc2Pos, hOsc2⟩ := exists_Mdir_osc2_bound p p.R0_pos hεOscPos
  refine ⟨M_osc2, hMosc2Pos, fun {M_dir D₀} hMGe hDiv80k hD₀ hMSize q {N_qSl} hNqSl3 hQSlLive C_stk hCstk A_stk => ?_⟩
  have hM : 0 < M_dir := lt_of_lt_of_le hMosc2Pos hMGe
  obtain ⟨N_osc2, hNosc23, hOsc2N⟩ := hOsc2 M_dir hMGe
  obtain ⟨c_cell, C_area, hcCellPos, hCarea, N_cal, hNcal3, hCal⟩ :=
    exists_N_egloRS_base_calibrations hM hDiv80k hD₀ hMSize q hNqSl3 hQSlLive C_stk hCstk A_stk
  obtain ⟨N_Qcal, hNQcal3, hQcal⟩ := exists_N_egloQ_calibrations hM hD₀ q hcCellPos hCarea
  let N_dir : ℕ := Nat.ceil ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst) + 1
  let N_Q : ℕ := max N_osc2 (max N_cal (max N_Qcal N_dir))
  refine ⟨N_Q, le_trans hNosc23 (le_max_left _ _), fun n hnGe hn3 => ?_⟩
  have hn : 0 < n := by omega
  have hnOsc2 : N_osc2 ≤ n := le_trans (le_max_left _ _) hnGe
  have hnCal : N_cal ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)
  have hnQcal : N_Qcal ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hnDirN : N_dir ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  have hnDir : (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnDirN)
  rcases hCal n hnCal hn with ⟨hBase1, hBase2, hBase3, _⟩
  rcases hBase1 with ⟨hRB2Pos, hRB2GeR0, hRB2LeN, hRB2Lo, hRB2Hi, hLogGe2, hmPos, hMLeN,
    hMGePow, hMLe2Pow, hScaleLe4, hScaleRatio, hnSize, _⟩
  rcases hBase2 with ⟨hQSlN, hActN, hTgtLt1, hLineSum, hGeomN, hAreaN, hScaleSumN, hBetaLo, hTolCalN⟩
  rcases hBase3 with ⟨hGrazN, _, ⟨_, hδYLeLog, _, _⟩, ⟨hDel3, hPthinLe1, _, _, hMvSub, _⟩⟩
  have hPre : 1 ≤ Nat.floor ((n : ℝ) ^ p.eta1) ∧
      (n : ℝ) ^ p.eta1 / 2 ≤ ((Nat.floor ((n : ℝ) ^ p.eta1) : ℕ) : ℝ) ∧
      ((Nat.floor ((n : ℝ) ^ p.eta1) : ℕ) : ℝ) ≤ (n : ℝ) ^ p.eta1 ∧
      (2 : ℝ) ≤ Real.log (n : ℝ) ∧
      (n : ℝ) ^ (p.eta1 / 3) ≤ (egloMicroGridM p n : ℝ) ∧
      (egloMicroGridM p n : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) ∧
      egloMicroGridM p n ≤ n ∧ egloScaleB n (egloMicroGridM p n) ≤ 4 * ((n : ℝ) ^ 2) ∧
      egloScaleB n (egloMicroGridM p n) ≤ 2 * (((n / egloMicroGridM p n) ^ 2 : ℕ) : ℝ) :=
    ⟨hRB2Pos, hRB2Lo, hRB2Hi, hLogGe2, hMGePow, hMLe2Pow, hMLeN, hScaleLe4, hScaleRatio⟩
  rcases hQcal n hnQcal hn3 hPre with ⟨⟨hRatio, hInitAndMart, _⟩, ⟨hB1, hB2, hB3, hB4a, hB4b, _, hB6a, hB6b, hB7⟩⟩
  intro hn' N RB2 spec μ rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hC00 : 0 ≤ p.C0 := p.C0_pos.le
  have huMax0 : 0 ≤ p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have hEta0 : 0 ≤ p.eta1 := p.eta1_pos.le
  have hDel2 : 2 * egloRSDeltaMax p.C0 p.eta1 n ≤ 1 := by
    have h0 : 0 ≤ egloRSDeltaMax p.C0 p.eta1 n := by unfold egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
    linarith only [hDel3, h0]
  -- Replace `rStop` by `rStop'` (identical `prefixStop` on `0 < μ.prob ω`) to obtain `hGoodState` unconditionally!
  let rStop' := orFailureRule rStop (orFailureRule ruleStateAborted
    (ruleNotBand1Inv hn (M_dir := M_dir) (RB2 := RB2) p.C0 p.uMax p.eta1))
  have hProbEq :
      μ.probOf (fun ω => prefixStop (ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n)) ω ≤ N ∧
        prefixStop (ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n)) ω ≤ prefixStop rStop ω) =
      μ.probOf (fun ω => prefixStop (ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n)) ω ≤ N ∧
        prefixStop (ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n)) ω ≤ prefixStop rStop' ω) := by
    unfold FinProbSpace.probOf
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hP0 : μ.prob ω = 0
    · simp only [hP0, ite_self]
    · have hPos : 0 < μ.prob ω := lt_of_le_of_ne (μ.prob_nonneg ω) (Ne.symm hP0)
      have hEqS := prefixStop_or_ruleAbortedOrNotInv_eq_of_prob_pos hn p.C0 p.uMax p.eta1 rStop
        (fun k pref hN => not_ruleGloOpenLower_of_not_gloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
          (fun t ht c' hc' => (hActN t ht c' hc').2.2) k pref (hCovCore k pref hN)) ω hPos
      have hIff : (prefixStop (ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n)) ω ≤ N ∧
            prefixStop (ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n)) ω ≤ prefixStop rStop ω) ↔
          (prefixStop (ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n)) ω ≤ N ∧
            prefixStop (ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n)) ω ≤ prefixStop rStop' ω) := by
        rw [show prefixStop rStop' ω = prefixStop rStop ω from hEqS]
      by_cases hCond : prefixStop (ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n)) ω ≤ N ∧
          prefixStop (ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n)) ω ≤ prefixStop rStop ω
      · rw [if_pos hCond, if_pos (hIff.mp hCond)]
      · rw [if_neg hCond, if_neg (mt hIff.mpr hCond)]
  rw [hProbEq]
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
  let twoPowD : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
  let R_tot : ℝ := certMass * D_r * certBand1RateConst
  let qSl_min : ℝ := Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))
  let B_geom : ℝ := ((n / m + 1 : ℕ) : ℝ) * (2 + (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))
  let M_v : ℝ := 2 * (D_r * certBand1RateConst)
  let M_t : ℝ := egloScaleB n m * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)))
  let L_ch : ℝ := (Real.log (n : ℝ)) ^ 2
  let B_raw : ℝ := B_geom + (D_r * ((n / m + 1 : ℕ) : ℝ)) + ((n / m + 1 : ℕ) : ℝ) * (2 * M_v + L_ch) + (2 * M_t + L_ch)
  let B3_rate : ℝ := (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))
  let U_open : ℝ := 4 * egloScaleB n m
  let stepRate : ℝ := D_r * (certBand1RateConst / (n : ℝ)) +
    (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
  let V_max : ℝ := (2 * (n : ℝ)) * (B_raw * U_open * stepRate / qSl_min)
  let lam : ℝ := ((1 / 8 : ℝ) / ((1 + 2 * R_tot) * twoPowD)) * egloCQ p q n *
    (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloScaleB n m
  let R_F : ℝ := (n : ℝ) ^ ((1 / 2 : ℝ) * certEps0)
  have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have h2 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith only [h1, h2, hnPos]
  have hBrawPos : 0 < B_raw := by
    dsimp only [B_raw, B_geom, L_ch, M_v, M_t]; unfold certAlphaDiscDerivMax
    have := certBand1RateConst_pos.le; have := egloScaleB_pos n m; positivity
  have hStepPos : 0 < stepRate := by
    dsimp only [stepRate, B3_rate]; unfold certAlphaDiscDerivMax
    have := certBand1RateConst_pos.le; positivity
  have hVpos : 0 < V_max := by
    dsimp only [V_max, U_open, qSl_min]; have := egloScaleB_pos n m; positivity
  have hLamPos : 0 < lam := by
    dsimp only [lam, R_tot, twoPowD]; unfold certMass
    have := certBand1RateConst_pos.le; have := egloCQ_pos p q (n := n) (by omega)
    have := egloEClock_pos p n 0; have := egloScaleB_pos n m
    have hC2 : (0 : ℝ) < (Fintype.card (Band1StateSig p.R0) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hMartAbsorb :
      let p_bad : ℝ := 2 * Real.exp (-L_ch)
      let bias : ℝ := (N : ℝ) * (egloScaleB n m / qSl_min) * p_bad
      (1 + 2 * R_tot) * (twoPowD * (lam + bias)) ≤
        (1 / 2 : ℝ) * egloCQ p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
    have hInitNN : (0 : ℝ) ≤ ((D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)) *
        ((n / m + 1) / D₀ + 2)) : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp only [R_tot, twoPowD, lam, L_ch, qSl_min, m, N] at hInitAndMart ⊢
    linarith only [hInitAndMart, hInitNN]
  have hVarBudget : (N : ℝ) * (B_raw * U_open * stepRate / qSl_min) ≤ V_max :=
    mul_le_mul_of_nonneg_right hNLe2n (by dsimp only [U_open, qSl_min]; have := egloScaleB_pos n m; positivity)
  have hAreaHalf : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
      0 < polyArea p.R0 M_dir c ∧
      |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) - 1| ≤ C_area / (n : ℝ) :=
    fun c hc hNe => ⟨(hAreaN c hc hNe).1, (hAreaN c hc hNe).2.1⟩
  have hCareaDivHalf : C_area / (n : ℝ) ≤ 1 / 2 := by
    by_cases hAny : ∃ c ∈ paperRefinedCellFinset p.R0 M_dir, (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0
    · rcases hAny with ⟨c, hc, hNe⟩; exact (hAreaN c hc hNe).2.2
    · exfalso
      let pt0 : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
      have hc0 := paperRefinedCellOfPt_mem_finset hn p.R0 M_dir pt0
      have hMem0 : pt0 ∈ paperRefinedCellPts hn p.R0 M_dir (paperRefinedCellOfPt hn p.R0 M_dir pt0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ pt0, rfl⟩
      exact hAny ⟨_, hc0, Finset.card_pos.mpr ⟨pt0, hMem0⟩ |>.ne'⟩
  -- Main Freedman-Metzler invocation `concretePaperSpecFull_egloQ_firstFailure_tail`!
  have hMain := concretePaperSpecFull_egloQ_firstFailure_tail p hn3 hM hDiv80k hC00 huMax0 hEta0
    hDirCap hMSize hnSize hnDir rStop'
    (c_Q := egloCQ p q n) (c_drift := (1 / 2 : ℝ) * p.c0) (B_geom := B_geom) (M_v := M_v) (M_t := M_t)
    (L_ch := L_ch) (B_raw := B_raw) (qSl_min := qSl_min) (B3_rate := B3_rate) (U_open := U_open)
    (V_max := V_max) (lam := lam) (R_F := R_F)
    (egloCQ_pos p q (n := n) (by omega)) (by have := p.c0_pos.le; positivity) (by have := p.c0_pos.le; linarith only [this])
    (by dsimp only [L_ch]; positivity) hBrawPos (Real.exp_pos _) (by dsimp only [B3_rate]; unfold certAlphaDiscDerivMax; positivity)
    (by dsimp only [U_open]; have := (egloScaleB_pos n m).le; positivity) hVpos hLamPos
    hRatio le_rfl hMvSub
    (fun B j hj hjEx => hQSlN B.1.cell B.isLive (j + 1) (Nat.succ_le_of_lt hj) hjEx)
    hVarBudget hMartAbsorb
    (fun B j hj hjEx ω hjI' =>
      egloQ_goodState_of_lt_stop' hn3 hM hDiv80k hMSize q hcCellPos hCstk A_stk
        rExtExtra rStop hCovCore hCovExt hCovQ hStk hLogGe2 hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN
        hδYLeLog hDel3 hPthinLe1 B j hj hjEx ω hjI')
    -- `hStepDrift` via `concretePaperSpecFull_egloQ_stepDrift_discharge` + `egloBand3_signed_drift_decomp_clean`!
    (fun B j hj hjEx ω hjI' hProb => by
      have hjI : j < prefixStop rStop ω := lt_of_lt_of_le hjI' (prefixStop_or_le_left rStop _ ω)
      have hGS := egloQ_goodState_of_lt_stop' hn3 hM hDiv80k hMSize q hcCellPos hCstk A_stk
        rExtExtra rStop hCovCore hCovExt hCovQ hStk hLogGe2 hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN
        hδYLeLog hDel3 hPthinLe1 B j hj hjEx ω hjI'
      rcases hGS with ⟨hNotAb, hNonempty, _, _, hUopen, hDel, hSlackAll⟩
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hPtJ : pathPrefix ω jF (Fin.last j) = ω ⟨j, Nat.lt_succ_of_le hj.le⟩ := by unfold pathPrefix; congr 1
      have hNotStop : ∀ t : Fin (j + 1), ¬ rStop ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩
          (pathPrefix ω ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩) := fun t hF => by
        have hLe : prefixStop rStop ω ≤ t.1 :=
          (firstFailure_le_iff (fun k => rStop k (pathPrefix ω k))
            ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩).mpr ⟨_, le_rfl, hF⟩
        have := t.2; omega
      have hNotCoreJ := hCovCore jF (pathPrefix ω jF) (hNotStop (Fin.last j))
      have hNotQJ := hCovQ jF (pathPrefix ω jF) (hNotStop (Fin.last j))
      have hNotRSJ := hCovRS jF (pathPrefix ω jF) (hNotStop (Fin.last j))
      have hNotSJ : ¬ ruleGloEgloS p hn M_dir RB2 (egloCS p q n) jF (pathPrefix ω jF) :=
        fun h => hNotRSJ (Or.inr (Or.inr (Or.inr (Or.inl h))))
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      let A := microSubCellPts hn p.R0 M_dir hm B.1
      let qSl_next := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) B.1.cell
      let qSl_cur := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j B.1.cell
      have hqCurPos : 0 < qSl_cur := Real.exp_pos _
      have hqNextPos : 0 < qSl_next := Real.exp_pos _
      have hStepB := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le B.1.cell
      let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
      let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
      have hTol1 : 0 < 1 - certGloCoreRelTol := by linarith only [certGloCoreRelTol_le_quarter]
      have hQMinPos : 0 < Q_min := by dsimp only [Q_min, c_qRef_eff]; positivity
      have hQGe : ∀ c' ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c').card : ℝ) := fun c' hc' => by
        have hNotM : ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) :=
          fun h => hNotCoreJ (Or.inl h)
        have hAbs : |((st.openSet ∩ spec.cellPts c').card : ℝ) - concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c'| ≤
            certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c' := by
          by_contra hGt; push Not at hGt; exact hNotM ⟨hj, c', hc', by rw [hPtJ]; exact hGt⟩
        have hRefGe := (hActN j hj c' hc').2.1
        have h1 := (abs_le.mp hAbs).1
        have h2 := mul_le_mul_of_nonneg_left hRefGe hTol1.le
        rw [← mul_assoc] at h2
        dsimp only [Q_min, c_qRef_eff]
        linarith only [h1, h2,
          show (1 - certGloCoreRelTol) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c' =
            concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c' -
            certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c' by ring]
      have hSiteLe : ∀ v ∈ st.openSet ∩ A,
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') {v} ≤ (160000 : ℝ) / Q_min := by
        intro v _
        unfold realHitProb
        calc ∑ c' ∈ spec.A_cur j,
              (if ((st.openSet ∩ spec.cellPts c').card) = 0 then (0 : ℝ)
               else spec.pCell j c' * ((({v} ∩ (st.openSet ∩ spec.cellPts c')).card : ℝ) / ((st.openSet ∩ spec.cellPts c').card : ℝ)))
            ≤ ∑ c' ∈ spec.A_cur j, spec.pCell j c' * ((1 : ℝ) / Q_min) := by
              refine Finset.sum_le_sum fun c' hc' => ?_
              split_ifs with h0
              · exact mul_nonneg (spec.hp0 j c' hc') (by positivity)
              · refine mul_le_mul_of_nonneg_left ?_ (spec.hp0 j c' hc')
                have hC1 : (({v} ∩ (st.openSet ∩ spec.cellPts c')).card : ℝ) ≤ 1 := by
                  have : ({v} ∩ (st.openSet ∩ spec.cellPts c')).card ≤ ({v} : Finset _).card :=
                    Finset.card_le_card Finset.inter_subset_left
                  simpa only [Finset.card_singleton, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr this
                exact div_le_div₀ zero_le_one hC1 hQMinPos (hQGe c' hc')
          _ = (∑ c' ∈ spec.A_cur j, spec.pCell j c') * ((1 : ℝ) / Q_min) := (Finset.sum_mul _ _ _).symm
          _ = 1 * ((1 : ℝ) / Q_min) := by rw [spec.hpSum j]
          _ ≤ (160000 : ℝ) / Q_min := by rw [one_mul]; exact div_le_div_of_nonneg_right (by norm_num) hQMinPos.le
      have hRateAll : ∀ l : PaperBand1LineIdx n p.R0, spec.targetRate j l ≤ certBand1RateConst / (n : ℝ) := fun l =>
        concreteTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le l
      have hCapNext : ∀ d : PaperBand1DirIdx p.R0,
          band1CumLoadStep M_dir n (j + 1) d.1 (B.1.cell.band1Band d) ≤ 2 - egloRScCap := fun d => by
        have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize d (B.1.cell.band1Band d)
        have hMono : band1CumLoadStep M_dir n (j + 1) d.1 (B.1.cell.band1Band d) ≤
            band1CumLoadStep M_dir n N d.1 (B.1.cell.band1Band d) := by
          unfold band1CumLoadStep band1CumLoadStepGen
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hj))
              fun i _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (div_nonneg zero_le_one hnPos.le)
        exact le_trans hMono hEnd
      -- Invoke `concretePaperSpecFull_egloQ_stepDrift_discharge`!
      refine concretePaperSpecFull_egloQ_stepDrift_discharge p hn3 hRB2GeR0 hC00 huMax0 hEta0 hj B ω hProb
        hNotAb hNonempty
        (fun v hv => mem_livePts_of_live_le_exitTick hn p.C0 p.uMax p.eta1 B.isLive hjEx
          (microSubCellPts_subset_cell hn p.R0 M_dir hm B.1 (Finset.mem_inter.mp hv).2))
        (fun v hv => (hDel v hv).1) (fun v hv => (hDel v hv).2.1) hSlackAll
        (c_cap := egloRScCap) (L_rate := certMaxStageRate)
        (p_site := (160000 : ℝ) / Q_min) (R1 := certBand1RateConst / (n : ℝ))
        (H_low := (20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)))
        (B3_rate := B3_rate) (P_sub := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))
        (Δ_max := egloRSDeltaMax p.C0 p.eta1 n) (c_drift := (1 / 2 : ℝ) * p.c0) (c_Q := egloCQ p q n)
        egloRScCap_pos certMaxStageRate_pos_rs (by positivity)
        (by have := certBand1RateConst_pos.le; positivity) (by positivity)
        (by dsimp only [B3_rate]; unfold certAlphaDiscDerivMax; positivity)
        (by unfold certAlphaDiscDerivMax; positivity) (by linarith only [hDel2])
        hCapNext
        (fun d => band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n j) d.1 (B.1.cell.band1Band d))
        hSiteLe hRateAll
        (by change concreteHLowMax p.C0 p.uMax p.eta1 n j ≤ _; unfold concreteHLowMax; exact le_of_eq (by ring))
        (fun v hv => (hDel v hv).2.2)
        (fun v _ => concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le v)
        hStepB.1 ?_
      -- Discharge `hB3Budget`:
      dsimp only
      have hEMono : (egloEClock p n 0) ^ ((6 : ℝ) / 5) ≤ (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
        Real.rpow_le_rpow (egloEClock_pos p n 0).le (egloEClock_mono p hn (Nat.zero_le j)) (by norm_num)
      have hcQ1 : egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT := hTolCalN j hj
        have hB : c_beta ≤ 1 := pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hTol1 := certGloCoreRelTol_le_quarter; have hTol0 := certGloCoreRelTol_nonneg
        have hQNN : 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_nonneg (egloCQ_pos p q (n := n) (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le _)
        dsimp only [c_beta] at hB hcBetaPos; nlinarith only [hT, hB, hcBetaPos, hTol1, hTol0, hQNN]
      have hOpenCur : ((st.openSet ∩ A).card : ℝ) / qSl_cur ≤ 2 * egloScaleB n m := by
        have hOB := eglo_openB3_le_of_not_egloQ p hn M_dir RB2 jF (pathPrefix ω jF) hNotQJ hcQ1 B hjEx
        dsimp only at hOB; rw [hPtJ] at hOB
        exact (div_le_iff₀ hqCurPos).mpr (by linarith only [hOB])
      have hOpenNext : ((st.openSet ∩ A).card : ℝ) / qSl_next ≤ 4 * egloScaleB n m :=
        (div_le_iff₀ hqNextPos).mpr (by linarith only [hUopen])
      have hACardLe : (A.card : ℝ) ≤ egloScaleB n m := microSubCellPts_card_le_scaleB hn p.R0 M_dir hm B.1
      -- Bound non-B3 part via `hB7`:
      have hNonB3 :
          (((st.openSet ∩ A).card : ℝ) / qSl_next) *
            (detSiteDriftErrBudget D_r ((160000 : ℝ) / Q_min) (certBand1RateConst / (n : ℝ))
              ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ))) B3_rate
              (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) twoPowD +
             (egloRSDeltaMax p.C0 p.eta1 n) ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
          (4 * egloRSDeltaMax p.C0 p.eta1 n * (D_r * (certBand1RateConst / (n : ℝ)))) *
            (((st.openSet ∩ A).card : ℝ) / qSl_cur) +
          twoPowD * (A.card : ℝ) *
            (D_r * (4 * (certMaxStageRate / (n : ℝ)) ^ 2 / egloRScCap) +
             (D_r * (2 * certMaxStageRate / (egloRScCap * (n : ℝ)) + 4 * (certMaxStageRate / (n : ℝ)) ^ 2 / egloRScCap)) ^ 2) ≤
          (1 / 16 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
        have hDet0 : 0 ≤ detSiteDriftErrBudget D_r ((160000 : ℝ) / Q_min) (certBand1RateConst / (n : ℝ))
            ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ))) B3_rate
            (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) twoPowD +
            (egloRSDeltaMax p.C0 p.eta1 n) ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := by
          dsimp only [B3_rate, D_r, twoPowD]
          unfold detSiteDriftErrBudget certAlphaDiscDerivMax certAlphaDiscStepLip
          have := certBand1RateConst_pos.le; positivity
        have h1 := mul_le_mul_of_nonneg_right hOpenNext hDet0
        have h2 := mul_le_mul_of_nonneg_left hOpenCur
          (show 0 ≤ 4 * egloRSDeltaMax p.C0 p.eta1 n * (D_r * (certBand1RateConst / (n : ℝ))) by
            unfold egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip; have := certBand1RateConst_pos.le; positivity)
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hACardLe (show 0 ≤ twoPowD by dsimp only [twoPowD]; positivity))
          (show 0 ≤ D_r * (4 * (certMaxStageRate / (n : ℝ)) ^ 2 / egloRScCap) +
            (D_r * (2 * certMaxStageRate / (egloRScCap * (n : ℝ)) + 4 * (certMaxStageRate / (n : ℝ)) ^ 2 / egloRScCap)) ^ 2 by
            have := egloRScCap_pos; positivity)
        have hB7j := mul_le_mul_of_nonneg_right
          (le_trans hB7 (mul_le_mul_of_nonneg_left hEMono (by have := p.c0_pos.le; have := (egloCQ_pos p q (n := n) (by omega)).le; positivity)))
          (egloScaleB_pos n m).le
        have hEqSum : (4 * egloScaleB n m) *
              (detSiteDriftErrBudget D_r ((160000 : ℝ) / Q_min) (certBand1RateConst / (n : ℝ))
                ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ))) B3_rate
                (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) twoPowD +
               (egloRSDeltaMax p.C0 p.eta1 n) ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
            (4 * egloRSDeltaMax p.C0 p.eta1 n * (D_r * (certBand1RateConst / (n : ℝ)))) * (2 * egloScaleB n m) +
            twoPowD * egloScaleB n m *
              (D_r * (4 * (certMaxStageRate / (n : ℝ)) ^ 2 / egloRScCap) +
               (D_r * (2 * certMaxStageRate / (egloRScCap * (n : ℝ)) + 4 * (certMaxStageRate / (n : ℝ)) ^ 2 / egloRScCap)) ^ 2) =
            (4 * (detSiteDriftErrBudget D_r ((160000 : ℝ) / Q_min) (certBand1RateConst / (n : ℝ))
                ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ))) B3_rate
                (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) twoPowD +
               (egloRSDeltaMax p.C0 p.eta1 n) ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
             (4 * egloRSDeltaMax p.C0 p.eta1 n * (D_r * (certBand1RateConst / (n : ℝ)))) * 2 +
             twoPowD * (D_r * (4 * (certMaxStageRate / (n : ℝ)) ^ 2 / egloRScCap) +
               (D_r * (2 * certMaxStageRate / (egloRScCap * (n : ℝ)) + 4 * (certMaxStageRate / (n : ℝ)) ^ 2 / egloRScCap)) ^ 2)) *
              egloScaleB n m := by ring
        dsimp only [Q_min, c_qRef_eff, B3_rate, D_r, twoPowD] at h1 h2 h3 hB7j hEqSum ⊢
        linarith only [h1, h2, h3, hB7j, hEqSum]
      -- Now bound the main Band-3 sum `(1 / qSl_next) * ∑ σ, |∑ v ∈ stateLabeledOpenSet st A σ, ...|`!
      suffices hMainB3 :
          (1 / qSl_next) *
            (∑ σ : Band1StateSig p.R0,
              |∑ v ∈ stateLabeledOpenSet st A σ,
                (band3DelProb spec j st v -
                  concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))|) ≤
          (7 / 16 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m by
        linarith only [hMainB3, hNonB3]
      by_cases hA0 : A.card = 0
      · have hEmp : A = ∅ := Finset.card_eq_zero.mp hA0
        have hZero : (∑ σ : Band1StateSig p.R0,
            |∑ v ∈ stateLabeledOpenSet st A σ,
              (band3DelProb spec j st v -
                concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))|) = 0 := by
          refine Finset.sum_eq_zero fun σ _ => ?_
          unfold stateLabeledOpenSet; rw [hEmp]; simp
        rw [hZero, mul_zero]; have := p.c0_pos.le; have := (egloCQ_pos p q (n := n) (by omega)).le
        have := (egloEClock_pos p n j).le; have := (egloScaleB_pos n m).le; positivity
      · -- Apply `egloBand3_signed_drift_decomp_clean` to each `σ₃` and sum!
        have hInv1 : FullBand1Invariant spec (pathPrefix ω jF (Fin.last j)) := by
          rw [hPtJ]; exact fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb j hj.le
        have hInvSt : StateInvariant j (pathPrefix ω jF (Fin.last j)).toProcessState := by
          rw [hPtJ]; exact (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j hj.le
        have hOpenLoAll : ∀ t : Fin (j + 1), ∀ c ∈ spec.A_cur t.1,
            (1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
              concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c ≤
            (((pathPrefix ω jF t).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ∧
            ((pathPrefix ω jF t).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 := by
          intro t c hc
          have htLt : t.1 < N := lt_of_le_of_lt (Nat.le_of_lt_succ t.2) hj
          let tF : Fin (N + 1) := ⟨t.1, Nat.lt_succ_of_lt htLt⟩
          have hNotCoreT := hCovCore tF (pathPrefix ω tF) (hNotStop t)
          have hLo := eglo_openLo_of_not_core hn p.C0 p.uMax p.eta1 htLt (pathPrefix ω tF) hNotCoreT c hc
          have hEqPt : pathPrefix ω tF (Fin.last t.1) = pathPrefix ω jF t := by unfold pathPrefix; rfl
          rw [hEqPt] at hLo
          have hRef2 := (hActN t.1 htLt c hc).2.2
          have hPosCard : (1 : ℝ) ≤ (((pathPrefix ω jF t).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := by
            linarith only [hLo, hRef2]
          refine ⟨by unfold concreteQRef concreteQRefGen at hLo; rwa [← mul_assoc] at hLo, ?_⟩
          intro h0; rw [h0, Nat.cast_zero] at hPosCard; linarith only [hPosCard]
        have hDQAll : ∀ t : Fin (j + 1), ∀ c₁ ∈ spec.A_cur t.1, ∀ ij : Fin m × Fin m,
            |egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 t.1 (pathPrefix ω jF t) ⟨c₁, ij.1, ij.2⟩| ≤
              (egloCQ p q n / c_beta) * egloScaleB n m *
                concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ *
                (egloEClock p n t.1) ^ ((6 : ℝ) / 5) := by
          intro t c₁ hc₁ ij
          have htLt : t.1 < N := lt_of_le_of_lt (Nat.le_of_lt_succ t.2) hj
          let tF : Fin (N + 1) := ⟨t.1, Nat.lt_succ_of_lt htLt⟩
          have hNotQT := hCovQ tF (pathPrefix ω tF) (hNotStop t)
          have hc1Prop := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) htLt hc₁
          have hMicro := eglo_not_egloQ_micro_le p hn M_dir RB2 tF (pathPrefix ω tF) hNotQT
            c₁ hc1Prop.1 hc1Prop.2.2.1 hc1Prop.2.2.2 ij.1 ij.2
          have hEqPt : pathPrefix ω tF (Fin.last t.1) = pathPrefix ω jF t := by unfold pathPrefix; rfl
          dsimp only at hMicro; rw [hEqPt] at hMicro
          have hTri : |egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 t.1 (pathPrefix ω jF t) ⟨c₁, ij.1, ij.2⟩| ≤
              ∑ σ : Band1StateSig p.R0, |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 t.1 (pathPrefix ω jF t) ⟨c₁, ij.1, ij.2⟩ σ| :=
            Finset.abs_sum_le_sum_abs _ _
          have hBeta := hBetaLo t.1 htLt c₁
          have hqSl1Pos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ := Real.exp_pos _
          have hqSlLe : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ ≤
              concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ / c_beta := by
            rw [le_div_iff₀ hcBetaPos, mul_comm]
            exact mul_le_mul_of_nonneg_right hBeta hqSl1Pos.le
          calc |egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 t.1 (pathPrefix ω jF t) ⟨c₁, ij.1, ij.2⟩|
              ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ *
                  (egloCQ p q n * (egloEClock p n t.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) := le_trans hTri hMicro
            _ ≤ (concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ / c_beta) *
                  (egloCQ p q n * (egloEClock p n t.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) :=
                mul_le_mul_of_nonneg_right hqSlLe (by have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n t.1).le; have := (egloScaleB_pos n m).le; positivity)
            _ = _ := by ring
        let osc_alpha : ℝ := ((Fintype.card FixedMacroKey : ℝ) ^ 2) * (51200000000 : ℝ) *
          (96 * (1 / (m : ℝ)) * ((1 + Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ)) +
           32 * (1 / (RB2 : ℝ)) * ((1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) +
           32 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ)))
        have hOscA0 : 0 ≤ osc_alpha := by dsimp only [osc_alpha]; positivity
        have hSumSig1 : (∑ σ₃ : Band1StateSig p.R0, band1SigProbStep M_dir n j B.1.cell σ₃) ≤ 1 := by
          rw [sum_band1SigProbStep_eq_prod j B.1.cell]
          exact Finset.prod_le_one₀ (fun d _ => (betaTotOf_band1ParamOfLoad_pos _).le)
            (fun d _ => betaTotOf_band1ParamOfLoad_le_one _)
        -- Sum the 7-term decomposition over `σ₃ : Band1StateSig p.R0`!
        have hDecompSum :
            (∑ σ₃ : Band1StateSig p.R0,
              |∑ v ∈ stateLabeledOpenSet st A σ₃,
                (band3DelProb spec j st v -
                  concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))|) ≤
            (7 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
          have hPerSig := fun σ₃ : Band1StateSig p.R0 => by
            have h := egloBand3_signed_drift_decomp_clean hn3 p.R0 M_dir RB2 hRB2GeR0 hm p.C0 p.uMax p.eta1 jF hj.le
              (pathPrefix ω jF) hInv1 hInvSt (fun c₂ hc₂ => by rw [hPtJ]; exact hNonempty c₂ hc₂)
              (paperRefinedCellOfPt_mem_finset hn p.R0 M_dir) (div_nonneg hCarea hnPos.le) hOscA0
              hAreaHalf B.1 σ₃ hA0 (fun v hv v' hv' =>
                concreteAlphaDiscDerivGen_microCell_osc_le (by omega : 2 ≤ n) p.R0 M_dir RB2 hRB2Pos hm
                  (paperRefinedCellOfPt_mem_finset hn p.R0 M_dir) hj.le B.1 hv hv')
            dsimp only at h
            rw [hPtJ] at h
            exact h
          -- Term 1 (`DS_clean_err`): `≤ (1/32) * p.c0 * c_Q * (ln n / n) * e_j^{6/5} * egloScaleB * qSl_cur`
          have hT1 : (∑ σ₃ : Band1StateSig p.R0, ∑ c₂ ∈ spec.A_cur j,
                (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                  |∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
                    (egloSOpen hn p.R0 M_dir RB2 hm st c₁ c₂ B.1 σ₂ σ₃ -
                     egloTSClean hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) c₁ c₂ B.1 σ₂ σ₃)|) ≤
              (1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
            have hDS := ds_clean_err_le_of_not_egloS p hn M_dir RB2 (egloCS_ge_one p q hn3 |> le_trans zero_le_one)
              hCareaDivHalf hcBetaPos jF hj (pathPrefix ω jF) hNotSJ hAreaHalf (fun c _ => hBetaLo j hj c)
              (fun c hc => by have h := hOpenLoAll (Fin.last j) c hc; rwa [hPtJ] at h) B hjEx
            dsimp only at hDS; rw [hPtJ] at hDS
            refine le_trans hDS ?_
            have hFac : 0 ≤ (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
              have := (egloEClock_pos p n j).le; have := (egloScaleB_pos n m).le; positivity
            have hM := mul_le_mul_of_nonneg_right hB1 hFac
            exact le_trans (le_of_eq (by ring)) (le_trans hM (le_of_eq (by ring)))
          -- Term 2 (`self_err`): `≤ (1/32) * ...`
          have hT2 : (∑ σ₃ : Band1StateSig p.R0, ∑ c₂ ∈ spec.A_cur j,
                (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                  ((stateLabeledOpenSet st A σ₃ ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) ≤
              (1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
            rw [Finset.sum_comm]
            have hCardTot : (∑ σ₃ : Band1StateSig p.R0, ((stateLabeledOpenSet st A σ₃).card : ℝ)) =
                ((st.openSet ∩ A).card : ℝ) := by
              exact_mod_cast (sum_card_stateLabeledOpenSet st A)
            have hOB : ((st.openSet ∩ A).card : ℝ) ≤ 2 * egloScaleB n m * qSl_cur :=
              (div_le_iff₀ hqCurPos).mp hOpenCur |> fun h => by linarith only [h]
            have hPerC2 : ∀ c₂ ∈ spec.A_cur j,
                (∑ σ₃ : Band1StateSig p.R0,
                  (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                    ((stateLabeledOpenSet st A σ₃ ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) ≤
                  ((160000 : ℝ) / Q_min) * (2 * egloScaleB n m * qSl_cur) := by
              intro c₂ hc₂
              rw [← Finset.mul_sum]
              have hp2Le : spec.pCell j c₂ ≤ 160000 := by
                have h1 : spec.pCell j c₂ ≤ ∑ c' ∈ spec.A_cur j, spec.pCell j c' :=
                  Finset.single_le_sum (fun c' hc' => spec.hp0 j c' hc') hc₂
                rw [spec.hpSum j] at h1; linarith only [h1]
              have hFrac : spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤
                  (160000 : ℝ) / Q_min :=
                div_le_div₀ (by norm_num) hp2Le hQMinPos (hQGe c₂ hc₂)
              have hSumLe : (∑ σ₃ : Band1StateSig p.R0,
                    ((stateLabeledOpenSet st A σ₃ ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) ≤
                  2 * egloScaleB n m * qSl_cur := by
                have h1 : (∑ σ₃ : Band1StateSig p.R0,
                      ((stateLabeledOpenSet st A σ₃ ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) ≤
                    ∑ σ₃ : Band1StateSig p.R0, ((stateLabeledOpenSet st A σ₃).card : ℝ) :=
                  Finset.sum_le_sum fun σ₃ _ => Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
                rw [hCardTot] at h1; exact le_trans h1 hOB
              exact mul_le_mul hFrac hSumLe (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
            have hActCard : ((spec.A_cur j).card : ℝ) ≤ ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card fun c hc => (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hj hc).1)
            have hB2j := mul_le_mul_of_nonneg_right
              (le_trans hB2 (mul_le_mul_of_nonneg_left hEMono (by have := p.c0_pos.le; have := (egloCQ_pos p q (n := n) (by omega)).le; positivity)))
              (mul_nonneg (egloScaleB_pos n m).le hqCurPos.le)
            calc ∑ c₂ ∈ spec.A_cur j, _
                ≤ ((spec.A_cur j).card : ℝ) * (((160000 : ℝ) / Q_min) * (2 * egloScaleB n m * qSl_cur)) := by
                  rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hPerC2
              _ ≤ ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (((160000 : ℝ) / Q_min) * (2 * egloScaleB n m * qSl_cur)) :=
                  mul_le_mul_of_nonneg_right hActCard (by have := (egloScaleB_pos n m).le; positivity)
              _ = (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * ((160000 : ℝ) / Q_min) * 2) * (egloScaleB n m * qSl_cur) := by ring
              _ ≤ _ := by dsimp only [Q_min, c_qRef_eff] at hB2j ⊢; exact le_trans hB2j (le_of_eq (by ring))
          -- Term 3 (`osc2_macro_err`): `≤ (1/32) * p.c0 * ...` via `hOsc2N`!
          have hT3 : (∑ σ₃ : Band1StateSig p.R0, ∑ c₂ ∈ spec.A_cur j,
                let Q2 := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                let N2 := ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                (spec.pCell j c₂ / Q2) *
                  ∑ K₁ : FixedMacroKey,
                    (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                        certStageMass (certStageOfStep n) n j K₁ / (n : ℝ)) *
                      |∑ ij : Fin m × Fin m,
                        (egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B.1 -
                         egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B.1 / N2) *
                          egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| *
                      (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur)) ≤
              (1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
            have hPerS : ∀ σ₃ : Band1StateSig p.R0,
                (∑ c₂ ∈ spec.A_cur j,
                  let Q2 := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                  let N2 := ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                  (spec.pCell j c₂ / Q2) *
                    ∑ K₁ : FixedMacroKey,
                      (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                          certStageMass (certStageOfStep n) n j K₁ / (n : ℝ)) *
                        |∑ ij : Fin m × Fin m,
                          (egloT2Macro hn p.R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B.1 -
                           egloBTripMacro hn p.R0 M_dir RB2 hm K₁ c₂ B.1 / N2) *
                            egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| *
                        (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur)) ≤
                ε_osc * (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * (egloCQ p q n / c_beta) *
                  (egloEClock p n j) ^ ((6 : ℝ) / 5) * (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur) := fun σ₃ => by
              have hSigNN : 0 ≤ band1SigProbStep M_dir n j B.1.cell σ₃ := by
                unfold band1SigProbStep band1SigProbStepGen
                refine Finset.prod_nonneg fun d _ => ?_
                cases σ₃ d
                · simp only [Bool.false_eq_true, ↓reduceIte]; unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
                · simp only [↓reduceIte]; unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
              exact hOsc2N n hnOsc2 hn jF hj.le st B.1 (ε_area := C_area / (n : ℝ))
                (C_Q_tot := egloCQ p q n / c_beta) (q3 := band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur)
                (div_nonneg hCarea hnPos.le) hCareaDivHalf (div_nonneg (egloCQ_pos p q (n := n) (by omega)).le hcBetaPos.le)
                (mul_nonneg hSigNN hqCurPos.le) hAreaHalf
                (fun c₂ hc₂ => by have h := hOpenLoAll (Fin.last j) c₂ hc₂; rwa [hPtJ] at h)
                (fun c₂ hc₂ ij => by have h := hDQAll (Fin.last j) c₂ hc₂ ij; rwa [hPtJ] at h)
            calc ∑ σ₃ : Band1StateSig p.R0, _
                ≤ ∑ σ₃ : Band1StateSig p.R0,
                    (ε_osc * (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * (egloCQ p q n / c_beta) *
                      (egloEClock p n j) ^ ((6 : ℝ) / 5) * qSl_cur) * band1SigProbStep M_dir n j B.1.cell σ₃ :=
                  Finset.sum_le_sum fun σ₃ _ => le_trans (hPerS σ₃) (le_of_eq (by ring))
              _ = (ε_osc * (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * (egloCQ p q n / c_beta) *
                    (egloEClock p n j) ^ ((6 : ℝ) / 5) * qSl_cur) *
                    (∑ σ₃ : Band1StateSig p.R0, band1SigProbStep M_dir n j B.1.cell σ₃) := (Finset.mul_sum _ _ _).symm
              _ ≤ (ε_osc * (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * (egloCQ p q n / c_beta) *
                    (egloEClock p n j) ^ ((6 : ℝ) / 5) * qSl_cur) * 1 :=
                  mul_le_mul_of_nonneg_left hSumSig1 (by have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; have := (egloScaleB_pos n m).le; positivity)
              _ = (1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                    (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
                  dsimp only [ε_osc]; field_simp [hcBetaPos.ne'] <;> ring
          -- Term 4 (`quad_clean_err`): `≤ (1/32) * p.c0 * ...` via `hB3`!
          have hT4 : (∑ σ₃ : Band1StateSig p.R0, ∑ c₂ ∈ spec.A_cur j,
                let Q2 := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                let N2 := ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩
                (spec.pCell j c₂ / N2) * (|DQC2| / Q2) *
                  (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                    ((unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                        certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                      egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B.1) / (A.card : ℝ)) *
                  |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st B.1 σ₃|) ≤
              (1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
            have hSumDQ3 : (∑ σ₃ : Band1StateSig p.R0,
                  |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st B.1 σ₃|) ≤
                qSl_cur * (egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) := by
              have h := eglo_not_egloQ_micro_le p hn M_dir RB2 jF (pathPrefix ω jF) hNotQJ
                B.1.cell (liveMicroCellIdx_cell_mem B) B.isLive hjEx B.1.ix B.1.iy
              dsimp only at h; rwa [hPtJ] at h
            have hEPowHi : (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) := by
              calc (egloEClock p n j) ^ ((6 : ℝ) / 5)
                  ≤ ((n : ℝ) ^ (-(p.eta1 / 8))) ^ ((6 : ℝ) / 5) :=
                    Real.rpow_le_rpow (egloEClock_pos p n j).le (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by norm_num)
                _ = (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) := by rw [← Real.rpow_mul hnPos.le]; congr 1; ring
            have hCoeffC2 : (∑ c₂ ∈ spec.A_cur j,
                  let Q2 := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                  let N2 := ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                  let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩
                  (spec.pCell j c₂ / N2) * (|DQC2| / Q2) *
                    (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                      ((unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                          certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                        egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B.1) / (A.card : ℝ))) ≤
                (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := by
              have hPerC2 : ∀ c₂ ∈ spec.A_cur j,
                  let Q2 := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                  let N2 := ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                  let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩
                  (spec.pCell j c₂ / N2) * (|DQC2| / Q2) *
                    (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                      ((unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                          certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                        egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B.1) / (A.card : ℝ)) ≤
                  (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (640000 : ℝ) * (320000 : ℝ) * 24) *
                    (6 * (egloCQ p q n / c_beta) * ((n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1))) * (Real.log (n : ℝ) / (n : ℝ)) := by
                intro c₂ hc₂ Q2 N2 DQC2
                have hc2Prop := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hj hc₂
                have hLo2 := hOpenLoAll (Fin.last j) c₂ hc₂; rw [hPtJ] at hLo2
                have hQ2Pos : 0 < Q2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hLo2.2)
                have hC2Ne : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 :=
                  fun h0 => hLo2.2 (by simp [Finset.card_eq_zero.mp h0])
                have hN2Pos : 0 < N2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
                have hp2N2 : spec.pCell j c₂ / N2 ≤ 640000 / ((n : ℝ) ^ 2) := by
                  have hPC : spec.pCell j c₂ =
                      unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂ *
                        polyArea p.R0 M_dir c₂ :=
                    unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n j) hc₂
                  have hU := stage_cell_velocity_le (certStageOfStep n j) c₂
                  have hAr := (abs_le.mp (hAreaHalf c₂ hc2Prop.1 hC2Ne).2).2
                  have hAD : polyArea p.R0 M_dir c₂ / N2 ≤ 2 / ((n : ℝ) ^ 2) := by
                    rw [div_le_div_iff₀ hN2Pos (sq_pos_of_pos hnPos)]
                    have hUp : polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) / N2 ≤ 2 := by linarith only [hAr, hCareaDivHalf]
                    have := (div_le_iff₀ hN2Pos).mp hUp; linarith only [this]
                  rw [hPC, mul_div_assoc]
                  calc _ ≤ 160000 * (2 / ((n : ℝ) ^ 2)) :=
                        mul_le_mul hU hAD (div_nonneg (hAreaHalf c₂ hc2Prop.1 hC2Ne).1.le hN2Pos.le) (by norm_num)
                    _ ≤ 640000 / ((n : ℝ) ^ 2) := by
                        have hSq0 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
                        linarith only [hSq0, show 160000 * (2 / (n : ℝ) ^ 2) = 320000 * (1 / (n : ℝ) ^ 2) by ring,
                          show 640000 / (n : ℝ) ^ 2 = 640000 * (1 / (n : ℝ) ^ 2) by ring]
                have hDQC2Q2 : |DQC2| / Q2 ≤ 6 * (egloCQ p q n / c_beta) * ((n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1)) := by
                  let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
                    (microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty
                  have hSubSum : DQC2 = ∑ ij ∈ nonEmptySq, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩ := by
                    dsimp only [DQC2]; rw [← Finset.sum_subset (Finset.subset_univ nonEmptySq)]
                    intro ij _ hNot
                    have hEmp : microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ = ∅ := by
                      rw [← Finset.not_nonempty_iff_eq_empty]
                      exact fun hNE => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNE⟩)
                    unfold egloDeltaQTot egloDeltaQ egloQOpen stateLabeledOpenSet
                    simp [hEmp]
                  let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂
                  have hqHat2Pos : 0 < qHat2 := mul_pos (Finset.prod_pos fun _ _ => betaTotOf_band1ParamOfLoad_pos _) (Real.exp_pos _)
                  have hAbsDQC2 : |DQC2| ≤ 3 * N2 * (egloCQ p q n / c_beta) * qHat2 * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
                    rw [hSubSum]
                    have h1 : |∑ ij ∈ nonEmptySq, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| ≤
                        (nonEmptySq.card : ℝ) *
                          ((egloCQ p q n / c_beta) * egloScaleB n m * qHat2 * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := by
                      calc |∑ ij ∈ nonEmptySq, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩|
                          ≤ ∑ ij ∈ nonEmptySq, |egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| :=
                            Finset.abs_sum_le_sum_abs _ _
                        _ ≤ ∑ _ij ∈ nonEmptySq, ((egloCQ p q n / c_beta) * egloScaleB n m * qHat2 * (egloEClock p n j) ^ ((6 : ℝ) / 5)) :=
                            Finset.sum_le_sum fun ij _ => by
                              have h := hDQAll (Fin.last j) c₂ hc₂ ij
                              rw [hPtJ, Fin.val_last] at h
                              exact h
                        _ = (nonEmptySq.card : ℝ) *
                              ((egloCQ p q n / c_beta) * egloScaleB n m * qHat2 * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := by
                            rw [Finset.sum_const, nsmul_eq_mul]
                    have hSc : (nonEmptySq.card : ℝ) * egloScaleB n m ≤ 3 * N2 := by
                      have hSc0 := hScaleSumN c₂ hc2Prop.1 hc2Prop.2.1
                      have hCardEq : nonEmptySq.card =
                          ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
                            (microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty).card := by
                        congr 1
                      simpa only [← hCardEq] using hSc0
                    have hM := mul_le_mul_of_nonneg_right hSc
                      (show 0 ≤ (egloCQ p q n / c_beta) * qHat2 * (egloEClock p n j) ^ ((6 : ℝ) / 5) by
                        have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; positivity)
                    calc _ ≤ (nonEmptySq.card : ℝ) * ((egloCQ p q n / c_beta) * egloScaleB n m * qHat2 * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := h1
                      _ = ((nonEmptySq.card : ℝ) * egloScaleB n m) * ((egloCQ p q n / c_beta) * qHat2 * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := by ring
                      _ ≤ (3 * N2) * ((egloCQ p q n / c_beta) * qHat2 * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := hM
                      _ = 3 * N2 * (egloCQ p q n / c_beta) * qHat2 * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by ring
                  rw [div_le_iff₀ hQ2Pos]
                  have hStep2 := mul_le_mul_of_nonneg_left hLo2.1
                    (show 0 ≤ 6 * (egloCQ p q n / c_beta) * (egloEClock p n j) ^ ((6 : ℝ) / 5) by
                      have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; positivity)
                  have hStep3 := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hEPowHi (show 0 ≤ 6 * (egloCQ p q n / c_beta) by have := (egloCQ_pos p q (n := n) (by omega)).le; positivity))
                    hQ2Pos.le
                  exact le_trans (le_trans hAbsDQC2 (le_of_eq (by dsimp only [N2, qHat2]; rw [Fin.val_last]; ring))) (le_trans hStep2 hStep3)
                have hInnerC1 : (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                      ((unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                          certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                        egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B.1) / (A.card : ℝ)) ≤
                    ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (320000 : ℝ) * (24 * (n : ℝ) * Real.log (n : ℝ)) := by
                  have hEach : ∀ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                      ((unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                          certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                        egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B.1) / (A.card : ℝ) ≤
                      (320000 : ℝ) * (24 * (n : ℝ) * Real.log (n : ℝ)) := fun c₁ _ => by
                    have hRho : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                        certStageMass (certStageOfStep n) n j c₁ ≤ 320000 :=
                      unifiedStepCellDensity_le hn hj.le c₁
                    have hT3Eq : egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B.1 / (A.card : ℝ) =
                        egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B.1 := by
                      unfold egloT3; rw [if_neg (Nat.cast_ne_zero.mpr hA0)]
                    have hT3Le := egloT3_le_24_sq_log hn3 hRB2Pos hm (M_dir := M_dir) c₁ c₂ B.1
                    rw [mul_div_assoc, hT3Eq]
                    calc _ ≤ (320000 / (n : ℝ)) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) :=
                          mul_le_mul (div_le_div_of_nonneg_right hRho hnPos.le) hT3Le (egloT3_nonneg hn p.R0 M_dir RB2 hm c₁ c₂ B.1) (by positivity)
                      _ = (320000 : ℝ) * (24 * (n : ℝ) * Real.log (n : ℝ)) := by field_simp [hnPos.ne'] <;> ring
                  calc _ ≤ ∑ _c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ((320000 : ℝ) * (24 * (n : ℝ) * Real.log (n : ℝ))) :=
                        Finset.sum_le_sum hEach
                    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
                calc _ ≤ (640000 / ((n : ℝ) ^ 2)) * (6 * (egloCQ p q n / c_beta) * ((n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1))) *
                      (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (320000 : ℝ) * (24 * (n : ℝ) * Real.log (n : ℝ))) :=
                      mul_le_mul (mul_le_mul hp2N2 hDQC2Q2 (by positivity) (by positivity)) hInnerC1
                        (Finset.sum_nonneg fun _ _ => div_nonneg (mul_nonneg (div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ _ _ _) hnPos.le) (egloBTrip_nonneg hn p.R0 M_dir RB2 hm _ _ _)) (Nat.cast_nonneg _))
                        (by have := (egloCQ_pos p q (n := n) (by omega)).le; positivity)
                  _ = _ := by field_simp [hnPos.ne'] <;> ring
              have hActCard : ((spec.A_cur j).card : ℝ) ≤ ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card fun c hc => (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hj hc).1)
              have hB3M := mul_le_mul_of_nonneg_right hB3 (div_nonneg hLogPos.le hnPos.le)
              calc ∑ c₂ ∈ spec.A_cur j, _
                  ≤ ((spec.A_cur j).card : ℝ) *
                      ((((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (640000 : ℝ) * (320000 : ℝ) * 24) *
                        (6 * (egloCQ p q n / c_beta) * ((n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1))) * (Real.log (n : ℝ) / (n : ℝ))) := by
                    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hPerC2
                _ ≤ ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) *
                      ((((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (640000 : ℝ) * (320000 : ℝ) * 24) *
                        (6 * (egloCQ p q n / c_beta) * ((n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1))) * (Real.log (n : ℝ) / (n : ℝ))) :=
                    mul_le_mul_of_nonneg_right hActCard (by have := (egloCQ_pos p q (n := n) (by omega)).le; positivity)
                _ = (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 2 * (640000 : ℝ) * (320000 : ℝ) * 24) *
                      (6 * (egloCQ p q n / c_beta) * ((n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1))) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
                _ ≤ (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := hB3M
            have hFact : (∑ σ₃ : Band1StateSig p.R0, ∑ c₂ ∈ spec.A_cur j,
                  let Q2 := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                  let N2 := ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                  let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩
                  (spec.pCell j c₂ / N2) * (|DQC2| / Q2) *
                    (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                      ((unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                          certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                        egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B.1) / (A.card : ℝ)) *
                    |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st B.1 σ₃|) =
                (∑ c₂ ∈ spec.A_cur j,
                  let Q2 := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                  let N2 := ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                  let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩
                  (spec.pCell j c₂ / N2) * (|DQC2| / Q2) *
                    (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                      ((unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                          certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                        egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B.1) / (A.card : ℝ))) *
                (∑ σ₃ : Band1StateSig p.R0, |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st B.1 σ₃|) := by
              rw [Finset.sum_mul]
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            rw [hFact]
            calc _ ≤ ((1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ))) *
                  (qSl_cur * (egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m)) :=
                  mul_le_mul hCoeffC2 hSumDQ3 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by have := p.c0_pos.le; positivity)
              _ = _ := by ring
          -- Term 5 (`rho_clean_err`): `≤ (1/32) * p.c0 * ...` via `eglo_rho_clean_err_le` + `hB4a` + `hB4b`!
          have hT5 : (∑ σ₃ : Band1StateSig p.R0, ∑ c₂ ∈ spec.A_cur j,
                (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                  (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                    |egloWhRho hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) c₁ c₂ B.1 -
                      (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                          certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                        egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B.1|) *
                  concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ *
                  (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur)) ≤
              (1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
            have hPerS : ∀ σ₃ : Band1StateSig p.R0,
                (∑ c₂ ∈ spec.A_cur j,
                  (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                    (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                      |egloWhRho hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) c₁ c₂ B.1 -
                        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                            certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                          egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B.1|) *
                    concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ *
                    (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur)) ≤
                ((1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                  (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur) *
                  band1SigProbStep M_dir n j B.1.cell σ₃ := fun σ₃ => by
              have hRho := eglo_rho_clean_err_le p hn3 M_dir RB2 hM hRB2Pos p.C0 p.uMax p.eta1 jF hj.le
                (pathPrefix ω jF) (paperRefinedCellOfPt_mem_finset hn p.R0 M_dir)
                (div_nonneg hCarea hnPos.le) hCareaDivHalf (div_nonneg (egloCQ_pos p q (n := n) (by omega)).le hcBetaPos.le)
                hAreaHalf hOpenLoAll hScaleRatio hScaleSumN
                (fun t c₁ hc₁ ij => hDQAll ⟨t.1, Nat.lt_succ_of_lt t.2⟩ c₁ hc₁ ij) B.1 σ₃
              dsimp only at hRho; rw [hPtJ] at hRho
              have hSigNN : 0 ≤ band1SigProbStep M_dir n j B.1.cell σ₃ := by
                unfold band1SigProbStep band1SigProbStepGen
                refine Finset.prod_nonneg fun d _ => ?_
                cases σ₃ d
                · simp only [Bool.false_eq_true, ↓reduceIte]; unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
                · simp only [↓reduceIte]; unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
              have hP1 := mul_le_mul_of_nonneg_right
                (le_trans hB4a (mul_le_mul_of_nonneg_left hEMono (by have := p.c0_pos.le; have := (egloCQ_pos p q (n := n) (by omega)).le; positivity)))
                (mul_nonneg (div_nonneg hLogPos.le hnPos.le) (egloScaleB_pos n m).le)
              have hP2 := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hB4b (show 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) by
                  have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; positivity))
                (egloScaleB_pos n m).le
              have hBrack :
                  (C_area / (n : ℝ)) * (4 * certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m +
                  ((egloCQ p q n / c_beta) * (egloEClock p n j) ^ ((6 : ℝ) / 5) / (((6 : ℝ) / 5) * p.c0)) *
                    ((640000 : ℝ) * (640000 : ℝ) * 5 * 12 * ((1 + Real.log (n : ℝ)) / (Real.log (n : ℝ) * (n : ℝ))) * egloScaleB n m +
                     ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) *
                       ((35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1) : ℕ) : ℝ) *
                       (m : ℝ) * (640000 : ℝ) * (640000 : ℝ) *
                       ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
                         (((n : ℝ) ^ 3) * Real.log (n : ℝ))) * egloScaleB n m) ≤
                  (1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                    (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
                have hEq2 : ((egloCQ p q n / c_beta) * (egloEClock p n j) ^ ((6 : ℝ) / 5) / (((6 : ℝ) / 5) * p.c0)) *
                      ((640000 : ℝ) * (640000 : ℝ) * 5 * 12 * ((1 + Real.log (n : ℝ)) / (Real.log (n : ℝ) * (n : ℝ))) * egloScaleB n m +
                       ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) *
                         ((35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1) : ℕ) : ℝ) *
                         (m : ℝ) * (640000 : ℝ) * (640000 : ℝ) *
                         ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
                           (((n : ℝ) ^ 3) * Real.log (n : ℝ))) * egloScaleB n m) =
                    (egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5)) *
                      (((1 / c_beta) / ((6 / 5 : ℝ) * p.c0)) *
                        ((640000 : ℝ) * (640000 : ℝ) * 5 * 12 * ((1 + Real.log (n : ℝ)) / (Real.log (n : ℝ) * (n : ℝ))) +
                         ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) *
                           ((35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1) : ℕ) : ℝ) *
                           (m : ℝ) * (640000 : ℝ) * (640000 : ℝ) *
                           ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
                             (((n : ℝ) ^ 3) * Real.log (n : ℝ))))) * egloScaleB n m := by ring
                rw [hEq2]
                have hP1' : (C_area / (n : ℝ)) * (4 * certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m ≤
                    (1 / 64 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                      (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
                  calc _ = (C_area / (n : ℝ)) * (4 * certAlphaDiscDerivMax) * ((Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m) := by ring
                    _ ≤ _ := hP1
                    _ = _ := by ring
                have hP2' : (egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5)) *
                      (((1 / c_beta) / ((6 / 5 : ℝ) * p.c0)) *
                        ((640000 : ℝ) * (640000 : ℝ) * 5 * 12 * ((1 + Real.log (n : ℝ)) / (Real.log (n : ℝ) * (n : ℝ))) +
                         ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) *
                           ((35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1) : ℕ) : ℝ) *
                           (m : ℝ) * (640000 : ℝ) * (640000 : ℝ) *
                           ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
                             (((n : ℝ) ^ 3) * Real.log (n : ℝ))))) * egloScaleB n m ≤
                    (1 / 64 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                      (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m :=
                  le_trans hP2 (le_of_eq (by ring))
                linarith only [hP1', hP2']
              calc _ ≤ _ := hRho
                _ ≤ ((1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                      (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) *
                      (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur) :=
                    mul_le_mul_of_nonneg_right hBrack (mul_nonneg hSigNN hqCurPos.le)
                _ = _ := by ring
            calc ∑ σ₃ : Band1StateSig p.R0, _
                ≤ ∑ σ₃ : Band1StateSig p.R0,
                    ((1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                      (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur) *
                      band1SigProbStep M_dir n j B.1.cell σ₃ := Finset.sum_le_sum fun σ₃ _ => hPerS σ₃
              _ = ((1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                    (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur) *
                    (∑ σ₃ : Band1StateSig p.R0, band1SigProbStep M_dir n j B.1.cell σ₃) := (Finset.mul_sum _ _ _).symm
              _ ≤ _ := mul_le_of_le_one_right
                  (by have := p.c0_pos.le; have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; have := (egloScaleB_pos n m).le; positivity)
                  hSumSig1
          -- Terms 6 & 7 (`area_err` + `alphaOsc_err`): `≤ (1/32 + 1/32) = (1/16)`!
          have hT6 : (∑ σ₃ : Band1StateSig p.R0,
                (C_area / (n : ℝ)) * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) *
                  egloQOpen hn p.R0 M_dir hm st B.1 σ₃) ≤
              (1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
            have hCardTot : (∑ σ₃ : Band1StateSig p.R0, egloQOpen hn p.R0 M_dir hm st B.1 σ₃) =
                ((st.openSet ∩ A).card : ℝ) := by
              unfold egloQOpen; exact_mod_cast (sum_card_stateLabeledOpenSet st A)
            have hOB : ((st.openSet ∩ A).card : ℝ) ≤ 2 * egloScaleB n m * qSl_cur :=
              (div_le_iff₀ hqCurPos).mp hOpenCur |> fun h => by linarith only [h]
            have hB4aj := le_trans hB4a (mul_le_mul_of_nonneg_left hEMono
              (by have := p.c0_pos.le; have := (egloCQ_pos p q (n := n) (by omega)).le; positivity))
            have hFac : 0 ≤ (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * qSl_cur := by
              have := (egloScaleB_pos n m).le; positivity
            calc (∑ σ₃ : Band1StateSig p.R0,
                    (C_area / (n : ℝ)) * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) *
                      egloQOpen hn p.R0 M_dir hm st B.1 σ₃)
                = ((C_area / (n : ℝ)) * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))) *
                    (∑ σ₃ : Band1StateSig p.R0, egloQOpen hn p.R0 M_dir hm st B.1 σ₃) := (Finset.mul_sum _ _ _).symm
              _ = ((C_area / (n : ℝ)) * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))) *
                    ((st.openSet ∩ A).card : ℝ) := by rw [hCardTot]
              _ ≤ ((C_area / (n : ℝ)) * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))) *
                    (2 * egloScaleB n m * qSl_cur) :=
                  mul_le_mul_of_nonneg_left hOB (by unfold certAlphaDiscDerivMax; positivity)
              _ = (1 / 2 : ℝ) * ((C_area / (n : ℝ)) * (4 * certAlphaDiscDerivMax)) *
                    ((Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * qSl_cur) := by ring
              _ ≤ (1 / 2 : ℝ) * ((1 / 64 : ℝ) * p.c0 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5)) *
                    ((Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * qSl_cur) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB4aj (by norm_num)) hFac
              _ ≤ (1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                    (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
                  have hNN : 0 ≤ p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                      (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
                    have := p.c0_pos.le; have := (egloCQ_pos p q (n := n) (by omega)).le
                    have := (egloEClock_pos p n j).le; have := (egloScaleB_pos n m).le; positivity
                  linarith only [hNN, show (1 / 2 : ℝ) * ((1 / 64 : ℝ) * p.c0 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5)) *
                      ((Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * qSl_cur) =
                    (1 / 128 : ℝ) * (p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                      (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur) by ring,
                    show (1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                      (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur =
                    (1 / 32 : ℝ) * (p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                      (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur) by ring]
          have hT7 : (∑ σ₃ : Band1StateSig p.R0,
                osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) * egloQOpen hn p.R0 M_dir hm st B.1 σ₃) ≤
              (1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
            have hCardTot : (∑ σ₃ : Band1StateSig p.R0, egloQOpen hn p.R0 M_dir hm st B.1 σ₃) =
                ((st.openSet ∩ A).card : ℝ) := by
              unfold egloQOpen; exact_mod_cast (sum_card_stateLabeledOpenSet st A)
            have hOB : ((st.openSet ∩ A).card : ℝ) ≤ 2 * egloScaleB n m * qSl_cur :=
              (div_le_iff₀ hqCurPos).mp hOpenCur |> fun h => by linarith only [h]
            have hB6bj := le_trans hB6b (mul_le_mul_of_nonneg_left hEMono (by have := p.c0_pos.le; have := (egloCQ_pos p q (n := n) (by omega)).le; positivity))
            calc (∑ σ₃ : Band1StateSig p.R0, osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) * egloQOpen hn p.R0 M_dir hm st B.1 σ₃)
                = (osc_alpha * (Real.log (n : ℝ) / (n : ℝ))) *
                    (∑ σ₃ : Band1StateSig p.R0, egloQOpen hn p.R0 M_dir hm st B.1 σ₃) := (Finset.mul_sum _ _ _).symm
              _ = (osc_alpha * (Real.log (n : ℝ) / (n : ℝ))) * ((st.openSet ∩ A).card : ℝ) := by rw [hCardTot]
              _ ≤ (osc_alpha * (Real.log (n : ℝ) / (n : ℝ))) * (2 * egloScaleB n m * qSl_cur) :=
                  mul_le_mul_of_nonneg_left hOB (by positivity)
              _ = (2 * osc_alpha) * ((Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * qSl_cur) := by ring
              _ ≤ ((1 / 32 : ℝ) * p.c0 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5)) *
                    ((Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * qSl_cur) :=
                  mul_le_mul_of_nonneg_right hB6bj (by have := (egloScaleB_pos n m).le; positivity)
              _ = _ := by ring
          have hSumAll := Finset.sum_le_sum fun σ₃ (_ : σ₃ ∈ Finset.univ) => hPerSig σ₃
          simp only [Finset.sum_add_distrib] at hSumAll
          exact le_trans hSumAll
            (le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4) hT5) hT6) hT7)
              (le_of_eq (by ring)))
        -- Divide by `qSl_next` using `qSl_cur / qSl_next ≤ 2` (`7 / 32 * 2 = 7 / 16`!):
        have hDiv := mul_le_mul_of_nonneg_left hDecompSum (one_div_nonneg.mpr hqNextPos.le)
        calc (1 / qSl_next) * _
            ≤ (1 / qSl_next) * ((7 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur) := hDiv
          _ = (qSl_cur / qSl_next) * ((7 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) := by ring
          _ ≤ 2 * ((7 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) :=
              mul_le_mul_of_nonneg_right hStepB.2
                (by have := p.c0_pos.le; have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; have := (egloScaleB_pos n m).le; positivity)
          _ = (7 / 16 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m := by ring)
  -- Convert `Fintype.card (LiveMicroCellIdx p.R0 M_dir m) ≤ K_ref * n²` and `N * 2 * exp(-(ln n)²) ≤ 4 n exp(-(ln n)²)`:
  refine le_trans hMain ?_
  have hCardLive : (Fintype.card (LiveMicroCellIdx p.R0 M_dir m) : ℝ) ≤
      ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * ((n : ℝ) ^ 2) := by
    have hInj : Function.Injective (fun B : LiveMicroCellIdx p.R0 M_dir m =>
        ((⟨B.1.cell, liveMicroCellIdx_cell_mem B⟩ : { c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir }), B.1.ix, B.1.iy)) := by
      intro B₁ B₂ hEq
      have h1 := congrArg (fun x => x.1.1) hEq
      have h2 := congrArg (fun x => x.2.1) hEq
      have h3 := congrArg (fun x => x.2.2) hEq
      cases B₁ with | mk m1 _ =>
      cases B₂ with | mk m2 _ =>
      cases m1; cases m2; dsimp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl
    have hC := Fintype.card_le_of_injective _ hInj
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hC
    have hNat : Fintype.card (LiveMicroCellIdx p.R0 M_dir m) ≤ (paperRefinedCellFinset p.R0 M_dir).card * n ^ 2 := by
      calc Fintype.card (LiveMicroCellIdx p.R0 M_dir m)
          = (liveMicroCellFinset p.R0 M_dir m).card := Fintype.card_coe _
        _ ≤ (paperRefinedCellFinset p.R0 M_dir).card * (m * m) := hC
        _ ≤ (paperRefinedCellFinset p.R0 M_dir).card * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hMLeN hMLeN)
        _ = (paperRefinedCellFinset p.R0 M_dir).card * n ^ 2 := by ring
    exact_mod_cast hNat
  unfold egloQTailBound
  refine add_le_add ?_ ?_
  · calc 2 * (Fintype.card (LiveMicroCellIdx p.R0 M_dir m) : ℝ) *
          (Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F)
        = (2 * (Fintype.card (LiveMicroCellIdx p.R0 M_dir m) : ℝ)) *
            ((Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F)) := by ring
      _ ≤ (2 * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * ((n : ℝ) ^ 2))) *
            ((Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCardLive (by norm_num : (0 : ℝ) ≤ 2))
            (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Band1StateSig p.R0))) (Real.exp_pos (-R_F)).le)
      _ = _ := by dsimp only [R_F]; ring
  · dsimp only [L_ch]
    have hNp : (N : ℝ) * (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2))) ≤ 4 * (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
      have h1 := mul_le_mul_of_nonneg_right hNLe2n (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_pos (-((Real.log (n : ℝ)) ^ 2))).le)
      exact le_trans h1 (le_of_eq (by ring))
    have hM := mul_le_mul (mul_le_mul_of_nonneg_right hCardLive (Nat.cast_nonneg (α := ℝ) (Fintype.card (Band1StateSig p.R0))))
      hNp (by positivity) (by positivity)
    exact le_trans hM (le_of_eq (by ring))


/-! ### 4. Character Energy Interface & Complete `ruleGloEgloQHat` First-Failure Tail -/

/-- Exact monotonicity of `certStageOfStep n`: stage index never decreases with step count `k`. -/
lemma certStageOfStep_mono (n : ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    (certStageOfStep n j₁).1 ≤ (certStageOfStep n j₂).1 := by
  unfold certStageOfStep
  by_cases h2 : j₂ * certMassDen < unifiedCumMassNumNat 10594 * n
  · have h1 : j₁ * certMassDen < unifiedCumMassNumNat 10594 * n :=
      lt_of_le_of_lt (Nat.mul_le_mul_right certMassDen h) h2
    simp only [h1, h2, ↓reduceDIte]
    set hEx1 : ∃ j : ℕ, j₁ * certMassDen < unifiedCumMassNumNat j * n := ⟨10594, h1⟩
    set hEx2 : ∃ j : ℕ, j₂ * certMassDen < unifiedCumMassNumNat j * n := ⟨10594, h2⟩
    set jMin1 := Nat.find hEx1
    set jMin2 := Nat.find hEx2
    have hj1Le : jMin1 ≤ 10594 := Nat.find_min' hEx1 h1
    have hj2Le : jMin2 ≤ 10594 := Nat.find_min' hEx2 h2
    have hj1Pos : 0 < jMin1 := by
      by_contra h0
      have hEq0 : jMin1 = 0 := by omega
      have hSpec := Nat.find_spec hEx1
      change j₁ * certMassDen < unifiedCumMassNumNat jMin1 * n at hSpec
      rw [hEq0] at hSpec
      have hz : unifiedCumMassNumNat 0 = 0 := rfl
      rw [hz, zero_mul] at hSpec
      omega
    have hj2Pos : 0 < jMin2 := by
      by_contra h0
      have hEq0 : jMin2 = 0 := by omega
      have hSpec := Nat.find_spec hEx2
      change j₂ * certMassDen < unifiedCumMassNumNat jMin2 * n at hSpec
      rw [hEq0] at hSpec
      have hz : unifiedCumMassNumNat 0 = 0 := rfl
      rw [hz, zero_mul] at hSpec
      omega
    have hj12 : jMin1 ≤ jMin2 := by
      apply Nat.find_min' hEx1
      exact lt_of_le_of_lt (Nat.mul_le_mul_right certMassDen h) (Nat.find_spec hEx2)
    have hc1 : 0 < jMin1 ∧ jMin1 ≤ 10594 := ⟨hj1Pos, hj1Le⟩
    have hc2 : 0 < jMin2 ∧ jMin2 ≤ 10594 := ⟨hj2Pos, hj2Le⟩
    change (if hj : 0 < jMin1 ∧ jMin1 ≤ 10594 then (⟨jMin1 - 1, by omega⟩ : Fin 10594) else ⟨10593, by omega⟩).1 ≤
      (if hj : 0 < jMin2 ∧ jMin2 ≤ 10594 then (⟨jMin2 - 1, by omega⟩ : Fin 10594) else ⟨10593, by omega⟩).1
    rw [dif_pos hc1, dif_pos hc2]
    dsimp only; omega
  · simp only [h2, ↓reduceDIte]
    split_ifs <;> omega

/-- **EXACT TELESCOPING EXTRACTION OF `charEnergyStage` FROM `¬ ruleStkCharActual`**:
    Since `charEnergyRetireRule (a, isIm, certStageOfStep n k)` NEVER fires for any step `m ≤ k`
    (by `certStageOfStep_mono`), the retired-frozen process `charEnergyBarrierProc` telescopes
    identically from `0` to `k`, yielding `charEnergyStage k ≤ PhiSq_ref k + lam_ch` whenever
    `charEnergyStage 0 ≤ PhiSq_ref 0`! -/
theorem charEnergyStage_le_of_not_ruleStkCharActual
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (PhiSq_ref : CharEnergyIdx D₀ → ℕ → ℝ) (lam_ch : ℝ)
    (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hInit : pref 0 = initFullState n (PaperBand1LineIdx n R0))
    (hNotChar : ¬ ruleStkCharActual hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref lam_ch k pref)
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (hInitEnergy :
      charEnergyStage hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0
        (initFullState n (PaperBand1LineIdx n R0)) (a, isIm, certStageOfStep n k.1) ≤
      PhiSq_ref (a, isIm, certStageOfStep n k.1) 0) :
    charEnergyStage hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k.1
      (pref (Fin.last k.1)) (a, isIm, certStageOfStep n k.1) ≤
      PhiSq_ref (a, isIm, certStageOfStep n k.1) k.1 + lam_ch := by
  let idx : CharEnergyIdx D₀ := (a, isIm, certStageOfStep n k.1)
  have hLt : charEnergyBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref idx k pref < lam_ch := by
    by_contra hGe; push Not at hGe
    exact hNotChar ⟨idx, hGe⟩
  let g : ℕ → ℝ := fun t =>
    if ht : t ≤ k.1 then
      charEnergyStage hn R0 M_dir RB2 D₀ hm C0 uMax eta1 t
        (pref ⟨t, Nat.lt_succ_of_le ht⟩) idx - PhiSq_ref idx t
    else 0
  have hTele : charEnergyBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref idx k pref =
      g k.1 - g 0 := by
    unfold charEnergyBarrierProc retiredFrozenPrefProc
    have hEach : ∀ i : Fin k.1,
        (if 0 ≤ i.1 ∧ ¬ ∃ m' : Fin (i.1 + 2),
            charEnergyRetireRule (n := n) (N := N) (R0 := R0) idx
              ⟨m'.1, by have := m'.2; have := i.2; have := k.2; omega⟩
              (restrictPref pref (m := m'.1) (by have := m'.2; have := i.2; omega)) then
          (charEnergyStage hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (i.1 + 1)
              (restrictPref pref (m := i.1 + 1) i.2 (Fin.last (i.1 + 1))) idx -
            PhiSq_ref idx (i.1 + 1)) -
          (charEnergyStage hn R0 M_dir RB2 D₀ hm C0 uMax eta1 i.1
              (restrictPref pref (m := i.1) i.2.le (Fin.last i.1)) idx -
            PhiSq_ref idx i.1)
        else 0) = g (i.1 + 1) - g i.1 := by
      intro i
      have hNotRet : ¬ ∃ m' : Fin (i.1 + 2),
          charEnergyRetireRule (n := n) (N := N) (R0 := R0) idx
            ⟨m'.1, by have := m'.2; have := i.2; have := k.2; omega⟩
            (restrictPref pref (m := m'.1) (by have := m'.2; have := i.2; omega)) := by
        rintro ⟨m', hm'⟩
        unfold charEnergyRetireRule at hm'
        have hmLe : m'.1 ≤ k.1 := by have := m'.2; have := i.2; omega
        have hMono := certStageOfStep_mono n hmLe
        dsimp only [idx] at hm'
        omega
      have hCond : 0 ≤ i.1 ∧ ¬ ∃ m' : Fin (i.1 + 2),
          charEnergyRetireRule (n := n) (N := N) (R0 := R0) idx
            ⟨m'.1, by have := m'.2; have := i.2; have := k.2; omega⟩
            (restrictPref pref (m := m'.1) (by have := m'.2; have := i.2; omega)) :=
        ⟨Nat.zero_le _, hNotRet⟩
      rw [if_pos hCond]
      have hi1 : i.1 + 1 ≤ k.1 := i.2
      have hi0 : i.1 ≤ k.1 := i.2.le
      dsimp only [g]
      rw [dif_pos hi1, dif_pos hi0]
      rfl
    rw [Finset.sum_congr rfl fun i _ => hEach i, Fin.sum_univ_eq_sum_range (fun t => g (t + 1) - g t) k.1]
    exact Finset.sum_range_sub g k.1
  have hgK : g k.1 = charEnergyStage hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k.1 (pref (Fin.last k.1)) idx -
      PhiSq_ref idx k.1 := by
    dsimp only [g]; rw [dif_pos le_rfl]; rfl
  have hg0 : g 0 ≤ 0 := by
    dsimp only [g]; rw [dif_pos (Nat.zero_le _)]
    have hEq0 : pref ⟨0, Nat.zero_lt_succ k.1⟩ = initFullState n (PaperBand1LineIdx n R0) := hInit
    rw [hEq0]; linarith only [hInitEnergy]
  rw [hTele, hgK] at hLt
  linarith only [hLt, hg0]

/-- Sliver-free retired-frozen stage-wise `L²` character energy barrier process (`= 0` at `k = 0`). -/
noncomputable def charEnergyIntBarrierProc {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ)
    {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ)
    (PhiSq_ref : CharEnergyIdx D₀ → ℕ → ℝ) :
    CharEnergyIdx D₀ → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
  fun idx =>
    retiredFrozenPrefProc 0 (charEnergyRetireRule idx)
      (fun k pref =>
        charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k.1 (pref (Fin.last k.1)) idx -
        PhiSq_ref idx k.1)

/-- Sliver-free `I_stk` stage-wise `L²` character energy failure rule `ruleStkCharIntActual`. -/
noncomputable def ruleStkCharIntActual {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ)
    {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ)
    (PhiSq_ref : CharEnergyIdx D₀ → ℕ → ℝ) (lam_ch : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
  ruleBarrierExceed (charEnergyIntBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref) lam_ch

/-- Exact telescoping extraction from `¬ ruleStkCharIntActual` to `charEnergyStageInt ≤ PhiSq_ref + lam_ch`! -/
theorem charEnergyStageInt_le_of_not_ruleStkCharIntActual
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (PhiSq_ref : CharEnergyIdx D₀ → ℕ → ℝ) (lam_ch : ℝ)
    (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hInit : pref 0 = initFullState n (PaperBand1LineIdx n R0))
    (hNotChar : ¬ ruleStkCharIntActual hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref lam_ch k pref)
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (hInitEnergy :
      charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0
        (initFullState n (PaperBand1LineIdx n R0)) (a, isIm, certStageOfStep n k.1) ≤
      PhiSq_ref (a, isIm, certStageOfStep n k.1) 0) :
    charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k.1
      (pref (Fin.last k.1)) (a, isIm, certStageOfStep n k.1) ≤
      PhiSq_ref (a, isIm, certStageOfStep n k.1) k.1 + lam_ch := by
  let idx : CharEnergyIdx D₀ := (a, isIm, certStageOfStep n k.1)
  have hLt : charEnergyIntBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref idx k pref < lam_ch := by
    by_contra hGe; push Not at hGe; exact hNotChar ⟨idx, hGe⟩
  let g : ℕ → ℝ := fun t =>
    if ht : t ≤ k.1 then
      charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 t
        (pref ⟨t, Nat.lt_succ_of_le ht⟩) idx - PhiSq_ref idx t
    else 0
  have hTele : charEnergyIntBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref idx k pref =
      g k.1 - g 0 := by
    unfold charEnergyIntBarrierProc retiredFrozenPrefProc
    have hEach : ∀ i : Fin k.1,
        (if 0 ≤ i.1 ∧ ¬ ∃ m' : Fin (i.1 + 2),
            charEnergyRetireRule (n := n) (N := N) (R0 := R0) idx
              ⟨m'.1, by have := m'.2; have := i.2; have := k.2; omega⟩
              (restrictPref pref (m := m'.1) (by have := m'.2; have := i.2; omega)) then
          (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (i.1 + 1)
              (restrictPref pref (m := i.1 + 1) i.2 (Fin.last (i.1 + 1))) idx -
            PhiSq_ref idx (i.1 + 1)) -
          (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 i.1
              (restrictPref pref (m := i.1) i.2.le (Fin.last i.1)) idx -
            PhiSq_ref idx i.1)
        else 0) = g (i.1 + 1) - g i.1 := by
      intro i
      have hNotRet : ¬ ∃ m' : Fin (i.1 + 2),
          charEnergyRetireRule (n := n) (N := N) (R0 := R0) idx
            ⟨m'.1, by have := m'.2; have := i.2; have := k.2; omega⟩
            (restrictPref pref (m := m'.1) (by have := m'.2; have := i.2; omega)) := by
        rintro ⟨m', hm'⟩
        unfold charEnergyRetireRule at hm'
        have hmLe : m'.1 ≤ k.1 := by have := m'.2; have := i.2; omega
        have hMono := certStageOfStep_mono n hmLe
        dsimp only [idx] at hm'; omega
      have hCond : 0 ≤ i.1 ∧ ¬ ∃ m' : Fin (i.1 + 2),
          charEnergyRetireRule (n := n) (N := N) (R0 := R0) idx
            ⟨m'.1, by have := m'.2; have := i.2; have := k.2; omega⟩
            (restrictPref pref (m := m'.1) (by have := m'.2; have := i.2; omega)) :=
        ⟨Nat.zero_le _, hNotRet⟩
      rw [if_pos hCond]
      have hi1 : i.1 + 1 ≤ k.1 := i.2
      have hi0 : i.1 ≤ k.1 := i.2.le
      dsimp only [g]; rw [dif_pos hi1, dif_pos hi0]; rfl
    rw [Finset.sum_congr rfl fun i _ => hEach i, Fin.sum_univ_eq_sum_range (fun t => g (t + 1) - g t) k.1]
    exact Finset.sum_range_sub g k.1
  have hgK : g k.1 = charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k.1 (pref (Fin.last k.1)) idx -
      PhiSq_ref idx k.1 := by dsimp only [g]; rw [dif_pos le_rfl]; rfl
  have hg0 : g 0 ≤ 0 := by
    dsimp only [g]; rw [dif_pos (Nat.zero_le _)]
    have hEq0 : pref ⟨0, Nat.zero_lt_succ k.1⟩ = initFullState n (PaperBand1LineIdx n R0) := hInit
    rw [hEq0]; linarith only [hInitEnergy]
  rw [hTele, hgK] at hLt; linarith only [hLt, hg0]

/-- Clean `I_stk` sliver-free stage-wise `L²` character energy interface consumed by `ruleGloEgloQHat`
    (discharged directly from `¬ ruleStkCharIntActual` via `charEnergyStageInt_le_of_not_ruleStkCharIntActual`
    in `ConcreteStkCharEnergyDischarge`!). -/
structure EgloQHatCharEnergyBound {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 D₀ : ℕ)
    (q : certScheduleBaseActual.DEMParams)
    (C_M C_fl C_rho : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))) : Prop where
  hChar : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))) (ω),
    j < prefixStop rStop ω →
    ∀ (a : NonTrivCharIdx D₀) (isIm : Bool),
      let p := certScheduleBaseActual
      let hn : 0 < n := by omega
      let m := egloMicroGridM p n
      let hm : 0 < m := egloMicroGridM_pos p n
      let Φ := PhiStage p.c0 C_M C_fl C_rho (egloCS p q n) (egloCQ p q n) (egloL n)
        ((egloEClock p n j) ^ ((6 : ℝ) / 5)) (certStageOfStep n j).1
      charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
        (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (a, isIm, certStageOfStep n j) ≤ 2 * Φ ^ 2

set_option maxHeartbeats 6400000 in
/-- **COMPLETE `ruleGloEgloQHat` FIRST-FAILURE TAIL (`concretePaperSpecFull_egloQHat_tail_discharged`)**:
    For EVERY `M_dir` (`80000 ∣ M_dir`, `2 * certBandOscConst ≤ certEpsDir * M_dir`), `0 < D₀`,
    and `n`-independent character-energy constants `(C_M, C_fl, C_rho)`, discharges `ruleGloEgloQHat`
    directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` with explicit
    vanishing bound `egloQHatTailBound certScheduleBaseActual M_dir D₀ n → 0`! -/
theorem concretePaperSpecFull_egloQHat_tail_discharged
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
    (C_stk : ℝ) (hCstk : 0 ≤ C_stk) (A_stk : ℕ)
    (C_M C_fl C_rho : ℝ) (hCM : 0 < C_M) (hRatioCM : 1 ≤ 4 * C_M / certScheduleBaseActual.c0)
    (hCfl : 0 < C_fl) (hCrho : 0 < C_rho) :
    let p := certScheduleBaseActual
    ∃ N_QHat : ℕ, 3 ≤ N_QHat ∧ ∀ n ≥ N_QHat, ∀ (hn3 : 3 ≤ n),
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      ∀ (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtActual hn p.R0 M_dir RB2 p.C0 p.eta1 rExtExtra k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloEgloQHat p hn M_dir RB2 D₀ (egloCQ p q n) k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloEgloRSWithOsc p hn M_dir RB2 D₀ (egloCR n) (egloCS p q n) k pref) →
        EgloRSDepth1StkBound hn3 M_dir RB2 D₀ C_stk A_stk rStop →
        EgloQHatCharEnergyBound hn3 M_dir RB2 D₀ q C_M C_fl C_rho rStop →
        μ.probOf (fun ω =>
            prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ (egloCQ p q n)) ω ≤ N ∧
            prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ (egloCQ p q n)) ω ≤ prefixStop rStop ω) ≤
          egloQHatTailBound p M_dir D₀ n := by
  intro p
  let c_beta : ℝ := (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)
  have hcBetaPos : 0 < c_beta := pow_pos (mul_pos (by norm_num) (by unfold certEpsDir; norm_num)) _
  let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
  have hc0Pos : 0 < p.c0 := p.c0_pos
  obtain ⟨c_cell, C_area, hcCellPos, hCarea, N_cal, hNcal3, hCal⟩ :=
    exists_N_egloRS_base_calibrations hM hDiv80k hD₀ hMSize q hNqSl3 hQSlLive C_stk hCstk A_stk
  obtain ⟨N_Qcal, _, hQcal⟩ := exists_N_egloQ_calibrations hM hD₀ q hcCellPos hCarea
  let N_dir : ℕ := Nat.ceil ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst) + 1
  let C_t2 : ℝ := 64 * (K_ref ^ 2 * (534528000000 : ℝ)) * ((4 * C_M / p.c0) ^ 10594) *
    (4 * C_fl / p.c0 + 4 * C_rho / p.c0 ^ 2) / p.c0
  have hCt2NN : 0 ≤ C_t2 := by dsimp only [C_t2]; positivity
  obtain ⟨N_t2, _, hNt2⟩ := exists_N_const_le_log_pow (C := C_t2 ^ 2) 1
  let K_bdy : ℝ := ((35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1) : ℕ) : ℝ)
  let C_bdy_t2 : ℝ := 64 * (K_ref ^ 2 * (640000 / c_beta) * (320000 : ℝ) * (192 * Real.sqrt (26 * K_bdy))) / p.c0
  obtain ⟨N_bdy_t2, _, hNbdy_t2⟩ :=
    exists_N_const_mul_log_pow_le_rpow (C := C_bdy_t2) (δ := p.eta1 / 6) (by have := p.eta1_pos; positivity) 1
  let N_QHat : ℕ := max N_cal (max N_Qcal (max N_dir (max N_t2 N_bdy_t2)))
  refine ⟨N_QHat, le_trans hNcal3 (le_max_left _ _), fun n hnGe hn3 => ?_⟩
  have hn : 0 < n := by omega
  have hnCal : N_cal ≤ n := le_trans (le_max_left _ _) hnGe
  have hnQcal : N_Qcal ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)
  have hnDirN : N_dir ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hnT2 : N_t2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnBdyT2 : N_bdy_t2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  have hnDir : (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnDirN)
  rcases hCal n hnCal hn with ⟨hBase1, hBase2, hBase3, _⟩
  rcases hBase1 with ⟨hRB2Pos, hRB2GeR0, hRB2LeN, hRB2Lo, hRB2Hi, hLogGe2, hmPos, hMLeN,
    hMGePow, hMLe2Pow, hScaleLe4, hScaleRatio, hnSize, _⟩
  rcases hBase2 with ⟨hQSlN, hActN, hTgtLt1, hLineSum, hGeomN, hAreaN, hScaleSumN, hBetaLo, hTolCalN⟩
  rcases hBase3 with ⟨hGrazN, _, ⟨_, hδYLeLog, _, _⟩, ⟨hDel3, hPthinLe1, _, _, hMvSub, _⟩⟩
  have hPre : 1 ≤ Nat.floor ((n : ℝ) ^ p.eta1) ∧
      (n : ℝ) ^ p.eta1 / 2 ≤ ((Nat.floor ((n : ℝ) ^ p.eta1) : ℕ) : ℝ) ∧
      ((Nat.floor ((n : ℝ) ^ p.eta1) : ℕ) : ℝ) ≤ (n : ℝ) ^ p.eta1 ∧
      (2 : ℝ) ≤ Real.log (n : ℝ) ∧
      (n : ℝ) ^ (p.eta1 / 3) ≤ (egloMicroGridM p n : ℝ) ∧
      (egloMicroGridM p n : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) ∧
      egloMicroGridM p n ≤ n ∧ egloScaleB n (egloMicroGridM p n) ≤ 4 * ((n : ℝ) ^ 2) ∧
      egloScaleB n (egloMicroGridM p n) ≤ 2 * (((n / egloMicroGridM p n) ^ 2 : ℕ) : ℝ) :=
    ⟨hRB2Pos, hRB2Lo, hRB2Hi, hLogGe2, hMGePow, hMLe2Pow, hMLeN, hScaleLe4, hScaleRatio⟩
  rcases hQcal n hnQcal hn3 hPre with ⟨⟨hRatio, hInitAndMart, hRB2Ratio⟩, ⟨hB1, hB2, hB3, _, _, hB5, hB6a, hB6b, hB7⟩⟩
  intro hn' N RB2 spec μ rExtExtra rStop hCovCore hCovExt hCovQ hCovQHat hCovRS hStk hChar
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hLPos : 0 < egloL n := egloL_pos (by omega)
  have hLSq : (egloL n) ^ 2 = Real.log (n : ℝ) := egloL_sq_eq_log (by omega)
  have hLGe1 : (1 : ℝ) ≤ egloL n := by
    have : (1 : ℝ) ≤ (egloL n) ^ 2 := by rw [hLSq]; linarith only [hLogGe2]
    nlinarith only [this, hLPos]
  have hCt2LeL : C_t2 ≤ egloL n := by
    have h1 := hNt2 n hnT2
    rw [pow_one, ← hLSq] at h1
    nlinarith only [h1, hCt2NN, hLPos]
  have hC00 : 0 ≤ p.C0 := p.C0_pos.le
  have huMax0 : 0 ≤ p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have hEta0 : 0 ≤ p.eta1 := p.eta1_pos.le
  have hDel2 : 2 * egloRSDeltaMax p.C0 p.eta1 n ≤ 1 := by
    have h0 : 0 ≤ egloRSDeltaMax p.C0 p.eta1 n := by unfold egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
    linarith only [hDel3, h0]
  -- Replace `rStop` by `rStop'` (identical `prefixStop` on `0 < μ.prob ω`)!
  let rStop' := orFailureRule rStop (orFailureRule ruleStateAborted
    (ruleNotBand1Inv hn (M_dir := M_dir) (RB2 := RB2) p.C0 p.uMax p.eta1))
  have hProbEq :
      μ.probOf (fun ω => prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ (egloCQ p q n)) ω ≤ N ∧
        prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ (egloCQ p q n)) ω ≤ prefixStop rStop ω) =
      μ.probOf (fun ω => prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ (egloCQ p q n)) ω ≤ N ∧
        prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ (egloCQ p q n)) ω ≤ prefixStop rStop' ω) := by
    unfold FinProbSpace.probOf
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hP0 : μ.prob ω = 0
    · simp only [hP0, ite_self]
    · have hPos : 0 < μ.prob ω := lt_of_le_of_ne (μ.prob_nonneg ω) (Ne.symm hP0)
      have hEqS := prefixStop_or_ruleAbortedOrNotInv_eq_of_prob_pos hn p.C0 p.uMax p.eta1 rStop
        (fun k pref hN => not_ruleGloOpenLower_of_not_gloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
          (fun t ht c' hc' => (hActN t ht c' hc').2.2) k pref (hCovCore k pref hN)) ω hPos
      have hIff : (prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ (egloCQ p q n)) ω ≤ N ∧
            prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ (egloCQ p q n)) ω ≤ prefixStop rStop ω) ↔
          (prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ (egloCQ p q n)) ω ≤ N ∧
            prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ (egloCQ p q n)) ω ≤ prefixStop rStop' ω) := by
        rw [show prefixStop rStop' ω = prefixStop rStop ω from hEqS]
      by_cases hCond : prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ (egloCQ p q n)) ω ≤ N ∧
          prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ (egloCQ p q n)) ω ≤ prefixStop rStop ω
      · rw [if_pos hCond, if_pos (hIff.mp hCond)]
      · rw [if_neg hCond, if_neg (mt hIff.mpr hCond)]
  rw [hProbEq]
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
  let twoPowD : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
  let R_tot : ℝ := certMass * D_r * certBand1RateConst
  let qSl_min : ℝ := Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))
  let B_geom : ℝ := ((n / m + 1 : ℕ) : ℝ) * (2 + (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))
  let M_v : ℝ := 2 * (D_r * certBand1RateConst)
  let M_t : ℝ := egloScaleB n m * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)))
  let L_ch : ℝ := (Real.log (n : ℝ)) ^ 2
  let B_raw : ℝ := B_geom + (D_r * ((n / m + 1 : ℕ) : ℝ)) + ((n / m + 1 : ℕ) : ℝ) * (2 * M_v + L_ch) + (2 * M_t + L_ch)
  let B3_rate : ℝ := (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))
  let U_open : ℝ := 4 * egloScaleB n m
  let stepRate : ℝ := D_r * (certBand1RateConst / (n : ℝ)) +
    (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
  let V_max : ℝ := (2 * (n : ℝ)) * (B_raw * U_open * stepRate / qSl_min)
  let lam : ℝ := ((1 / 8 : ℝ) / ((1 + 2 * R_tot) * twoPowD)) * egloCQ p q n *
    (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloScaleB n m
  let R_F : ℝ := (n : ℝ) ^ ((1 / 2 : ℝ) * certEps0)
  have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have h2 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith only [h1, h2, hnPos]
  have hBrawPos : 0 < B_raw := by
    dsimp only [B_raw, B_geom, L_ch, M_v, M_t]; unfold certAlphaDiscDerivMax
    have := certBand1RateConst_pos.le; have := egloScaleB_pos n m; positivity
  have hStepPos : 0 < stepRate := by
    dsimp only [stepRate, B3_rate]; unfold certAlphaDiscDerivMax
    have := certBand1RateConst_pos.le; positivity
  have hVpos : 0 < V_max := by
    dsimp only [V_max, U_open, qSl_min]; have := egloScaleB_pos n m; positivity
  have hLamPos : 0 < lam := by
    dsimp only [lam, R_tot, twoPowD]; unfold certMass
    have := certBand1RateConst_pos.le; have := egloCQ_pos p q (n := n) (by omega)
    have := egloEClock_pos p n 0; have := egloScaleB_pos n m
    have hC2 : (0 : ℝ) < (Fintype.card (Band1StateSig p.R0) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hVarBudget : (N : ℝ) * (B_raw * U_open * stepRate / qSl_min) ≤ V_max :=
    mul_le_mul_of_nonneg_right hNLe2n (by dsimp only [U_open, qSl_min]; have := egloScaleB_pos n m; positivity)
  have hAreaHalf : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
      0 < polyArea p.R0 M_dir c ∧
      |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) - 1| ≤ C_area / (n : ℝ) :=
    fun c hc hNe => ⟨(hAreaN c hc hNe).1, (hAreaN c hc hNe).2.1⟩
  have hCareaDivHalf : C_area / (n : ℝ) ≤ 1 / 2 := by
    by_cases hAny : ∃ c ∈ paperRefinedCellFinset p.R0 M_dir, (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0
    · rcases hAny with ⟨c, hc, hNe⟩; exact (hAreaN c hc hNe).2.2
    · exfalso
      let pt0 : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
      have hc0 := paperRefinedCellOfPt_mem_finset hn p.R0 M_dir pt0
      have hMem0 : pt0 ∈ paperRefinedCellPts hn p.R0 M_dir (paperRefinedCellOfPt hn p.R0 M_dir pt0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ pt0, rfl⟩
      exact hAny ⟨_, hc0, Finset.card_pos.mpr ⟨pt0, hMem0⟩ |>.ne'⟩
  -- Main Freedman-Metzler invocation `concretePaperSpecFull_egloQHat_firstFailure_tail`!
  have hMain := concretePaperSpecFull_egloQHat_firstFailure_tail p hn3 hM hDiv80k hD₀ hC00 huMax0 hEta0
    hDirCap hMSize hnSize hnDir rStop'
    (c_Q := egloCQ p q n) (c_drift := (1 / 2 : ℝ) * p.c0) (B_geom := B_geom) (M_v := M_v) (M_t := M_t)
    (L_ch := L_ch) (B_raw := B_raw) (qSl_min := qSl_min) (B3_rate := B3_rate) (U_open := U_open)
    (V_max := V_max) (lam := lam) (R_F := R_F)
    (egloCQ_pos p q (n := n) (by omega)) (by have := p.c0_pos.le; positivity) (by have := p.c0_pos.le; linarith only [this])
    (by dsimp only [L_ch]; positivity) hBrawPos (Real.exp_pos _) (by dsimp only [B3_rate]; unfold certAlphaDiscDerivMax; positivity)
    (by dsimp only [U_open]; have := (egloScaleB_pos n m).le; positivity) hVpos hLamPos
    hRatio le_rfl hMvSub
    (fun B j hj hjEx => hQSlN B.1.cell B.isLive (j + 1) (Nat.succ_le_of_lt hj) hjEx)
    hVarBudget hInitAndMart
    (fun B j hj hjEx ω hjI' =>
      egloQ_goodState_of_lt_stop' hn3 hM hDiv80k hMSize q hcCellPos hCstk A_stk
        rExtExtra rStop hCovCore hCovExt hCovQ hStk hLogGe2 hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN
        hδYLeLog hDel3 hPthinLe1 B j hj hjEx ω hjI')
    -- `hStepDriftHat` via `concretePaperSpecFull_egloQHat_stepDrift_discharge` + `egloBand3_char_drift_decomp`!
    (fun B a isIm j hj hjEx ω hjI' hProb => by
      have hjI : j < prefixStop rStop ω := lt_of_lt_of_le hjI' (prefixStop_or_le_left rStop _ ω)
      have hGS := egloQ_goodState_of_lt_stop' hn3 hM hDiv80k hMSize q hcCellPos hCstk A_stk
        rExtExtra rStop hCovCore hCovExt hCovQ hStk hLogGe2 hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN
        hδYLeLog hDel3 hPthinLe1 B j hj hjEx ω hjI'
      rcases hGS with ⟨hNotAb, hNonempty, _, _, hUopen, hDel, hSlackAll⟩
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hPtJ : pathPrefix ω jF (Fin.last j) = ω ⟨j, Nat.lt_succ_of_le hj.le⟩ := by unfold pathPrefix; congr 1
      have hNotStop : ∀ t : Fin (j + 1), ¬ rStop ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩
          (pathPrefix ω ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩) := fun t hF => by
        have hLe : prefixStop rStop ω ≤ t.1 :=
          (firstFailure_le_iff (fun k => rStop k (pathPrefix ω k))
            ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩).mpr ⟨_, le_rfl, hF⟩
        have := t.2; omega
      have hNotCoreJ := hCovCore jF (pathPrefix ω jF) (hNotStop (Fin.last j))
      have hNotQJ := hCovQ jF (pathPrefix ω jF) (hNotStop (Fin.last j))
      have hNotQHatJ := hCovQHat jF (pathPrefix ω jF) (hNotStop (Fin.last j))
      have hNotRSJ := hCovRS jF (pathPrefix ω jF) (hNotStop (Fin.last j))
      have hNotSHatJ : ¬ ruleGloEgloSHat p hn M_dir RB2 D₀ (egloCS p q n) jF (pathPrefix ω jF) :=
        fun h => hNotRSJ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      let A := microSubCellPts hn p.R0 M_dir hm B.1
      let qSl_next := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) B.1.cell
      let qSl_cur := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j B.1.cell
      have hqCurPos : 0 < qSl_cur := Real.exp_pos _
      have hqNextPos : 0 < qSl_next := Real.exp_pos _
      have hStepB := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le B.1.cell
      let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
      let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
      have hTol1 : 0 < 1 - certGloCoreRelTol := by linarith only [certGloCoreRelTol_le_quarter]
      have hQMinPos : 0 < Q_min := by dsimp only [Q_min, c_qRef_eff]; positivity
      have hQGe : ∀ c' ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c').card : ℝ) := fun c' hc' => by
        have hNotM : ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) :=
          fun h => hNotCoreJ (Or.inl h)
        have hAbs : |((st.openSet ∩ spec.cellPts c').card : ℝ) - concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c'| ≤
            certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c' := by
          by_contra hGt; push Not at hGt; exact hNotM ⟨hj, c', hc', by rw [hPtJ]; exact hGt⟩
        have hRefGe := (hActN j hj c' hc').2.1
        have h1 := (abs_le.mp hAbs).1
        have h2 := mul_le_mul_of_nonneg_left hRefGe hTol1.le
        rw [← mul_assoc] at h2
        dsimp only [Q_min, c_qRef_eff]
        linarith only [h1, h2,
          show (1 - certGloCoreRelTol) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c' =
            concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c' -
            certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c' by ring]
      have hSiteLe : ∀ v ∈ st.openSet ∩ A,
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') {v} ≤ (160000 : ℝ) / Q_min := by
        intro v _
        unfold realHitProb
        calc ∑ c' ∈ spec.A_cur j,
              (if ((st.openSet ∩ spec.cellPts c').card) = 0 then (0 : ℝ)
               else spec.pCell j c' * ((({v} ∩ (st.openSet ∩ spec.cellPts c')).card : ℝ) / ((st.openSet ∩ spec.cellPts c').card : ℝ)))
            ≤ ∑ c' ∈ spec.A_cur j, spec.pCell j c' * ((1 : ℝ) / Q_min) := by
              refine Finset.sum_le_sum fun c' hc' => ?_
              split_ifs with h0
              · exact mul_nonneg (spec.hp0 j c' hc') (by positivity)
              · refine mul_le_mul_of_nonneg_left ?_ (spec.hp0 j c' hc')
                have hC1 : (({v} ∩ (st.openSet ∩ spec.cellPts c')).card : ℝ) ≤ 1 := by
                  have : ({v} ∩ (st.openSet ∩ spec.cellPts c')).card ≤ ({v} : Finset _).card :=
                    Finset.card_le_card Finset.inter_subset_left
                  simpa only [Finset.card_singleton, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr this
                exact div_le_div₀ zero_le_one hC1 hQMinPos (hQGe c' hc')
          _ = (∑ c' ∈ spec.A_cur j, spec.pCell j c') * ((1 : ℝ) / Q_min) := (Finset.sum_mul _ _ _).symm
          _ = 1 * ((1 : ℝ) / Q_min) := by rw [spec.hpSum j]
          _ ≤ (160000 : ℝ) / Q_min := by rw [one_mul]; exact div_le_div_of_nonneg_right (by norm_num) hQMinPos.le
      have hRateAll : ∀ l : PaperBand1LineIdx n p.R0, spec.targetRate j l ≤ certBand1RateConst / (n : ℝ) := fun l =>
        concreteTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le l
      -- Invoke `concretePaperSpecFull_egloQHat_stepDrift_discharge`!
      refine concretePaperSpecFull_egloQHat_stepDrift_discharge p hn3 hC00 huMax0 hEta0 hj B a isIm ω hProb
        hNotAb hNonempty
        (fun v hv => mem_livePts_of_live_le_exitTick hn p.C0 p.uMax p.eta1 B.isLive hjEx
          (microSubCellPts_subset_cell hn p.R0 M_dir hm B.1 (Finset.mem_inter.mp hv).2))
        (fun v hv => (hDel v hv).1) (fun v hv => (hDel v hv).2.1) hSlackAll
        (p_site := (160000 : ℝ) / Q_min) (R1 := certBand1RateConst / (n : ℝ))
        (H_low := (20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)))
        (B3_rate := B3_rate) (P_sub := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))
        (Δ_max := egloRSDeltaMax p.C0 p.eta1 n) (c_drift := (1 / 2 : ℝ) * p.c0) (c_Q := egloCQ p q n)
        (by positivity)
        (by have := certBand1RateConst_pos.le; positivity) (by positivity)
        (by dsimp only [B3_rate]; unfold certAlphaDiscDerivMax; positivity)
        (by unfold certAlphaDiscDerivMax; positivity) (by linarith only [hDel2])
        hSiteLe hRateAll
        (by change concreteHLowMax p.C0 p.uMax p.eta1 n j ≤ _; unfold concreteHLowMax; exact le_of_eq (by ring))
        (fun v hv => (hDel v hv).2.2)
        (fun v _ => concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le v)
        hStepB.1 ?_
      -- Discharge `hB3HatBudget`:
      dsimp only
      have hEMono : (egloEClock p n 0) ^ ((6 : ℝ) / 5) ≤ (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
        Real.rpow_le_rpow (egloEClock_pos p n 0).le (egloEClock_mono p hn (Nat.zero_le j)) (by norm_num)
      have hcQ1 : egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT := hTolCalN j hj
        have hB : c_beta ≤ 1 := pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hTol1 := certGloCoreRelTol_le_quarter; have hTol0 := certGloCoreRelTol_nonneg
        have hQNN : 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_nonneg (egloCQ_pos p q (n := n) (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le _)
        dsimp only [c_beta] at hB hcBetaPos; nlinarith only [hT, hB, hcBetaPos, hTol1, hTol0, hQNN]
      have hOpenCur : ((st.openSet ∩ A).card : ℝ) / qSl_cur ≤ 2 * egloScaleB n m := by
        have hOB := eglo_openB3_le_of_not_egloQ p hn M_dir RB2 jF (pathPrefix ω jF) hNotQJ hcQ1 B hjEx
        dsimp only at hOB; rw [hPtJ] at hOB
        exact (div_le_iff₀ hqCurPos).mpr (by linarith only [hOB])
      have hOpenNext : ((st.openSet ∩ A).card : ℝ) / qSl_next ≤ 4 * egloScaleB n m :=
        (div_le_iff₀ hqNextPos).mpr (by linarith only [hUopen])
      -- Bound non-B3 part via `hB7`:
      have hNonB3 :
          (((st.openSet ∩ A).card : ℝ) / qSl_next) *
            (detSiteDriftErrBudget D_r ((160000 : ℝ) / Q_min) (certBand1RateConst / (n : ℝ))
              ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ))) B3_rate
              (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) twoPowD +
             (egloRSDeltaMax p.C0 p.eta1 n) ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
          (4 * egloRSDeltaMax p.C0 p.eta1 n * (D_r * (certBand1RateConst / (n : ℝ)))) *
            (((st.openSet ∩ A).card : ℝ) / qSl_cur) ≤
          (1 / 16 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
        have hDet0 : 0 ≤ detSiteDriftErrBudget D_r ((160000 : ℝ) / Q_min) (certBand1RateConst / (n : ℝ))
            ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ))) B3_rate
            (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) twoPowD +
            (egloRSDeltaMax p.C0 p.eta1 n) ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := by
          dsimp only [B3_rate, D_r, twoPowD]
          unfold detSiteDriftErrBudget certAlphaDiscDerivMax certAlphaDiscStepLip
          have := certBand1RateConst_pos.le; positivity
        have h1 := mul_le_mul_of_nonneg_right hOpenNext hDet0
        have h2 := mul_le_mul_of_nonneg_left hOpenCur
          (show 0 ≤ 4 * egloRSDeltaMax p.C0 p.eta1 n * (D_r * (certBand1RateConst / (n : ℝ))) by
            unfold egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip; have := certBand1RateConst_pos.le; positivity)
        have hEuNN : 0 ≤ twoPowD * (D_r * (4 * (certMaxStageRate / (n : ℝ)) ^ 2 / egloRScCap) +
            (D_r * (2 * certMaxStageRate / (egloRScCap * (n : ℝ)) + 4 * (certMaxStageRate / (n : ℝ)) ^ 2 / egloRScCap)) ^ 2) *
            egloScaleB n m := by
          have := egloRScCap_pos; have := (egloScaleB_pos n m).le; dsimp only [twoPowD]; positivity
        have hB7j := mul_le_mul_of_nonneg_right
          (le_trans hB7 (mul_le_mul_of_nonneg_left hEMono (by have := p.c0_pos.le; have := (egloCQ_pos p q (n := n) (by omega)).le; positivity)))
          (egloScaleB_pos n m).le
        have hEqSum : (4 * egloScaleB n m) *
              (detSiteDriftErrBudget D_r ((160000 : ℝ) / Q_min) (certBand1RateConst / (n : ℝ))
                ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ))) B3_rate
                (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) twoPowD +
               (egloRSDeltaMax p.C0 p.eta1 n) ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
            (4 * egloRSDeltaMax p.C0 p.eta1 n * (D_r * (certBand1RateConst / (n : ℝ)))) * (2 * egloScaleB n m) +
            twoPowD * (D_r * (4 * (certMaxStageRate / (n : ℝ)) ^ 2 / egloRScCap) +
              (D_r * (2 * certMaxStageRate / (egloRScCap * (n : ℝ)) + 4 * (certMaxStageRate / (n : ℝ)) ^ 2 / egloRScCap)) ^ 2) *
              egloScaleB n m =
            (4 * (detSiteDriftErrBudget D_r ((160000 : ℝ) / Q_min) (certBand1RateConst / (n : ℝ))
                ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ))) B3_rate
                (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) twoPowD +
               (egloRSDeltaMax p.C0 p.eta1 n) ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
             (4 * egloRSDeltaMax p.C0 p.eta1 n * (D_r * (certBand1RateConst / (n : ℝ)))) * 2 +
             twoPowD * (D_r * (4 * (certMaxStageRate / (n : ℝ)) ^ 2 / egloRScCap) +
               (D_r * (2 * certMaxStageRate / (egloRScCap * (n : ℝ)) + 4 * (certMaxStageRate / (n : ℝ)) ^ 2 / egloRScCap)) ^ 2)) *
              egloScaleB n m := by ring
        dsimp only [Q_min, c_qRef_eff, B3_rate, D_r, twoPowD] at h1 h2 hEuNN hB7j hEqSum ⊢
        linarith only [h1, h2, hEuNN, hB7j, hEqSum]
      -- Main Band-3 character sum `≤ (7 / 16) * ...`:
      suffices hMainB3 :
          (1 / qSl_next) *
            (∑ σ : Band1StateSig p.R0,
              |∑ v ∈ stateLabeledOpenSet st A σ,
                egloCharWeight D₀ a isIm v *
                  (band3DelProb spec j st v -
                    concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))|) ≤
          (7 / 16 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m by
        linarith only [hMainB3, hNonB3]
      have hInv1 : FullBand1Invariant spec (pathPrefix ω jF (Fin.last j)) := by
        rw [hPtJ]; exact fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb j hj.le
      have hInvSt : StateInvariant j (pathPrefix ω jF (Fin.last j)).toProcessState := by
        rw [hPtJ]; exact (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j hj.le
      have hOpenLoAll : ∀ t : Fin (j + 1), ∀ c ∈ spec.A_cur t.1,
          (1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
            concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c ≤
          (((pathPrefix ω jF t).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ∧
          ((pathPrefix ω jF t).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 := by
        intro t c hc
        have htLt : t.1 < N := lt_of_le_of_lt (Nat.le_of_lt_succ t.2) hj
        let tF : Fin (N + 1) := ⟨t.1, Nat.lt_succ_of_lt htLt⟩
        have hNotCoreT := hCovCore tF (pathPrefix ω tF) (hNotStop t)
        have hLo := eglo_openLo_of_not_core hn p.C0 p.uMax p.eta1 htLt (pathPrefix ω tF) hNotCoreT c hc
        have hEqPt : pathPrefix ω tF (Fin.last t.1) = pathPrefix ω jF t := by unfold pathPrefix; rfl
        rw [hEqPt] at hLo
        have hRef2 := (hActN t.1 htLt c hc).2.2
        have hPosCard : (1 : ℝ) ≤ (((pathPrefix ω jF t).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := by
          linarith only [hLo, hRef2]
        refine ⟨by unfold concreteQRef concreteQRefGen at hLo; rwa [← mul_assoc] at hLo, ?_⟩
        intro h0; rw [h0, Nat.cast_zero] at hPosCard; linarith only [hPosCard]
      have hDQAll : ∀ t : Fin (j + 1), ∀ c₁ ∈ spec.A_cur t.1, ∀ ij : Fin m × Fin m,
          |egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 t.1 (pathPrefix ω jF t) ⟨c₁, ij.1, ij.2⟩| ≤
            (egloCQ p q n / c_beta) * egloScaleB n m *
              concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ *
              (egloEClock p n t.1) ^ ((6 : ℝ) / 5) := by
        intro t c₁ hc₁ ij
        have htLt : t.1 < N := lt_of_le_of_lt (Nat.le_of_lt_succ t.2) hj
        let tF : Fin (N + 1) := ⟨t.1, Nat.lt_succ_of_lt htLt⟩
        have hNotQT := hCovQ tF (pathPrefix ω tF) (hNotStop t)
        have hc1Prop := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) htLt hc₁
        have hMicro := eglo_not_egloQ_micro_le p hn M_dir RB2 tF (pathPrefix ω tF) hNotQT
          c₁ hc1Prop.1 hc1Prop.2.2.1 hc1Prop.2.2.2 ij.1 ij.2
        have hEqPt : pathPrefix ω tF (Fin.last t.1) = pathPrefix ω jF t := by unfold pathPrefix; rfl
        dsimp only at hMicro; rw [hEqPt] at hMicro
        have hTri : |egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 t.1 (pathPrefix ω jF t) ⟨c₁, ij.1, ij.2⟩| ≤
            ∑ σ : Band1StateSig p.R0, |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 t.1 (pathPrefix ω jF t) ⟨c₁, ij.1, ij.2⟩ σ| :=
          Finset.abs_sum_le_sum_abs _ _
        have hBeta := hBetaLo t.1 htLt c₁
        have hqSl1Pos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ := Real.exp_pos _
        have hqSlLe : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ ≤
            concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ / c_beta := by
          rw [le_div_iff₀ hcBetaPos, mul_comm]
          exact mul_le_mul_of_nonneg_right hBeta hqSl1Pos.le
        calc |egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 t.1 (pathPrefix ω jF t) ⟨c₁, ij.1, ij.2⟩|
            ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ *
                (egloCQ p q n * (egloEClock p n t.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) := le_trans hTri hMicro
          _ ≤ (concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ / c_beta) *
                (egloCQ p q n * (egloEClock p n t.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) :=
              mul_le_mul_of_nonneg_right hqSlLe (by have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n t.1).le; have := (egloScaleB_pos n m).le; positivity)
          _ = _ := by ring
      let osc_alpha : ℝ := ((Fintype.card FixedMacroKey : ℝ) ^ 2) * (51200000000 : ℝ) *
        (96 * (1 / (m : ℝ)) * ((1 + Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ)) +
         32 * (1 / (RB2 : ℝ)) * ((1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) +
         32 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ)))
      have hOscA0 : 0 ≤ osc_alpha := by dsimp only [osc_alpha]; positivity
      have hSumSig1 : (∑ σ₃ : Band1StateSig p.R0, band1SigProbStep M_dir n j B.1.cell σ₃) ≤ 1 := by
        rw [sum_band1SigProbStep_eq_prod j B.1.cell]
        exact Finset.prod_le_one₀ (fun d _ => (betaTotOf_band1ParamOfLoad_pos _).le)
          (fun d _ => betaTotOf_band1ParamOfLoad_le_one _)
      have hSigNN : ∀ σ₃ : Band1StateSig p.R0, 0 ≤ band1SigProbStep M_dir n j B.1.cell σ₃ := fun σ₃ => by
        unfold band1SigProbStep band1SigProbStepGen
        refine Finset.prod_nonneg fun d _ => ?_
        cases σ₃ d
        · simp only [Bool.false_eq_true, ↓reduceIte]; unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
        · simp only [↓reduceIte]; unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
      -- Sum the 7-term `egloBand3_char_drift_decomp` over `σ₃ : Band1StateSig p.R0`!
      have hDecompSum :
          (∑ σ₃ : Band1StateSig p.R0,
            |∑ v ∈ stateLabeledOpenSet st A σ₃,
              egloCharWeight D₀ a isIm v *
                (band3DelProb spec j st v -
                  concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))|) ≤
          (7 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
        have hPerSig := fun σ₃ : Band1StateSig p.R0 => by
          have h := egloBand3_char_drift_decomp hn3 p.R0 M_dir RB2 D₀ hRB2GeR0 hm p.C0 p.uMax p.eta1 jF hj.le
            (pathPrefix ω jF) hInv1 hInvSt (fun c₂ hc₂ => by rw [hPtJ]; exact hNonempty c₂ hc₂)
            (paperRefinedCellOfPt_mem_finset hn p.R0 M_dir) (div_nonneg hCarea hnPos.le) hOscA0
            hAreaHalf B.1 σ₃ a isIm (fun v v' hv hv' =>
              concreteAlphaDiscDerivGen_microCell_osc_le (by omega : 2 ≤ n) p.R0 M_dir RB2 hRB2Pos hm
                (paperRefinedCellOfPt_mem_finset hn p.R0 M_dir) hj.le B.1 hv hv')
          dsimp only at h
          rw [hPtJ] at h
          exact h
        have hSumQHat3 : (∑ σ₃ : Band1StateSig p.R0, |egloQHat hn p.R0 M_dir hm D₀ st B.1 σ₃ a isIm|) ≤
            qSl_cur * (egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) := by
          have h := eglo_not_egloQHat_micro_le p hn M_dir RB2 D₀ jF (pathPrefix ω jF) hNotQHatJ
            B.1.cell (liveMicroCellIdx_cell_mem B) B.isLive hjEx B.1.ix B.1.iy a isIm
          dsimp only at h; rwa [hPtJ] at h
        -- Term 1 (`DS_hat_abs_err`): `≤ (1/32)` via `ds_hat_abs_err_le_of_not_egloSHat` + `hB1`!
        have hT1 : (∑ σ₃ : Band1StateSig p.R0, ∑ c₂ ∈ spec.A_cur j,
              (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
                  |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B.1 σ₂ σ₃ a isIm -
                   egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) c₁ c₂ B.1 σ₂ σ₃ a isIm|)) ≤
            (1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
          have hDS := ds_hat_abs_err_le_of_not_egloSHat p hn M_dir RB2 D₀
            (egloCS_ge_one p q hn3 |> le_trans zero_le_one) hCareaDivHalf hcBetaPos jF hj
            (pathPrefix ω jF) hNotSHatJ hAreaHalf (fun c _ => hBetaLo j hj c)
            (fun c hc => by have h := hOpenLoAll (Fin.last j) c hc; rwa [hPtJ] at h) B a isIm hjEx
          dsimp only at hDS; rw [hPtJ] at hDS
          refine le_trans hDS ?_
          have hFac : 0 ≤ (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
            have := (egloEClock_pos p n j).le; have := (egloScaleB_pos n m).le; positivity
          have hM := mul_le_mul_of_nonneg_right hB1 hFac
          exact le_trans (le_of_eq (by ring)) (le_trans hM (le_of_eq (by ring)))
        -- Term 2 (`self_err`): `≤ (1/32)` via `hB2`!
        have hT2 : (∑ σ₃ : Band1StateSig p.R0, ∑ c₂ ∈ spec.A_cur j,
              (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                ((stateLabeledOpenSet st A σ₃ ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) ≤
            (1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
          rw [Finset.sum_comm]
          have hCardTot : (∑ σ₃ : Band1StateSig p.R0, ((stateLabeledOpenSet st A σ₃).card : ℝ)) =
              ((st.openSet ∩ A).card : ℝ) := by exact_mod_cast (sum_card_stateLabeledOpenSet st A)
          have hOB : ((st.openSet ∩ A).card : ℝ) ≤ 2 * egloScaleB n m * qSl_cur :=
            (div_le_iff₀ hqCurPos).mp hOpenCur |> fun h => by linarith only [h]
          have hPerC2 : ∀ c₂ ∈ spec.A_cur j,
              (∑ σ₃ : Band1StateSig p.R0,
                (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                  ((stateLabeledOpenSet st A σ₃ ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) ≤
                ((160000 : ℝ) / Q_min) * (2 * egloScaleB n m * qSl_cur) := by
            intro c₂ hc₂
            rw [← Finset.mul_sum]
            have hp2Le : spec.pCell j c₂ ≤ 160000 := by
              have h1 : spec.pCell j c₂ ≤ ∑ c' ∈ spec.A_cur j, spec.pCell j c' :=
                Finset.single_le_sum (fun c' hc' => spec.hp0 j c' hc') hc₂
              rw [spec.hpSum j] at h1; linarith only [h1]
            have hFrac : spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤
                (160000 : ℝ) / Q_min :=
              div_le_div₀ (by norm_num) hp2Le hQMinPos (hQGe c₂ hc₂)
            have hSumLe : (∑ σ₃ : Band1StateSig p.R0,
                  ((stateLabeledOpenSet st A σ₃ ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) ≤
                2 * egloScaleB n m * qSl_cur := by
              have h1 : (∑ σ₃ : Band1StateSig p.R0,
                    ((stateLabeledOpenSet st A σ₃ ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) ≤
                  ∑ σ₃ : Band1StateSig p.R0, ((stateLabeledOpenSet st A σ₃).card : ℝ) :=
                Finset.sum_le_sum fun σ₃ _ => Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
              rw [hCardTot] at h1; exact le_trans h1 hOB
            exact mul_le_mul hFrac hSumLe (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
          have hActCard : ((spec.A_cur j).card : ℝ) ≤ ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card fun c hc => (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hj hc).1)
          have hB2j := mul_le_mul_of_nonneg_right
            (le_trans hB2 (mul_le_mul_of_nonneg_left hEMono (by have := p.c0_pos.le; have := (egloCQ_pos p q (n := n) (by omega)).le; positivity)))
            (mul_nonneg (egloScaleB_pos n m).le hqCurPos.le)
          calc ∑ c₂ ∈ spec.A_cur j, _
              ≤ ((spec.A_cur j).card : ℝ) * (((160000 : ℝ) / Q_min) * (2 * egloScaleB n m * qSl_cur)) := by
                rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hPerC2
            _ ≤ ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (((160000 : ℝ) / Q_min) * (2 * egloScaleB n m * qSl_cur)) :=
                mul_le_mul_of_nonneg_right hActCard (by have := (egloScaleB_pos n m).le; positivity)
            _ = (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * ((160000 : ℝ) / Q_min) * 2) * (egloScaleB n m * qSl_cur) := by ring
            _ ≤ _ := by dsimp only [Q_min, c_qRef_eff] at hB2j ⊢; exact le_trans hB2j (le_of_eq (by ring))
        -- Term 3 (`egloWhRhoHat_err`): `≤ (1/32)` via `egloWhRhoHat_sum_err_le` + `hB5`!
        have hT3 : (∑ σ₃ : Band1StateSig p.R0, ∑ c₂ ∈ spec.A_cur j,
              (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                  |egloWhRhoHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) c₁ c₂ B.1 a isIm| *
                    concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ *
                    (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur))) ≤
            (1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
          have hQHatPast : ∀ t : Fin j, ∀ c₁ ∈ spec.A_cur t.1, ∀ ij : Fin m × Fin m,
              ∀ (a' : NonTrivCharIdx D₀) (isIm' : Bool),
                (∑ σ₁ : Band1StateSig p.R0,
                  |egloQHat hn p.R0 M_dir hm D₀ (pathPrefix ω jF ⟨t.1, Nat.lt_succ_of_lt t.2⟩) ⟨c₁, ij.1, ij.2⟩ σ₁ a' isIm'|) ≤
                egloCQ p q n * egloScaleB n m *
                  concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ *
                  (egloEClock p n t.1) ^ ((6 : ℝ) / 5) := by
            intro t c₁ hc₁ ij a' isIm'
            have htLt : t.1 < N := lt_trans t.2 hj
            let tF : Fin (N + 1) := ⟨t.1, Nat.lt_succ_of_lt htLt⟩
            have hNotQT := hCovQHat tF (pathPrefix ω tF) (hNotStop ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
            have hc1Prop := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) htLt hc₁
            have hMicro := eglo_not_egloQHat_micro_le p hn M_dir RB2 D₀ tF (pathPrefix ω tF) hNotQT
              c₁ hc1Prop.1 hc1Prop.2.2.1 hc1Prop.2.2.2 ij.1 ij.2 a' isIm'
            have hEqPt : pathPrefix ω tF (Fin.last t.1) = pathPrefix ω jF ⟨t.1, Nat.lt_succ_of_lt t.2⟩ := by
              unfold pathPrefix; rfl
            dsimp only at hMicro; rw [hEqPt] at hMicro
            exact le_trans hMicro (le_of_eq (by ring))
          have hPerS : ∀ σ₃ : Band1StateSig p.R0,
              (∑ c₂ ∈ spec.A_cur j,
                (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                  (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                    |egloWhRhoHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) c₁ c₂ B.1 a isIm| *
                      concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ *
                      (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur))) ≤
              ((1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur) *
                band1SigProbStep M_dir n j B.1.cell σ₃ := fun σ₃ => by
            have hWh := egloWhRhoHat_sum_err_le p hn3 M_dir RB2 D₀ hM hRB2Pos jF hj (pathPrefix ω jF)
              (egloCQ_pos p q (n := n) (by omega)).le hCareaDivHalf hcBetaPos hScaleRatio hAreaHalf
              (fun t c _ => hBetaLo t.1 (lt_of_le_of_lt (Nat.le_of_lt_succ t.2) hj) c)
              hOpenLoAll hQHatPast B.1 a isIm (mul_nonneg (hSigNN σ₃) hqCurPos.le)
            dsimp only at hWh; rw [hPtJ] at hWh
            have hFac : 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m *
                (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur) := by
              have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le
              have := (egloScaleB_pos n m).le; have := hSigNN σ₃; positivity
            have hM := mul_le_mul_of_nonneg_right hB5 hFac
            refine le_trans hWh ?_
            exact le_trans (le_of_eq (by ring))
              (le_trans hM (le_of_eq (by ring)))
          calc ∑ σ₃ : Band1StateSig p.R0, _
              ≤ ∑ σ₃ : Band1StateSig p.R0,
                  ((1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                    (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur) *
                    band1SigProbStep M_dir n j B.1.cell σ₃ := Finset.sum_le_sum fun σ₃ _ => hPerS σ₃
            _ = ((1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                  (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur) *
                  (∑ σ₃ : Band1StateSig p.R0, band1SigProbStep M_dir n j B.1.cell σ₃) := (Finset.mul_sum _ _ _).symm
            _ ≤ _ := mul_le_of_le_one_right
                (by have := p.c0_pos.le; have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; have := (egloScaleB_pos n m).le; positivity)
                hSumSig1
        -- Term 4 (`t2Hat_err`): `≤ (1/32)` via `t2Hat_err_le_of_charEnergy` + `charEnergyStage_pointwise_Qhat_dominance`!
        have hT4 : (∑ σ₃ : Band1StateSig p.R0, ∑ c₂ ∈ spec.A_cur j,
              (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                  (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                    |∑ ij : Fin m × Fin m,
                      egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B.1 *
                        (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| *
                    (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur))) ≤
            (1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
          let Φ := PhiStage p.c0 C_M C_fl C_rho (egloCS p q n) (egloCQ p q n) (egloL n)
            ((egloEClock p n j) ^ ((6 : ℝ) / 5)) (certStageOfStep n j).1
          have hΦNN : 0 ≤ Φ := by
            dsimp only [Φ]; unfold PhiStage
            have := (egloCS_ge_one p q hn3 |> le_trans zero_le_one)
            have := (egloCQ_pos p q (n := n) (by omega)).le
            have := (egloEClock_pos p n j).le; positivity
          have hDom : (K_ref ^ 2 * (534528000000 : ℝ)) * (egloL n * Φ) ≤
              (1 / 64 : ℝ) * p.c0 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
            have hEq := charEnergyStage_pointwise_Qhat_dominance (by omega : 2 ≤ n)
              (c0 := p.c0) (CM := C_M) (Cfl := C_fl) (Crho := C_rho) (cS := egloCS p q n)
              (ePow := (egloEClock p n j) ^ ((6 : ℝ) / 5)) (certStageOfStep n j).1
            have hPowCM : (4 * C_M / p.c0) ^ (certStageOfStep n j).1 ≤ (4 * C_M / p.c0) ^ 10594 :=
              pow_le_pow_right₀ hRatioCM (certStageOfStep n j).2.le
            have hL9 : egloL n ≤ (egloL n) ^ 9 := le_self_pow₀ hLGe1 (by norm_num)
            have hInvL9 : (4 * C_fl / p.c0) / (egloL n) ^ 9 ≤ (4 * C_fl / p.c0) / egloL n :=
              div_le_div_of_nonneg_left (by positivity) hLPos hL9
            have hBrack : (4 * C_fl / p.c0) / (egloL n) ^ 9 + (4 * C_rho / p.c0 ^ 2) / egloL n ≤
                (4 * C_fl / p.c0 + 4 * C_rho / p.c0 ^ 2) / egloL n := by
              rw [add_div]; exact add_le_add hInvL9 le_rfl
            have hProd : (4 * C_M / p.c0) ^ (certStageOfStep n j).1 *
                  ((4 * C_fl / p.c0) / (egloL n) ^ 9 + (4 * C_rho / p.c0 ^ 2) / egloL n) ≤
                ((4 * C_M / p.c0) ^ 10594 * (4 * C_fl / p.c0 + 4 * C_rho / p.c0 ^ 2)) / egloL n := by
              have hC0' : 0 ≤ (4 * C_fl / p.c0) / (egloL n) ^ 9 + (4 * C_rho / p.c0 ^ 2) / egloL n := by positivity
              have hB0 : 0 ≤ (4 * C_M / p.c0) ^ 10594 :=
                pow_nonneg (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hCM.le) hc0Pos.le) 10594
              calc (4 * C_M / p.c0) ^ (certStageOfStep n j).1 *
                    ((4 * C_fl / p.c0) / (egloL n) ^ 9 + (4 * C_rho / p.c0 ^ 2) / egloL n)
                  ≤ (4 * C_M / p.c0) ^ 10594 * ((4 * C_fl / p.c0 + 4 * C_rho / p.c0 ^ 2) / egloL n) :=
                    mul_le_mul hPowCM hBrack hC0' hB0
                _ = ((4 * C_M / p.c0) ^ 10594 * (4 * C_fl / p.c0 + 4 * C_rho / p.c0 ^ 2)) / egloL n :=
                    (mul_div_assoc _ _ _).symm
            have hCLe : (K_ref ^ 2 * (534528000000 : ℝ)) *
                  (((4 * C_M / p.c0) ^ 10594 * (4 * C_fl / p.c0 + 4 * C_rho / p.c0 ^ 2)) / egloL n) ≤
                (1 / 64 : ℝ) * p.c0 := by
              rw [← mul_div_assoc, div_le_iff₀ hLPos]
              have hM := mul_le_mul_of_nonneg_left hCt2LeL (by positivity : 0 ≤ (1 / 64 : ℝ) * p.c0)
              have hEqC : (1 / 64 : ℝ) * p.c0 * C_t2 =
                  (K_ref ^ 2 * (534528000000 : ℝ)) * ((4 * C_M / p.c0) ^ 10594 * (4 * C_fl / p.c0 + 4 * C_rho / p.c0 ^ 2)) := by
                dsimp only [C_t2]; field_simp [hc0Pos.ne'] <;> ring
              linarith only [hM, hEqC]
            have hLΦ : egloL n * Φ = (4 * C_M / p.c0) ^ (certStageOfStep n j).1 *
                ((4 * C_fl / p.c0) / (egloL n) ^ 9 + (4 * C_rho / p.c0 ^ 2) / egloL n) *
                (egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := hEq
            rw [hLΦ, ← mul_assoc]
            have hQENN : 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
              mul_nonneg (egloCQ_pos p q (n := n) (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le _)
            have hStep1 := mul_le_mul_of_nonneg_right
              (le_trans (mul_le_mul_of_nonneg_left hProd (by positivity)) hCLe) hQENN
            linarith only [hStep1]
          have hBdyDom : (K_ref ^ 2 * (640000 / c_beta) * (320000 : ℝ) * (192 * Real.sqrt (26 * K_bdy))) *
              (Real.log (n : ℝ) / Real.sqrt (m : ℝ)) ≤ (1 / 64 : ℝ) * p.c0 := by
            have hSqrtMGe : (n : ℝ) ^ (p.eta1 / 6) ≤ Real.sqrt (m : ℝ) := by
              have h1 := Real.sqrt_le_sqrt hMGePow
              have h2 : Real.sqrt ((n : ℝ) ^ (p.eta1 / 3)) = (n : ℝ) ^ (p.eta1 / 6) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnPos.le]; congr 1; ring
              linarith only [h1, h2]
            have hSqrtMPos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
            have hBdy1 := hNbdy_t2 n hnBdyT2
            rw [pow_one] at hBdy1
            have hDiv : C_bdy_t2 * Real.log (n : ℝ) / Real.sqrt (m : ℝ) ≤ 1 := by
              rw [div_le_one hSqrtMPos]; exact le_trans hBdy1 hSqrtMGe
            have hM := mul_le_mul_of_nonneg_left hDiv (by positivity : 0 ≤ (1 / 64 : ℝ) * p.c0)
            have hEqB : (1 / 64 : ℝ) * p.c0 * (C_bdy_t2 * Real.log (n : ℝ) / Real.sqrt (m : ℝ)) =
                (K_ref ^ 2 * (640000 / c_beta) * (320000 : ℝ) * (192 * Real.sqrt (26 * K_bdy))) *
                  (Real.log (n : ℝ) / Real.sqrt (m : ℝ)) := by
              dsimp only [C_bdy_t2]; field_simp [hc0Pos.ne', hSqrtMPos.ne'] <;> ring
            linarith only [hM, hEqB]
          have hPerS : ∀ σ₃ : Band1StateSig p.R0,
              (∑ c₂ ∈ spec.A_cur j,
                (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                  (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                    (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                        certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                      |∑ ij : Fin m × Fin m,
                        egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B.1 *
                          (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| *
                      (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur))) ≤
              ((1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur) *
                band1SigProbStep M_dir n j B.1.cell σ₃ := fun σ₃ => by
            have hT2H := t2Hat_err_le_of_charEnergyInt p hn3 M_dir RB2 D₀ hM hRB2Pos hLogGe2 hMLeN hRB2Ratio
              jF hj st hCareaDivHalf hcBetaPos (egloCQ_pos p q (n := n) (by omega)).le hΦNN
              (mul_nonneg (hSigNN σ₃) hqCurPos.le) hAreaHalf (fun c => hBetaLo j hj c)
              (fun c hc => by have h := hOpenLoAll (Fin.last j) c hc; rwa [hPtJ] at h)
              B.1 a isIm
              (fun c₂ hc₂ ij => by
                have hc2Prop := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hj hc₂
                have h := eglo_not_egloQHat_micro_le p hn M_dir RB2 D₀ jF (pathPrefix ω jF) hNotQHatJ
                  c₂ hc2Prop.1 hc2Prop.2.2.1 hc2Prop.2.2.2 ij.1 ij.2 a isIm
                dsimp only at h; rwa [hPtJ] at h)
              (hChar.hChar j hj ω hjI a isIm)
            dsimp only at hT2H
            refine le_trans hT2H ?_
            have hFac : 0 ≤ (Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur) := by
              have := (egloScaleB_pos n m).le; have := hSigNN σ₃; positivity
            have hM1 := mul_le_mul_of_nonneg_right hDom hFac
            have hM2 := mul_le_mul_of_nonneg_right hBdyDom
              (show 0 ≤ (Real.log (n : ℝ) / (n : ℝ)) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) *
                  egloScaleB n m * (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur) by
                have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le
                have := (egloScaleB_pos n m).le; have := hSigNN σ₃; positivity)
            dsimp only [K_ref, K_bdy, m] at hM1 hM2 ⊢
            linarith only [hM1, hM2,
              show (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 2 * (534528000000 : ℝ)) *
                  (Real.log (n : ℝ) / (n : ℝ)) * (egloL n * Φ) * egloScaleB n (egloMicroGridM p n) *
                  (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur) =
                ((((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 2 * (534528000000 : ℝ)) * (egloL n * Φ)) *
                  ((Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n (egloMicroGridM p n) *
                    (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur)) by ring,
              show (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 2 * (640000 / c_beta) * (320000 : ℝ) *
                    (192 * Real.sqrt (26 * ((35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1) : ℕ) : ℝ)))) *
                  (Real.log (n : ℝ) / Real.sqrt (egloMicroGridM p n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) *
                  egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n (egloMicroGridM p n) *
                  (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur) =
                ((((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 2 * (640000 / c_beta) * (320000 : ℝ) *
                    (192 * Real.sqrt (26 * ((35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1) : ℕ) : ℝ)))) *
                  (Real.log (n : ℝ) / Real.sqrt (egloMicroGridM p n : ℝ))) *
                ((Real.log (n : ℝ) / (n : ℝ)) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) *
                  egloScaleB n (egloMicroGridM p n) * (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur)) by ring,
              show ((1 / 64 : ℝ) * p.c0 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5)) *
                  ((Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n (egloMicroGridM p n) *
                    (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur)) +
                ((1 / 64 : ℝ) * p.c0) * ((Real.log (n : ℝ) / (n : ℝ)) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) *
                  egloScaleB n (egloMicroGridM p n) * (band1SigProbStep M_dir n j B.1.cell σ₃ * qSl_cur)) =
                ((1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                  (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n (egloMicroGridM p n) * qSl_cur) *
                  band1SigProbStep M_dir n j B.1.cell σ₃ by ring]
          calc ∑ σ₃ : Band1StateSig p.R0, _
              ≤ ∑ σ₃ : Band1StateSig p.R0,
                  ((1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                    (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur) *
                    band1SigProbStep M_dir n j B.1.cell σ₃ := Finset.sum_le_sum fun σ₃ _ => hPerS σ₃
            _ = ((1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
                  (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur) *
                  (∑ σ₃ : Band1StateSig p.R0, band1SigProbStep M_dir n j B.1.cell σ₃) := (Finset.mul_sum _ _ _).symm
            _ ≤ _ := mul_le_of_le_one_right
                (by have := p.c0_pos.le; have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; have := (egloScaleB_pos n m).le; positivity)
                hSumSig1
        -- Term 5 (`quad_hat_err`): `≤ (1/32)` via `hB3`!
        have hT5 : (∑ σ₃ : Band1StateSig p.R0, ∑ c₂ ∈ spec.A_cur j,
              let Q2 := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
              let N2 := ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
              let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩
              (spec.pCell j c₂ / N2) * (|DQC2| / Q2) *
                (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                  (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                    egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B.1) *
                |egloQHat hn p.R0 M_dir hm D₀ st B.1 σ₃ a isIm|) ≤
            (1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
          have hEPowHi : (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) := by
            calc (egloEClock p n j) ^ ((6 : ℝ) / 5)
                ≤ ((n : ℝ) ^ (-(p.eta1 / 8))) ^ ((6 : ℝ) / 5) :=
                  Real.rpow_le_rpow (egloEClock_pos p n j).le (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by norm_num)
              _ = (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) := by rw [← Real.rpow_mul hnPos.le]; congr 1; ring
          have hCoeffC2 : (∑ c₂ ∈ spec.A_cur j,
                let Q2 := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                let N2 := ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩
                (spec.pCell j c₂ / N2) * (|DQC2| / Q2) *
                  (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                    (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                        certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                      egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B.1)) ≤
              (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := by
            have hPerC2 : ∀ c₂ ∈ spec.A_cur j,
                let Q2 := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                let N2 := ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩
                (spec.pCell j c₂ / N2) * (|DQC2| / Q2) *
                  (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                    (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                        certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                      egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B.1) ≤
                (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (640000 : ℝ) * (320000 : ℝ) * 24) *
                  (6 * (egloCQ p q n / c_beta) * ((n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1))) * (Real.log (n : ℝ) / (n : ℝ)) := by
              intro c₂ hc₂ Q2 N2 DQC2
              have hc2Prop := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hj hc₂
              have hLo2 := hOpenLoAll (Fin.last j) c₂ hc₂; rw [hPtJ] at hLo2
              have hQ2Pos : 0 < Q2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hLo2.2)
              have hC2Ne : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 :=
                fun h0 => hLo2.2 (by simp [Finset.card_eq_zero.mp h0])
              have hN2Pos : 0 < N2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
              have hp2N2 : spec.pCell j c₂ / N2 ≤ 640000 / ((n : ℝ) ^ 2) := by
                have hPC : spec.pCell j c₂ =
                    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂ *
                      polyArea p.R0 M_dir c₂ :=
                  unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n j) hc₂
                have hU := stage_cell_velocity_le (certStageOfStep n j) c₂
                have hAr := (abs_le.mp (hAreaHalf c₂ hc2Prop.1 hC2Ne).2).2
                have hAD : polyArea p.R0 M_dir c₂ / N2 ≤ 2 / ((n : ℝ) ^ 2) := by
                  rw [div_le_div_iff₀ hN2Pos (sq_pos_of_pos hnPos)]
                  have hUp : polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) / N2 ≤ 2 := by linarith only [hAr, hCareaDivHalf]
                  have := (div_le_iff₀ hN2Pos).mp hUp; linarith only [this]
                rw [hPC, mul_div_assoc]
                calc _ ≤ 160000 * (2 / ((n : ℝ) ^ 2)) :=
                      mul_le_mul hU hAD (div_nonneg (hAreaHalf c₂ hc2Prop.1 hC2Ne).1.le hN2Pos.le) (by norm_num)
                  _ ≤ 640000 / ((n : ℝ) ^ 2) := by
                      have hSq0 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
                      linarith only [hSq0, show 160000 * (2 / (n : ℝ) ^ 2) = 320000 * (1 / (n : ℝ) ^ 2) by ring,
                        show 640000 / (n : ℝ) ^ 2 = 640000 * (1 / (n : ℝ) ^ 2) by ring]
              have hDQC2Q2 : |DQC2| / Q2 ≤ 6 * (egloCQ p q n / c_beta) * ((n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1)) := by
                let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
                  (microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty
                have hSubSum : DQC2 = ∑ ij ∈ nonEmptySq, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩ := by
                  dsimp only [DQC2]; rw [← Finset.sum_subset (Finset.subset_univ nonEmptySq)]
                  intro ij _ hNot
                  have hEmp : microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ = ∅ := by
                    rw [← Finset.not_nonempty_iff_eq_empty]
                    exact fun hNE => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNE⟩)
                  unfold egloDeltaQTot egloDeltaQ egloQOpen stateLabeledOpenSet; simp [hEmp]
                let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂
                have hqHat2Pos : 0 < qHat2 := mul_pos (Finset.prod_pos fun _ _ => betaTotOf_band1ParamOfLoad_pos _) (Real.exp_pos _)
                have hAbsDQC2 : |DQC2| ≤ 3 * N2 * (egloCQ p q n / c_beta) * qHat2 * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
                  rw [hSubSum]
                  have h1 : |∑ ij ∈ nonEmptySq, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| ≤
                      (nonEmptySq.card : ℝ) *
                        ((egloCQ p q n / c_beta) * egloScaleB n m * qHat2 * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := by
                    calc |∑ ij ∈ nonEmptySq, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩|
                        ≤ ∑ ij ∈ nonEmptySq, |egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩| :=
                          Finset.abs_sum_le_sum_abs _ _
                      _ ≤ ∑ _ij ∈ nonEmptySq, ((egloCQ p q n / c_beta) * egloScaleB n m * qHat2 * (egloEClock p n j) ^ ((6 : ℝ) / 5)) :=
                          Finset.sum_le_sum fun ij _ => by
                            have h := hDQAll (Fin.last j) c₂ hc₂ ij
                            rw [hPtJ, Fin.val_last] at h
                            exact h
                      _ = (nonEmptySq.card : ℝ) *
                            ((egloCQ p q n / c_beta) * egloScaleB n m * qHat2 * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := by
                          rw [Finset.sum_const, nsmul_eq_mul]
                  have hSc : (nonEmptySq.card : ℝ) * egloScaleB n m ≤ 3 * N2 := by
                    have hSc0 := hScaleSumN c₂ hc2Prop.1 hc2Prop.2.1
                    have hCardEq : nonEmptySq.card =
                        ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
                          (microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty).card := by
                      congr 1
                    simpa only [← hCardEq] using hSc0
                  have hM := mul_le_mul_of_nonneg_right hSc
                    (show 0 ≤ (egloCQ p q n / c_beta) * qHat2 * (egloEClock p n j) ^ ((6 : ℝ) / 5) by
                      have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; positivity)
                  calc _ ≤ (nonEmptySq.card : ℝ) * ((egloCQ p q n / c_beta) * egloScaleB n m * qHat2 * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := h1
                    _ = ((nonEmptySq.card : ℝ) * egloScaleB n m) * ((egloCQ p q n / c_beta) * qHat2 * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := by ring
                    _ ≤ (3 * N2) * ((egloCQ p q n / c_beta) * qHat2 * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := hM
                    _ = 3 * N2 * (egloCQ p q n / c_beta) * qHat2 * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by ring
                rw [div_le_iff₀ hQ2Pos]
                have hStep2 := mul_le_mul_of_nonneg_left hLo2.1
                  (show 0 ≤ 6 * (egloCQ p q n / c_beta) * (egloEClock p n j) ^ ((6 : ℝ) / 5) by
                    have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; positivity)
                have hStep3 := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hEPowHi (show 0 ≤ 6 * (egloCQ p q n / c_beta) by have := (egloCQ_pos p q (n := n) (by omega)).le; positivity))
                  hQ2Pos.le
                exact le_trans (le_trans hAbsDQC2 (le_of_eq (by dsimp only [N2, qHat2]; rw [Fin.val_last]; ring))) (le_trans hStep2 hStep3)
              have hInnerC1 : (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                    (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                        certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                      egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B.1) ≤
                  ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (320000 : ℝ) * (24 * (n : ℝ) * Real.log (n : ℝ)) := by
                have hEach : ∀ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                    (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                        certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                      egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B.1 ≤
                    (320000 : ℝ) * (24 * (n : ℝ) * Real.log (n : ℝ)) := fun c₁ _ => by
                  have hRho := unifiedStepCellDensity_le hn hj.le c₁
                  have hT3Le := egloT3_le_24_sq_log hn3 hRB2Pos hm (M_dir := M_dir) c₁ c₂ B.1
                  calc _ ≤ (320000 / (n : ℝ)) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) :=
                        mul_le_mul (div_le_div_of_nonneg_right hRho hnPos.le) hT3Le (egloT3_nonneg hn p.R0 M_dir RB2 hm c₁ c₂ B.1) (by positivity)
                    _ = (320000 : ℝ) * (24 * (n : ℝ) * Real.log (n : ℝ)) := by field_simp [hnPos.ne'] <;> ring
                calc _ ≤ ∑ _c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ((320000 : ℝ) * (24 * (n : ℝ) * Real.log (n : ℝ))) :=
                      Finset.sum_le_sum hEach
                  _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
              calc _ ≤ (640000 / ((n : ℝ) ^ 2)) * (6 * (egloCQ p q n / c_beta) * ((n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1))) *
                    (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (320000 : ℝ) * (24 * (n : ℝ) * Real.log (n : ℝ))) :=
                    mul_le_mul (mul_le_mul hp2N2 hDQC2Q2 (by positivity) (by positivity)) hInnerC1
                      (Finset.sum_nonneg fun _ _ => mul_nonneg (div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ _ _ _) hnPos.le) (egloT3_nonneg hn p.R0 M_dir RB2 hm _ _ _))
                      (by have := (egloCQ_pos p q (n := n) (by omega)).le; positivity)
                _ = _ := by field_simp [hnPos.ne'] <;> ring
            have hActCard : ((spec.A_cur j).card : ℝ) ≤ ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card fun c hc => (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hj hc).1)
            have hB3M := mul_le_mul_of_nonneg_right hB3 (div_nonneg hLogPos.le hnPos.le)
            calc ∑ c₂ ∈ spec.A_cur j, _
                ≤ ((spec.A_cur j).card : ℝ) *
                    ((((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (640000 : ℝ) * (320000 : ℝ) * 24) *
                      (6 * (egloCQ p q n / c_beta) * ((n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1))) * (Real.log (n : ℝ) / (n : ℝ))) := by
                  rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hPerC2
              _ ≤ ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) *
                    ((((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (640000 : ℝ) * (320000 : ℝ) * 24) *
                      (6 * (egloCQ p q n / c_beta) * ((n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1))) * (Real.log (n : ℝ) / (n : ℝ))) :=
                  mul_le_mul_of_nonneg_right hActCard (by have := (egloCQ_pos p q (n := n) (by omega)).le; positivity)
              _ = (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 2 * (640000 : ℝ) * (320000 : ℝ) * 24) *
                    (6 * (egloCQ p q n / c_beta) * ((n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1))) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
              _ ≤ (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := hB3M
          have hFact : (∑ σ₃ : Band1StateSig p.R0, ∑ c₂ ∈ spec.A_cur j,
                let Q2 := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                let N2 := ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩
                (spec.pCell j c₂ / N2) * (|DQC2| / Q2) *
                  (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                    (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                        certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                      egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B.1) *
                  |egloQHat hn p.R0 M_dir hm D₀ st B.1 σ₃ a isIm|) =
              (∑ c₂ ∈ spec.A_cur j,
                let Q2 := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                let N2 := ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
                let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij.1, ij.2⟩
                (spec.pCell j c₂ / N2) * (|DQC2| / Q2) *
                  (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                    (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                        certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                      egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B.1)) *
              (∑ σ₃ : Band1StateSig p.R0, |egloQHat hn p.R0 M_dir hm D₀ st B.1 σ₃ a isIm|) := by
            rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          rw [hFact]
          calc _ ≤ ((1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ))) *
                (qSl_cur * (egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m)) :=
                mul_le_mul hCoeffC2 hSumQHat3 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by have := p.c0_pos.le; positivity)
            _ = _ := by ring
        -- Terms 6 & 7 (`ε_area * αAvg * |QHat3|` + `S_v.card * osc_alpha * (ln n / n)`): `≤ (1/32 + 1/32)`!
        have hαAvgLe :
            (if ((A.card : ℝ)) = 0 then 0 else
              (1 / (A.card : ℝ)) * ∑ v ∈ A,
                concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ))) ≤
            certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) := by
          split_ifs with h0
          · unfold certAlphaDiscDerivMax; positivity
          · have hCardPos : (0 : ℝ) < (A.card : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
            have hSum := Finset.sum_le_sum fun v (_ : v ∈ A) =>
              mul_le_mul_of_nonneg_right (concreteAlphaDiscDerivGen_le_const hn3 p.R0 M_dir RB2 hj.le v)
                (div_nonneg hLogPos.le hnPos.le)
            rw [Finset.sum_const, nsmul_eq_mul] at hSum
            have hM := mul_le_mul_of_nonneg_left hSum (one_div_nonneg.mpr hCardPos.le)
            calc _ ≤ (1 / (A.card : ℝ)) * ((A.card : ℝ) * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))) := hM
              _ = _ := by field_simp [hCardPos.ne'] <;> ring
        have hT6 : (∑ σ₃ : Band1StateSig p.R0,
              (C_area / (n : ℝ)) *
                (if ((A.card : ℝ)) = 0 then 0 else
                  (1 / (A.card : ℝ)) * ∑ v ∈ A,
                    concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ))) *
                |egloQHat hn p.R0 M_dir hm D₀ st B.1 σ₃ a isIm|) ≤
            (1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
          rw [← Finset.mul_sum]
          have hC1 : (C_area / (n : ℝ)) *
                (if ((A.card : ℝ)) = 0 then 0 else
                  (1 / (A.card : ℝ)) * ∑ v ∈ A,
                    concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ))) ≤
              (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := by
            calc _ ≤ (C_area / (n : ℝ)) * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) :=
                  mul_le_mul_of_nonneg_left hαAvgLe (div_nonneg hCarea hnPos.le)
              _ = ((C_area / (n : ℝ)) * certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
              _ ≤ ((1 / 32 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) :=
                  mul_le_mul_of_nonneg_right hB6a (div_nonneg hLogPos.le hnPos.le)
          calc _ ≤ ((1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ))) *
                (qSl_cur * (egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m)) :=
                mul_le_mul hC1 hSumQHat3 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by have := p.c0_pos.le; positivity)
            _ = _ := by ring
        have hT7 : (∑ σ₃ : Band1StateSig p.R0,
              ((stateLabeledOpenSet st A σ₃).card : ℝ) * osc_alpha * (Real.log (n : ℝ) / (n : ℝ))) ≤
            (1 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur := by
          have hCardTot : (∑ σ₃ : Band1StateSig p.R0, ((stateLabeledOpenSet st A σ₃).card : ℝ)) =
              ((st.openSet ∩ A).card : ℝ) := by exact_mod_cast (sum_card_stateLabeledOpenSet st A)
          have hOB : ((st.openSet ∩ A).card : ℝ) ≤ 2 * egloScaleB n m * qSl_cur :=
            (div_le_iff₀ hqCurPos).mp hOpenCur |> fun h => by linarith only [h]
          have hB6bj := le_trans hB6b (mul_le_mul_of_nonneg_left hEMono (by have := p.c0_pos.le; have := (egloCQ_pos p q (n := n) (by omega)).le; positivity))
          calc (∑ σ₃ : Band1StateSig p.R0, ((stateLabeledOpenSet st A σ₃).card : ℝ) * osc_alpha * (Real.log (n : ℝ) / (n : ℝ)))
              = (∑ σ₃ : Band1StateSig p.R0, ((stateLabeledOpenSet st A σ₃).card : ℝ)) * (osc_alpha * (Real.log (n : ℝ) / (n : ℝ))) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = ((st.openSet ∩ A).card : ℝ) * (osc_alpha * (Real.log (n : ℝ) / (n : ℝ))) := by rw [hCardTot]
            _ ≤ (2 * egloScaleB n m * qSl_cur) * (osc_alpha * (Real.log (n : ℝ) / (n : ℝ))) :=
                mul_le_mul_of_nonneg_right hOB (by positivity)
            _ = (2 * osc_alpha) * ((Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * qSl_cur) := by ring
            _ ≤ ((1 / 32 : ℝ) * p.c0 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5)) *
                  ((Real.log (n : ℝ) / (n : ℝ)) * egloScaleB n m * qSl_cur) :=
                mul_le_mul_of_nonneg_right hB6bj (by have := (egloScaleB_pos n m).le; positivity)
            _ = _ := by ring
        have hSumAll := Finset.sum_le_sum fun σ₃ (_ : σ₃ ∈ Finset.univ) => hPerSig σ₃
        simp only [Finset.sum_add_distrib] at hSumAll
        exact le_trans hSumAll
          (le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4) hT5) hT6) hT7)
            (le_of_eq (by ring)))
      -- Divide by `qSl_next` using `qSl_cur / qSl_next ≤ 2` (`7 / 32 * 2 = 7 / 16`!):
      have hDiv := mul_le_mul_of_nonneg_left hDecompSum (one_div_nonneg.mpr hqNextPos.le)
      calc (1 / qSl_next) * _
          ≤ (1 / qSl_next) * ((7 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl_cur) := hDiv
        _ = (qSl_cur / qSl_next) * ((7 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) := by ring
        _ ≤ 2 * ((7 / 32 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) :=
            mul_le_mul_of_nonneg_right hStepB.2
              (by have := p.c0_pos.le; have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; have := (egloScaleB_pos n m).le; positivity)
        _ = (7 / 16 : ℝ) * p.c0 * egloCQ p q n * (Real.log (n : ℝ) / (n : ℝ)) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m := by ring)
  -- Convert `K_hat ≤ 2 * D₀² * K_ref * n²` to `egloQHatTailBound`!
  refine le_trans hMain ?_
  have hCardLive : (Fintype.card (LiveMicroCellIdx p.R0 M_dir m) : ℝ) ≤
      ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * ((n : ℝ) ^ 2) := by
    have hInj : Function.Injective (fun B : LiveMicroCellIdx p.R0 M_dir m =>
        ((⟨B.1.cell, liveMicroCellIdx_cell_mem B⟩ : { c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir }), B.1.ix, B.1.iy)) := by
      intro B₁ B₂ hEq
      have h1 := congrArg (fun x => x.1.1) hEq
      have h2 := congrArg (fun x => x.2.1) hEq
      have h3 := congrArg (fun x => x.2.2) hEq
      cases B₁ with | mk m1 _ =>
      cases B₂ with | mk m2 _ =>
      cases m1; cases m2; dsimp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl
    have hC := Fintype.card_le_of_injective _ hInj
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hC
    have hNat : Fintype.card (LiveMicroCellIdx p.R0 M_dir m) ≤ (paperRefinedCellFinset p.R0 M_dir).card * n ^ 2 := by
      calc Fintype.card (LiveMicroCellIdx p.R0 M_dir m)
          = (liveMicroCellFinset p.R0 M_dir m).card := Fintype.card_coe _
        _ ≤ (paperRefinedCellFinset p.R0 M_dir).card * (m * m) := hC
        _ ≤ (paperRefinedCellFinset p.R0 M_dir).card * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hMLeN hMLeN)
        _ = (paperRefinedCellFinset p.R0 M_dir).card * n ^ 2 := by ring
    exact_mod_cast hNat
  have hCardChar : (Fintype.card (NonTrivCharIdx D₀) : ℝ) ≤ (D₀ : ℝ) ^ 2 := by
    have hNat : Fintype.card (NonTrivCharIdx D₀) ≤ D₀ * D₀ := by
      unfold NonTrivCharIdx; rw [Fintype.card_coe]; unfold nonTrivCharFinset
      calc ((Finset.range D₀ ×ˢ Finset.range D₀).filter _).card
          ≤ (Finset.range D₀ ×ˢ Finset.range D₀).card := Finset.card_filter_le _ _
        _ = D₀ * D₀ := by rw [Finset.card_product, Finset.card_range]
    have hR : (Fintype.card (NonTrivCharIdx D₀) : ℝ) ≤ ((D₀ * D₀ : ℕ) : ℝ) := by exact_mod_cast hNat
    simpa only [Nat.cast_mul, sq] using hR
  have hKHatLe : (Fintype.card (LiveMicroCellIdx p.R0 M_dir m) : ℝ) * (Fintype.card (NonTrivCharIdx D₀) : ℝ) * 2 ≤
      2 * ((D₀ : ℝ) ^ 2) * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * ((n : ℝ) ^ 2) := by
    have h1 := mul_le_mul hCardLive hCardChar (Nat.cast_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 2)
    exact le_trans h2 (le_of_eq (by ring))
  unfold egloQHatTailBound
  refine add_le_add ?_ ?_
  · calc 2 * ((Fintype.card (LiveMicroCellIdx p.R0 M_dir m) : ℝ) *
            (Fintype.card (NonTrivCharIdx D₀) : ℝ) * 2) *
          (Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F)
        = (2 * ((Fintype.card (LiveMicroCellIdx p.R0 M_dir m) : ℝ) *
            (Fintype.card (NonTrivCharIdx D₀) : ℝ) * 2)) *
            ((Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F)) := by ring
      _ ≤ (2 * (2 * ((D₀ : ℝ) ^ 2) * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * ((n : ℝ) ^ 2))) *
            ((Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKHatLe (by norm_num : (0 : ℝ) ≤ 2))
            (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Band1StateSig p.R0))) (Real.exp_pos (-R_F)).le)
      _ = _ := by dsimp only [R_F]; ring
  · dsimp only [L_ch]
    have hNp : (N : ℝ) * (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2))) ≤ 4 * (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
      have h1 := mul_le_mul_of_nonneg_right hNLe2n (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_pos (-((Real.log (n : ℝ)) ^ 2))).le)
      exact le_trans h1 (le_of_eq (by ring))
    have hM := mul_le_mul (mul_le_mul_of_nonneg_right hKHatLe (Nat.cast_nonneg (α := ℝ) (Fintype.card (Band1StateSig p.R0))))
      hNp (by positivity) (by positivity)
    exact le_trans hM (le_of_eq (by ring))

/-! ### 5. Master `ruleGloFullActual` Definition, Deterministic Obligations & Complete `I_glo` Tail -/

/-- **COMPLETE ACTUAL `I_glo` STOPPING RULE (`ruleGloFullActual`)**:
    Combines all 5 `ruleGloActual` components (`ruleGloBand1ODE`, `ruleGloBand1LineOpenTrack`,
    `ruleGloEgloQ`, `ruleGloEgloQHat`, `ruleGloEgloRSWithOsc`) PLUS `ruleGloBand1LiveSubstOpen`! -/
noncomputable def ruleGloFullActual {n : ℕ} (hn : 0 < n) (M_dir RB2 D₀ : ℕ)
    (q : certScheduleBaseActual.DEMParams) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))) :=
  let p := certScheduleBaseActual
  orFailureRule
    (ruleGloActual p hn M_dir RB2 D₀ ((n : ℝ) ^ ((3 / 4 : ℝ))) (egloCQ p q n)
      (ruleGloEgloRSWithOsc p hn M_dir RB2 D₀ (egloCR n) (egloCS p q n)))
    (ruleGloBand1LiveSubstOpen hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1)

/-- **DETERMINISTIC DISCHARGE OF ALL `ConcretePaperFullFourTails` OBLIGATIONS FROM `¬ ruleGloFullActual`**:
    For all `n ≥ N_det`, `¬ ruleGloFullActual` deterministically implies:
    1. `¬ ruleGloCore`,
    2. `¬ ruleGloOpenLower spec concreteEmptyThresh` (`hTrackImpliesNoEmpty`),
    3. `¬ ruleGloBand1Slack spec` (`hTrackImpliesSlack`),
    4. `¬ ruleGloTargetLeOne spec` (`hTrackImpliesTarget`)! -/
theorem exists_N_gloFull_deterministic
    {M_dir D₀ : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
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
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c) :
    let p := certScheduleBaseActual
    ∃ N_det : ℕ, 3 ≤ N_det ∧ ∀ n ≥ N_det, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
        (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
        ¬ ruleGloFullActual hn M_dir RB2 D₀ q k pref →
          ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k pref ∧
          ¬ ruleGloOpenLower spec concreteEmptyThresh k pref ∧
          ¬ ruleGloBand1Slack spec k pref ∧
          ¬ ruleGloTargetLeOne spec k pref := by
  intro p
  obtain ⟨N_core, hNcore3, hCoreCal⟩ := exists_N_gloCore_calibration_gen p certScheduleBaseActual_T le_rfl hM hDiv80k hMSize q
  obtain ⟨_, _, N_base, hNbase3, hBase⟩ := exists_N_band2_base_invariants p.R0 M_dir p.R0_pos hM hDiv80k hMSize
    p.C0_pos.le p.eta1_pos.le hNqSl3 (fun n hnGe hn c hcLive k hkN hkEx => by
      simpa only [certScheduleBaseActual_uMax] using hQSlLive n hnGe hn c hcLive k hkN hkEx)
  refine ⟨max N_core N_base, le_trans hNcore3 (le_max_left _ _), fun n hnGe hn => ?_⟩
  intro RB2 spec k pref hNotFull
  have hnCore : N_core ≤ n := le_trans (le_max_left _ _) hnGe
  have hnBase : N_base ≤ n := le_trans (le_max_right _ _) hnGe
  have hn3 : 3 ≤ n := le_trans hNcore3 hnCore
  rcases hCoreCal n hnCore hn with ⟨hScaleSum, hBetaLo, hTolCal⟩
  rcases hBase n hnBase hn with ⟨_, hAct, hTgtLt1, hLineSum, _⟩
  have hNotAct : ¬ ruleGloActual p hn M_dir RB2 D₀ ((n : ℝ) ^ ((3 / 4 : ℝ))) (egloCQ p q n)
      (ruleGloEgloRSWithOsc p hn M_dir RB2 D₀ (egloCR n) (egloCS p q n)) k pref :=
    fun h => hNotFull (Or.inl h)
  have hNotCore : ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k pref :=
    not_ruleGloCore_of_not_gloActual p hn M_dir RB2 D₀ (egloCQ_pos p q (n := n) (by omega)).le _
      hScaleSum hBetaLo hTolCal k pref hNotAct
  have hNotEmpty : ¬ ruleGloOpenLower spec concreteEmptyThresh k pref :=
    not_ruleGloOpenLower_of_not_gloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      (fun j hj c hc => (hAct j hj c hc).2.2) k pref hNotCore
  have hNotSlack : ¬ ruleGloBand1Slack spec k pref :=
    not_ruleGloBand1Slack_of_not_gloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      (fun j hj c hc => (hAct j hj c hc).2.2) hTgtLt1 hLineSum k pref hNotCore
  have hNotTarget : ¬ ruleGloTargetLeOne spec k pref := by
    rintro ⟨hkLt, l, _, hGt⟩
    exact not_lt_of_ge (hTgtLt1 k.1 hkLt l).le hGt
  exact ⟨hNotCore, hNotEmpty, hNotSlack, hNotTarget⟩

set_option maxHeartbeats 1200000 in
/-- **MASTER COMPLETE ACTUAL `I_glo` FIRST-FAILURE TAIL (`concretePaperSpecFull_gloFull_tail_discharged`)**:
    First fixes `M_osc2` (independent of `n`), then for EVERY `M_dir ≥ M_osc2` (`80000 ∣ M_dir`,
    `2 * certBandOscConst ≤ certEpsDir * M_dir`), `0 < D₀`, and `n`-independent `(C_stk, A_stk, C_M, C_fl, C_rho)`,
    discharges ALL SIX components of `ruleGloFullActual` (`ruleGloBand1ODE`, `ruleGloBand1LineOpenTrack`,
    `ruleGloBand1LiveSubstOpen`, `ruleGloEgloQ`, `ruleGloEgloQHat`, `ruleGloEgloRSWithOsc`) directly on
    `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` with explicit vanishing bound
    `gloFullTailBound certScheduleBaseActual M_dir D₀ n → 0`! -/
theorem concretePaperSpecFull_gloFull_tail_discharged :
    let p := certScheduleBaseActual
    ∃ M_osc2 : ℕ, 0 < M_osc2 ∧
      ∀ {M_dir D₀ : ℕ}, M_osc2 ≤ M_dir → 80000 ∣ M_dir → 0 < D₀ →
        2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ) →
        ∀ (q : p.DEMParams) {N_qSl : ℕ}, 3 ≤ N_qSl →
        (∀ n ≥ N_qSl, ∀ (hn : 0 < n),
          let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
          ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
            ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
              Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
                concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c) →
        ∀ (C_stk : ℝ), 0 ≤ C_stk → ∀ (A_stk : ℕ),
        ∀ (C_M C_fl C_rho : ℝ), 0 < C_M → 1 ≤ 4 * C_M / p.c0 → 0 < C_fl → 0 < C_rho →
        ∃ N_glo : ℕ, 3 ≤ N_glo ∧ ∀ n ≥ N_glo, ∀ (hn3 : 3 ≤ n),
          let hn : 0 < n := by omega
          let N := Nat.floor (certMass * (n : ℝ))
          let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
          let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
          let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
          ∀ (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
            (∀ k pref, ¬ rStop k pref → ¬ ruleGloFullActual hn M_dir RB2 D₀ q k pref) →
            (∀ k pref, ¬ rStop k pref → ¬ ruleExtActual hn p.R0 M_dir RB2 p.C0 p.eta1 rExtExtra k pref) →
            EgloRSDepth1StkBound hn3 M_dir RB2 D₀ C_stk A_stk rStop →
            EgloQHatCharEnergyBound hn3 M_dir RB2 D₀ q C_M C_fl C_rho rStop →
            μ.probOf (fun ω =>
                prefixStop (ruleGloFullActual hn M_dir RB2 D₀ q) ω ≤ N ∧
                prefixStop (ruleGloFullActual hn M_dir RB2 D₀ q) ω ≤ prefixStop rStop ω) ≤
              gloFullTailBound p M_dir D₀ n := by
  intro p
  obtain ⟨M_osc2, hMosc2Pos, hQAll⟩ := concretePaperSpecFull_egloQ_tail_discharged
  refine ⟨M_osc2, hMosc2Pos, fun {M_dir D₀} hMGe hDiv80k hD₀ hMSize q {N_qSl} hNqSl3 hQSlLive
      C_stk hCstk A_stk C_M C_fl C_rho hCM hRatioCM hCfl hCrho => ?_⟩
  have hM : 0 < M_dir := lt_of_lt_of_le hMosc2Pos hMGe
  obtain ⟨N_det, hNdet3, hDet⟩ := exists_N_gloFull_deterministic (D₀ := D₀) hM hDiv80k hMSize q hNqSl3 hQSlLive
  obtain ⟨N_ode, _, hODE⟩ := exists_N_band1ODE_tail_gen p hM hDiv80k hMSize
  obtain ⟨N_line, _, hLine⟩ := exists_N_band1LineOpenTrack_tail_gen p certScheduleBaseActual_eps0 certScheduleBaseActual_uMax
    (by simpa only [certScheduleBaseActual_uMax] using certScheduleBaseActual_band2_budget_sharp)
    hM hDiv80k hMSize hNqSl3 (fun n hnGe hn c hcLive k hkN hkEx => by
      have h := hQSlLive n hnGe hn c hcLive k hkN hkEx
      dsimp only [p] at h
      rwa [certScheduleBaseActual_uMax] at h)
  obtain ⟨N_Q, _, hQ⟩ := hQAll hMGe hDiv80k hD₀ hMSize q hNqSl3 hQSlLive C_stk hCstk A_stk
  obtain ⟨N_QHat, _, hQHat⟩ := concretePaperSpecFull_egloQHat_tail_discharged hM hDiv80k hD₀ hMSize q
    hNqSl3 hQSlLive C_stk hCstk A_stk C_M C_fl C_rho hCM hRatioCM hCfl hCrho
  obtain ⟨N_RS, _, hRS⟩ := concretePaperSpecFull_egloRSWithOsc_tail_discharged hM hDiv80k hD₀ hMSize q
    hNqSl3 hQSlLive C_stk hCstk A_stk
  obtain ⟨N_dY, _, hNdY⟩ := exists_N_const_mul_log_pow_le_rpow (C := C_stk) (δ := p.eta1 / 8)
    (div_pos p.eta1_pos (by norm_num)) (A_stk + 3)
  let N_glo : ℕ := max N_det (max (max N_ode N_line) (max (max N_Q N_QHat) (max N_RS N_dY)))
  refine ⟨N_glo, le_trans hNdet3 (le_max_left _ _), fun n hnGe hn3 => ?_⟩
  have hn : 0 < n := by omega
  have hnDet : N_det ≤ n := le_trans (le_max_left _ _) hnGe
  have hnOde : N_ode ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe))
  have hnLine : N_line ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe))
  have hnQ : N_Q ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnQHat : N_QHat ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnRS : N_RS ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnDY : N_dY ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  intro hn' N RB2 spec μ rExtExtra rStop hCovFull hCovExt hStk hChar
  -- Unpack all sub-rule coverages from `hCovFull` and `hCovExt`:
  have hCovCore : ∀ k pref, ¬ rStop k pref → ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k pref :=
    fun k pref hN => (hDet n hnDet hn k pref (hCovFull k pref hN)).1
  have hCovEmpty : ∀ k pref, ¬ rStop k pref → ¬ ruleGloOpenLower spec concreteEmptyThresh k pref :=
    fun k pref hN => (hDet n hnDet hn k pref (hCovFull k pref hN)).2.1
  have hCovSlack : ∀ k pref, ¬ rStop k pref → ¬ ruleGloBand1Slack spec k pref :=
    fun k pref hN => (hDet n hnDet hn k pref (hCovFull k pref hN)).2.2.1
  have hCovSubst : ∀ k pref, ¬ rStop k pref → ¬ ruleGloBand1LiveSubstOpen hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k pref :=
    fun k pref hN h => hCovFull k pref hN (Or.inr h)
  have hCovQ : ∀ k pref, ¬ rStop k pref → ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) k pref :=
    fun k pref hN h => hCovFull k pref hN (Or.inl (Or.inr (Or.inr (Or.inl h))))
  have hCovQHat : ∀ k pref, ¬ rStop k pref → ¬ ruleGloEgloQHat p hn M_dir RB2 D₀ (egloCQ p q n) k pref :=
    fun k pref hN h => hCovFull k pref hN (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hCovRS : ∀ k pref, ¬ rStop k pref → ¬ ruleGloEgloRSWithOsc p hn M_dir RB2 D₀ (egloCR n) (egloCS p q n) k pref :=
    fun k pref hN h => hCovFull k pref hN (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  -- (1) Band-1 ODE tail:
  have hT1 := hODE n hnOde hn rStop hCovEmpty hCovSlack
  -- (2) Band-1 LineOpenTrack + LiveSubstOpen tails via `hLine`:
  let δ_Y : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * ((n : ℝ) ^ (-(p.eta1 / 8)))
  have hδY0 : 0 ≤ δ_Y := by dsimp only [δ_Y]; positivity
  have hδYCal : (n : ℝ) * δ_Y ≤ 1 / (Real.log (n : ℝ)) ^ 2 := by
    have hD := hNdY n hnDY
    rw [le_div_iff₀ (sq_pos_of_pos hLogPos)]
    have hEq : (n : ℝ) * δ_Y * (Real.log (n : ℝ)) ^ 2 =
        (C_stk * (Real.log (n : ℝ)) ^ (A_stk + 3)) / ((n : ℝ) ^ (p.eta1 / 8)) := by
      dsimp only [δ_Y]
      rw [Real.rpow_neg hnPos.le, pow_add, show (Real.log (n : ℝ)) ^ 3 = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 2 by ring]
      field_simp [hnPos.ne', (Real.rpow_pos_of_pos hnPos _).ne'] <;> ring
    rw [hEq, div_le_one (Real.rpow_pos_of_pos hnPos _)]
    exact hD
  have hPtY : ∀ (j : ℕ) (hj : j < N) (ω), j < prefixStop rStop ω →
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      ∀ u ∈ st.openSet,
        |band3DelProb spec j st u -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_Y := by
    intro j hj ω hjI st u hu
    have hB3 := hStk.hB3Pt j hj ω hjI u hu
    have hE := (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1
    exact le_trans hB3 (mul_le_mul_of_nonneg_left hE (by positivity))
  have hT2Both := hLine n hnLine hn rStop δ_Y hδY0 hδYCal
    hCovCore hCovSubst
    (fun k pref hN h => hCovExt k pref hN (Or.inr (Or.inr (Or.inl h))))
    (fun k pref hN h => hCovExt k pref hN (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    (fun k pref hN h => hCovExt k pref hN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    (fun k pref hN h => hCovExt k pref hN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    (fun k pref hN h => hCovExt k pref hN (Or.inl h))
    (fun k pref hN h => hCovExt k pref hN (Or.inr (Or.inl (Or.inl h))))
    hPtY
  -- (3) `ruleGloEgloQ` tail:
  have hT3 := hQ n hnQ hn3 rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk
  -- (4) `ruleGloEgloQHat` tail:
  have hT4 := hQHat n hnQHat hn3 rExtExtra rStop hCovCore hCovExt hCovQ hCovQHat hCovRS hStk hChar
  -- (5) `ruleGloEgloRSWithOsc` tail:
  have hT5 := hRS n hnRS hn3 rExtExtra rStop hCovCore hCovExt hCovQ hCovQHat hCovRS hStk
  -- Combine all 6 sub-tails via 5 applications of `probOf_prefixStop_or_firstFailure_le`!
  let rODE := ruleGloBand1ODE n p.R0 M_dir ((n : ℝ) ^ ((3 / 4 : ℝ)))
  let rLine := ruleGloBand1LineOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let rQ := ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n)
  let rQHat := ruleGloEgloQHat p hn M_dir RB2 D₀ (egloCQ p q n)
  let rRS := ruleGloEgloRSWithOsc p hn M_dir RB2 D₀ (egloCR n) (egloCS p q n)
  let rSub := ruleGloBand1LiveSubstOpen hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  have hU0 := probOf_prefixStop_or_firstFailure_le μ
    (orFailureRule rODE (orFailureRule rLine (orFailureRule rQ (orFailureRule rQHat rRS)))) rSub rStop
  have hU1 := probOf_prefixStop_or_firstFailure_le μ
    rODE (orFailureRule rLine (orFailureRule rQ (orFailureRule rQHat rRS))) rStop
  have hU2 := probOf_prefixStop_or_firstFailure_le μ
    rLine (orFailureRule rQ (orFailureRule rQHat rRS)) rStop
  have hU3 := probOf_prefixStop_or_firstFailure_le μ rQ (orFailureRule rQHat rRS) rStop
  have hU4 := probOf_prefixStop_or_firstFailure_le μ rQHat rRS rStop
  change μ.probOf (fun ω =>
      prefixStop (orFailureRule (orFailureRule rODE (orFailureRule rLine (orFailureRule rQ (orFailureRule rQHat rRS)))) rSub) ω ≤ N ∧
      prefixStop (orFailureRule (orFailureRule rODE (orFailureRule rLine (orFailureRule rQ (orFailureRule rQHat rRS)))) rSub) ω ≤ prefixStop rStop ω) ≤ _
  unfold gloFullTailBound
  have hT2a : μ.probOf (fun ω => prefixStop rLine ω ≤ N ∧ prefixStop rLine ω ≤ prefixStop rStop ω) ≤
      band1LineOpenTailBound p.R0 M_dir n := hT2Both.1
  have hT2b : μ.probOf (fun ω => prefixStop rSub ω ≤ N ∧ prefixStop rSub ω ≤ prefixStop rStop ω) ≤
      band1LineOpenTailBound p.R0 M_dir n := hT2Both.2
  have hT1' : μ.probOf (fun ω => prefixStop rODE ω ≤ N ∧ prefixStop rODE ω ≤ prefixStop rStop ω) ≤
      band1ODETailBound p.R0 M_dir n := hT1
  have hT3' : μ.probOf (fun ω => prefixStop rQ ω ≤ N ∧ prefixStop rQ ω ≤ prefixStop rStop ω) ≤
      egloQTailBound p M_dir n := hT3
  have hT4' : μ.probOf (fun ω => prefixStop rQHat ω ≤ N ∧ prefixStop rQHat ω ≤ prefixStop rStop ω) ≤
      egloQHatTailBound p M_dir D₀ n := hT4
  have hT5' : μ.probOf (fun ω => prefixStop rRS ω ≤ N ∧ prefixStop rRS ω ≤ prefixStop rStop ω) ≤
      egloRSWithOscTailBound p M_dir D₀ n := hT5
  linarith only [hU0, hU1, hU2, hU3, hU4, hT1', hT2a, hT2b, hT3', hT4', hT5']

end NoThreeInLine.Closure
