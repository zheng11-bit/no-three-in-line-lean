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
import NoThreeInLine.Closure.ConcreteGloRSTailR

/-!
# Concrete `I_glo` Triple-Residual Sub-Tails 6–7 (`S_k`, `Ŝ_k`) & Master `ruleGloEgloRSWithOsc` Discharge (`ConcreteGloRSTail`)

Completes the full 7-component first-failure tail discharge for `ruleGloEgloRSWithOsc`
directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` at
`certScheduleBaseActual` (`uMax = 165000`, `RB2 = ⌊n^{eta1}⌋`) with **ZERO `sorry`, ZERO
`native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Shared `S_k / Ŝ_k` Helpers** (`pathPrefix_eq_of_hist_eq`, `egloWhRho_stepExtPath_eq`,
   `egloWhRhoHat_stepExtPath_eq`, `eglo_openLo_of_not_core`, `eglo_pickC1_mul_qSl_le`,
   `eglo_pickC1_mul_openTripCard_div_le`, `eglo_whRho_cur_and_step_le`,
   `eglo_whRhoHat_cur_and_step_le`, `egloRSBnormS`, `egloRSAstepS`);
2. **Vanishing Tail Bounds** (`egloRSSTailBound → 0`, `egloRSSHatTailBound → 0`,
   `egloRSWithOscTailBound → 0`);
3. **Asymptotic Calibration for `S_k / Ŝ_k` (`exists_N_egloRS_S_calibrations`)**;
4. **Discharged Sub-Tails 6–7**:
   - `concretePaperSpecFull_egloS_tail_discharged` (`egloRSSTailBound → 0`),
   - `concretePaperSpecFull_egloSHat_tail_discharged` (`egloRSSHatTailBound → 0`);
5. **Master 7-Component Assembly (`concretePaperSpecFull_egloRSWithOsc_tail_discharged`)**:
   Combines all 7 sub-tails (`ruleExtBand1LiveOpen`, `ruleExtBand2CornerGrazingLive`,
   `ruleGloOscWeight`, `ruleGloEgloR`, `ruleGloEgloS`, `ruleGloEgloRHat`, `ruleGloEgloSHat`)
   into `μ.probOf (firstFailure rRSWithOsc ≤ N ∧ ≤ rStop) ≤ egloRSWithOscTailBound → 0`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Shared `S_k / Ŝ_k` Prefix, `egloWhRho`, Pick-Probability & Step-Size Utilities -/

lemma pathPrefix_eq_of_hist_eq {S : Type*} {N j : ℕ} (hj : j ≤ N)
    {ω₁ ω₂ : Fin (N + 1) → S}
    (hEq : (pathFiltration S N).hist j ω₁ = (pathFiltration S N).hist j ω₂) :
    pathPrefix ω₁ ⟨j, Nat.lt_succ_of_le hj⟩ = pathPrefix ω₂ ⟨j, Nat.lt_succ_of_le hj⟩ := by
  have hAg := agree_of_pathFiltration_eq hj hEq
  funext i
  unfold pathPrefix
  exact hAg ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) hj)⟩ (Nat.le_of_lt_succ i.2)

lemma egloWhRho_stepExtPath_eq {n N j m : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (hj : j < N)
    (ω₀ : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (s' : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
      (pathPrefix (stepExtPath ω₀ j s') ⟨j + 1, Nat.succ_lt_succ hj⟩) c₁ c₂ B₃ =
    egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
      (pathPrefix ω₀ ⟨j + 1, Nat.succ_lt_succ hj⟩) c₁ c₂ B₃ := by
  unfold egloWhRho
  refine Finset.sum_congr rfl fun t _ => ?_
  have hNe : ¬ (t.1 = j + 1) := by have := t.2; simp only [Fin.val_mk] at this; omega
  have hSt : pathPrefix (stepExtPath ω₀ j s') ⟨j + 1, Nat.succ_lt_succ hj⟩ ⟨t.1, Nat.lt_succ_of_lt t.2⟩ =
      pathPrefix ω₀ ⟨j + 1, Nat.succ_lt_succ hj⟩ ⟨t.1, Nat.lt_succ_of_lt t.2⟩ := by
    unfold pathPrefix stepExtPath; simp only [hNe, ↓reduceIte]
  simp only [hSt]

lemma egloWhRhoHat_stepExtPath_eq {n N j m : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (hj : j < N)
    (ω₀ : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (s' : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (a : NonTrivCharIdx D₀) (isIm : Bool) :
    egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
      (pathPrefix (stepExtPath ω₀ j s') ⟨j + 1, Nat.succ_lt_succ hj⟩) c₁ c₂ B₃ a isIm =
    egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
      (pathPrefix ω₀ ⟨j + 1, Nat.succ_lt_succ hj⟩) c₁ c₂ B₃ a isIm := by
  unfold egloWhRhoHat
  refine Finset.sum_congr rfl fun t _ => ?_
  have hNe : ¬ (t.1 = j + 1) := by have := t.2; simp only [Fin.val_mk] at this; omega
  have hSt : pathPrefix (stepExtPath ω₀ j s') ⟨j + 1, Nat.succ_lt_succ hj⟩ ⟨t.1, Nat.lt_succ_of_lt t.2⟩ =
      pathPrefix ω₀ ⟨j + 1, Nat.succ_lt_succ hj⟩ ⟨t.1, Nat.lt_succ_of_lt t.2⟩ := by
    unfold pathPrefix stepExtPath; simp only [hNe, ↓reduceIte]
  simp only [hSt]

/-- Extract `(1 / 2) * concreteQRef ≤ (st.openSet ∩ cellPts c).card` on active cells from `¬ ruleGloCore`. -/
lemma eglo_openLo_of_not_core {n R0 M_dir RB2 : ℕ} (hn : 0 < n)
    (C0 uMax eta1 : ℝ) {k : ℕ} (hk : k < Nat.floor (certMass * (n : ℝ)))
    (pref : Fin (k + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hNotCore : ¬ ruleGloCore hn R0 M_dir RB2 C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ pref) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := pref (Fin.last k)
    ∀ c ∈ spec.A_cur k,
      (1 / 2 : ℝ) * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c ≤
        ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
  intro spec st c hc
  have hNotMacro : ¬ ruleGloMacroOpenTrack hn R0 M_dir RB2 C0 uMax eta1 ⟨k, Nat.lt_succ_of_lt hk⟩ pref :=
    fun h => hNotCore (Or.inl h)
  have hAbs : |((st.openSet ∩ spec.cellPts c).card : ℝ) -
      concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c| ≤
      certGloCoreRelTol * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c := by
    by_contra hGt; push Not at hGt
    exact hNotMacro ⟨hk, c, hc, hGt⟩
  have hQRefNN : 0 ≤ concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c := by
    unfold concreteQRef concreteQRefGen concreteQHatGen
    refine mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ?_ (Real.exp_pos _).le)
    exact Finset.prod_nonneg fun d _ => (betaTotOf_band1ParamOfLoad_pos _).le
  have hTol := certGloCoreRelTol_le_quarter
  change |((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) -
      concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c| ≤
      certGloCoreRelTol * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c at hAbs
  have hLo := (abs_le.mp hAbs).1
  nlinarith only [hLo, hTol, hQRefNN]

/-- Uniform bound `pickC1 * qSl(j, c₁) ≤ (4 * 160000 / c_beta) / n²` for any cell `c₁`. -/
lemma eglo_pickC1_mul_qSl_le {n j R0 M_dir RB2 : ℕ} (hn : 0 < n)
    (C0 uMax eta1 : ℝ) (hj : j < Nat.floor (certMass * (n : ℝ)))
    {c_beta : ℝ} (hcBetaPos : 0 < c_beta)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (c₁ : PaperRefinedCell R0)
    (hArea2 : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      (paperRefinedCellPts hn R0 M_dir c).card ≠ 0 →
      polyArea R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤ 2)
    (hOpenLo : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
      (1 / 2 : ℝ) * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 j c ≤
        ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ))
    (hBeta1 : c_beta ≤ ∏ d : PaperBand1DirIdx R0, band1BetaTotStep M_dir n j d.1 (c₁.band1Band d)) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let qSl1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c₁
    let pickC1 : ℝ := if c₁ ∈ spec.A_cur j then
      spec.pCell j c₁ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) else 0
    pickC1 * qSl1 ≤ (4 * (160000 : ℝ) / c_beta) / ((n : ℝ) ^ 2) := by
  intro spec qSl1 pickC1
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hqSl1Pos : 0 < qSl1 := Real.exp_pos _
  by_cases hAct : c₁ ∈ spec.A_cur j
  · dsimp only [pickC1]; simp only [hAct, ↓reduceIte]
    by_cases hQ0 : ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) = 0
    · rw [hQ0, div_zero, zero_mul]; positivity
    · have hC1NE : (paperRefinedCellPts hn R0 M_dir c₁).card ≠ 0 :=
        fun h0 => hQ0 (by rw [Finset.card_eq_zero.mp h0, Finset.inter_empty, Finset.card_empty, Nat.cast_zero])
      have hN1Pos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC1NE)
      have hProp := paperRefinedCell_active_properties hj hAct
      have hPCell : spec.pCell j c₁ = unifiedStageCellVelGen (gridTreeGet certStageGrid)
          (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₁ * polyArea R0 M_dir c₁ :=
        unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ R0 M_dir (certStageOfStep n j) hAct
      rw [hPCell]
      have hArea := hArea2 c₁ hProp.1 hC1NE
      have hA : polyArea R0 M_dir c₁ ≤ 2 * ((paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) / ((n : ℝ) ^ 2) := by
        have h1 := (div_le_iff₀ hN1Pos).mp hArea
        rw [le_div_iff₀ (sq_pos_of_pos hnPos)]; linarith only [h1]
      have hU1Le : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n j) c₁ ≤ 160000 := stage_cell_velocity_le (certStageOfStep n j) c₁
      have hP : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n j) c₁ * polyArea R0 M_dir c₁ * qSl1 ≤
          (160000 : ℝ) * (2 * ((paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) / ((n : ℝ) ^ 2)) * qSl1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hU1Le hA (polyArea_nonneg _ _ _) (by norm_num)) hqSl1Pos.le
      have hQ1Lo : (1 / 2 : ℝ) * (((paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) * (c_beta * qSl1)) ≤
          ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) := by
        have hL := hOpenLo c₁ hAct
        unfold concreteQRef concreteQRefGen concreteQHatGen at hL
        unfold band1BetaTotStep at hBeta1
        have hB := mul_le_mul_of_nonneg_right hBeta1 hqSl1Pos.le
        have hM := mul_le_mul_of_nonneg_left hB hN1Pos.le
        linarith only [hL, hM]
      calc unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n j) c₁ * polyArea R0 M_dir c₁ /
              ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) * qSl1
          = (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n j) c₁ * polyArea R0 M_dir c₁ * qSl1) /
              ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) := by ring
        _ ≤ ((160000 : ℝ) * (2 * ((paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) / ((n : ℝ) ^ 2)) * qSl1) /
              ((1 / 2 : ℝ) * (((paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) * (c_beta * qSl1))) :=
            div_le_div₀ (by positivity) hP (by positivity) hQ1Lo
        _ = (4 * (160000 : ℝ) / c_beta) / ((n : ℝ) ^ 2) := by
            field_simp [hnPos.ne', hN1Pos.ne', hcBetaPos.ne', hqSl1Pos.ne'] <;> ring
  · dsimp only [pickC1]; simp only [hAct, ↓reduceIte, zero_mul]; positivity

/-- Uniform normalized bound `(pickC1 * openTripCard) / qDen(j + 1) ≤ (1024 * 160000 / c_beta) * (egloSScale / n)`!
    Case-splits on `c₁ ∈ spec.A_cur j`: when inactive `pickC1 = 0`; when active `c₁` is live so `hStk3` applies. -/
lemma eglo_pickC1_mul_openTripCard_div_le {n j M_dir D₀ : ℕ} (hn3 : 3 ≤ n)
    (hRB2Pos : 1 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    {c_beta C_stk : ℝ} (hcBetaPos : 0 < c_beta) (A_stk : ℕ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))))
    (hStk : EgloRSDepth1StkBound hn3 M_dir (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ C_stk A_stk rStop)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) →
      FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hjI : j < prefixStop rStop ω)
    (c₁ c₂ : PaperRefinedCell certScheduleBaseActual.R0)
    (hc₂Fin : c₂ ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir)
    (B₃ : MicroSubCell certScheduleBaseActual.R0 (egloMicroGridM certScheduleBaseActual n))
    (hc₂Live : paperRefinedCellIsLive certScheduleBaseActual.R0 c₂)
    (hjEx2 : j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c₂)
    (hArea2 : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0 →
      polyArea certScheduleBaseActual.R0 M_dir c * ((n : ℝ) ^ 2) /
        ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) ≤ 2)
    (hOpenLo : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      (1 / 2 : ℝ) * concreteQRef (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j c ≤
        (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
          paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (hBeta1 : c_beta ≤ ∏ d : PaperBand1DirIdx certScheduleBaseActual.R0,
      band1BetaTotStep M_dir n j d.1 (c₁.band1Band d))
    (hεSqJ : ((Fintype.card (Band1StateSig certScheduleBaseActual.R0) : ℝ) ^ 2) *
      (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock certScheduleBaseActual n j) ≤ 1)
    (hOpenB3 : (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
        microSubCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (egloMicroGridM_pos certScheduleBaseActual n) B₃).card : ℝ) ≤
      2 * egloScaleB n (egloMicroGridM certScheduleBaseActual n) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j B₃.cell)
    (hQRat2 :
      let p := certScheduleBaseActual
      let hn : 0 < n := by omega
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let qSl := fun t c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t c
      (qSl j c₂ * qSl j B₃.cell) / (qSl (j + 1) c₂ * qSl (j + 1) B₃.cell) ≤ 4) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let qSl := fun t c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t c
    let qDen := fun t => qSl t c₂ * qSl t B₃.cell
    let pickC1 : ℝ := if c₁ ∈ spec.A_cur j then
      spec.pCell j c₁ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) else 0
    let openTripCard : ℝ := ∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm B₃,
      (band3CollinearPairs RB2 v
        (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁)
        (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ)
    (pickC1 * openTripCard) / qDen (j + 1) ≤
      (1024 * (160000 : ℝ) / c_beta) * (egloSScale n m / (n : ℝ)) := by
  intro p hn RB2 m hm spec st qSl qDen pickC1 openTripCard
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hSPos : 0 < egloSScale n m := egloSScale_pos (by omega : 2 ≤ n) m
  have hRPos : 0 < egloRScale n m := egloRScale_pos (by omega : 2 ≤ n) m
  have hqPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
  have hqDenPos : 0 < qDen (j + 1) := mul_pos (hqPos _ _) (hqPos _ _)
  by_cases hAct : c₁ ∈ spec.A_cur j
  · have hProp := paperRefinedCell_active_properties hj hAct
    have hPick0 : 0 ≤ pickC1 := by
      dsimp only [pickC1]; simp only [hAct, ↓reduceIte]
      exact div_nonneg (unifiedStagePCell_nonneg p.R0 M_dir _ c₁) (Nat.cast_nonneg _)
    have hPickQ := eglo_pickC1_mul_qSl_le hn p.C0 p.uMax p.eta1 hj hcBetaPos st c₁ hArea2 hOpenLo hBeta1
    have hTrip := eglo_openTripCard_le_of_hStk3 hn3 hRB2Pos hm st c₁ c₂ B₃ hεSqJ hOpenB3
      (fun v hv => hStk.hStk3 j hj ω hjI c₁ c₂ hProp.1 hc₂Fin hProp.2.2.1 hc₂Live hProp.2.2.2 hjEx2 v (Finset.mem_inter.mp hv).1)
    calc (pickC1 * openTripCard) / qDen (j + 1)
        ≤ (pickC1 * (64 * egloRScale n m * (qSl j c₁ * qSl j c₂ * qSl j B₃.cell))) / qDen (j + 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTrip hPick0) hqDenPos.le
      _ = (qDen j / qDen (j + 1)) * (pickC1 * qSl j c₁) * (64 * egloRScale n m) := by
          dsimp only [qDen] <;> ring
      _ ≤ 4 * ((4 * (160000 : ℝ) / c_beta) / ((n : ℝ) ^ 2)) * (64 * egloRScale n m) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hQRat2 hPickQ (mul_nonneg hPick0 (hqPos j c₁).le) (by norm_num))
            (by positivity)
      _ = (1024 * (160000 : ℝ) / c_beta) * (egloSScale n m / (n : ℝ)) := by
          have hRS : egloRScale n m = (n : ℝ) * egloSScale n m := by unfold egloRScale egloSScale; ring
          rw [hRS]; field_simp [hnPos.ne', hcBetaPos.ne'] <;> ring
  · dsimp only [pickC1]; simp only [hAct, ↓reduceIte, zero_mul, zero_div]; positivity

/-- Extract BOTH `|egloWhRho(j)| ≤ (704 * 160000 / c_beta) * egloSScale` AND
    `|egloWhRho(j + 1) - egloWhRho(j)| ≤ (4 * 160000 / c_beta) * (88 / n) * egloSScale`
    along any trajectory `ω₀` with `j < prefixStop rStop ω₀`! -/
lemma eglo_whRho_cur_and_step_le {n M_dir : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir)
    (q : certScheduleBaseActual.DEMParams)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))))
    (hCovCore : ∀ k pref, ¬ rStop k pref →
      ¬ ruleGloCore (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k pref)
    (hCovQ : ∀ k pref, ¬ rStop k pref →
      ¬ ruleGloEgloQ certScheduleBaseActual (by omega : 0 < n) M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) (egloCQ certScheduleBaseActual q n) k pref)
    (hRB2Pos : 1 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
    (hRB2Lo : (n : ℝ) ^ certScheduleBaseActual.eta1 / 2 ≤ ((Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℕ) : ℝ))
    (hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ))
    (hMLe2Pow : (egloMicroGridM certScheduleBaseActual n : ℝ) ≤ 2 * (n : ℝ) ^ (certScheduleBaseActual.eta1 / 3))
    (hMLeN : egloMicroGridM certScheduleBaseActual n ≤ n)
    (hScaleRatio : egloScaleB n (egloMicroGridM certScheduleBaseActual n) ≤
      2 * (((n / egloMicroGridM certScheduleBaseActual n) ^ 2 : ℕ) : ℝ))
    (hArea2 : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0 →
      polyArea certScheduleBaseActual.R0 M_dir c * ((n : ℝ) ^ 2) /
        ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) ≤ 2)
    (hBetaLo : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)) ≤
        ∏ d : PaperBand1DirIdx certScheduleBaseActual.R0, band1BetaTotStep M_dir n k d.1 (c.band1Band d))
    (hBdyCal :
      let p := certScheduleBaseActual
      let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
      egloCQ p q n * ((n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1)) * (48 + 64 * (K_bdy : ℝ)) ≤ 64)
    {j : ℕ} (hj : j < Nat.floor (certMass * (n : ℝ)))
    (ω₀ : Fin (Nat.floor (certMass * (n : ℝ)) + 1) →
      FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hjI : j < prefixStop rStop ω₀)
    (c₁ c₂ : PaperRefinedCell certScheduleBaseActual.R0)
    (B₃ : MicroSubCell certScheduleBaseActual.R0 (egloMicroGridM certScheduleBaseActual n)) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let c_beta : ℝ := (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)
    |egloWhRho (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
        (pathPrefix ω₀ ⟨j + 1, Nat.succ_lt_succ hj⟩) c₁ c₂ B₃ -
     egloWhRho (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
        (pathPrefix ω₀ ⟨j, Nat.lt_succ_of_lt hj⟩) c₁ c₂ B₃| ≤
      (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m ∧
    |egloWhRho (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
        (pathPrefix ω₀ ⟨j, Nat.lt_succ_of_lt hj⟩) c₁ c₂ B₃| ≤
      (704 * (160000 : ℝ) / c_beta) * egloSScale n m := by
  intro p hn N RB2 m hm c_beta
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcBetaPos : 0 < c_beta := by dsimp only [c_beta]; unfold certEpsDir; positivity
  have hStepAt : ∀ (t : ℕ) (ht : t ≤ j),
      |egloWhRho (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨t + 1, Nat.succ_lt_succ (lt_of_le_of_lt ht hj)⟩
          (pathPrefix ω₀ ⟨t + 1, Nat.succ_lt_succ (lt_of_le_of_lt ht hj)⟩) c₁ c₂ B₃ -
       egloWhRho (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨t, Nat.lt_succ_of_lt (lt_of_le_of_lt ht hj)⟩
          (pathPrefix ω₀ ⟨t, Nat.lt_succ_of_lt (lt_of_le_of_lt ht hj)⟩) c₁ c₂ B₃| ≤
        (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m := fun t ht => by
    have htN : t < N := lt_of_le_of_lt ht hj
    let tF : Fin (N + 1) := ⟨t, Nat.lt_succ_of_lt htN⟩
    have hNotStop : ¬ rStop tF (pathPrefix ω₀ tF) := fun hF => by
      have hLe : prefixStop rStop ω₀ ≤ t := (firstFailure_le_iff _ tF).mpr ⟨tF, le_rfl, hF⟩; omega
    have hNotQ := hCovQ tF (pathPrefix ω₀ tF) hNotStop
    have hNotCore := hCovCore tF (pathPrefix ω₀ tF) hNotStop
    have hOpenLo := eglo_openLo_of_not_core hn p.C0 p.uMax p.eta1 htN (pathPrefix ω₀ tF) hNotCore
    have hPtT : pathPrefix ω₀ tF (Fin.last t) = ω₀ ⟨t, Nat.lt_succ_of_le htN.le⟩ := by unfold pathPrefix; congr 1
    exact egloWhRho_step_abs_le p hn3 hM hRB2Pos rfl htN (egloCQ_pos p q (by omega)).le hcBetaPos (by norm_num)
      hScaleRatio ω₀ hNotQ hArea2 (fun c hc => by have h := hOpenLo c hc; rwa [hPtT] at h)
      c₁ c₂ B₃ (hBetaLo t htN c₁) (stage_cell_velocity_le (certStageOfStep n t) c₁)
      (eglo_hBdySmall_of_bound q hn3 htN.le hLogGe2 hMLe2Pow hMLeN hRB2Lo hBdyCal)
  refine ⟨hStepAt j le_rfl, ?_⟩
  have hCur := egloWhRho_cur_abs_le hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 hj.le ω₀ c₁ c₂ B₃
    (fun t ht => hStepAt t ht.le)
  have hjLe2n : (j : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj.le
    have h2 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have h3 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith only [h1, h2, h3, hnPos]
  calc |egloWhRho (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
          (pathPrefix ω₀ ⟨j, Nat.lt_succ_of_lt hj⟩) c₁ c₂ B₃|
      ≤ (j : ℝ) * ((4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m) := hCur
    _ ≤ (2 * (n : ℝ)) * ((4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m) :=
        mul_le_mul_of_nonneg_right hjLe2n (by have := egloSScale_pos (by omega : 2 ≤ n) m; positivity)
    _ = (704 * (160000 : ℝ) / c_beta) * egloSScale n m := by field_simp [hnPos.ne', hcBetaPos.ne'] <;> ring

/-- Character-weighted counterpart `eglo_whRhoHat_cur_and_step_le` (uses `hCovQHat`!). -/
lemma eglo_whRhoHat_cur_and_step_le {n M_dir D₀ : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir)
    (q : certScheduleBaseActual.DEMParams)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))))
    (hCovCore : ∀ k pref, ¬ rStop k pref →
      ¬ ruleGloCore (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k pref)
    (hCovQHat : ∀ k pref, ¬ rStop k pref →
      ¬ ruleGloEgloQHat certScheduleBaseActual (by omega : 0 < n) M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ (egloCQ certScheduleBaseActual q n) k pref)
    (hRB2Pos : 1 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
    (hRB2Lo : (n : ℝ) ^ certScheduleBaseActual.eta1 / 2 ≤ ((Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℕ) : ℝ))
    (hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ))
    (hMLe2Pow : (egloMicroGridM certScheduleBaseActual n : ℝ) ≤ 2 * (n : ℝ) ^ (certScheduleBaseActual.eta1 / 3))
    (hMLeN : egloMicroGridM certScheduleBaseActual n ≤ n)
    (hScaleRatio : egloScaleB n (egloMicroGridM certScheduleBaseActual n) ≤
      2 * (((n / egloMicroGridM certScheduleBaseActual n) ^ 2 : ℕ) : ℝ))
    (hArea2 : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0 →
      polyArea certScheduleBaseActual.R0 M_dir c * ((n : ℝ) ^ 2) /
        ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) ≤ 2)
    (hBetaLo : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)) ≤
        ∏ d : PaperBand1DirIdx certScheduleBaseActual.R0, band1BetaTotStep M_dir n k d.1 (c.band1Band d))
    (hBdyCal :
      let p := certScheduleBaseActual
      let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
      egloCQ p q n * ((n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1)) * (48 + 64 * (K_bdy : ℝ)) ≤ 64)
    {j : ℕ} (hj : j < Nat.floor (certMass * (n : ℝ)))
    (ω₀ : Fin (Nat.floor (certMass * (n : ℝ)) + 1) →
      FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hjI : j < prefixStop rStop ω₀)
    (c₁ c₂ : PaperRefinedCell certScheduleBaseActual.R0)
    (B₃ : MicroSubCell certScheduleBaseActual.R0 (egloMicroGridM certScheduleBaseActual n))
    (a : NonTrivCharIdx D₀) (isIm : Bool) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let c_beta : ℝ := (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)
    |egloWhRhoHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
        (pathPrefix ω₀ ⟨j + 1, Nat.succ_lt_succ hj⟩) c₁ c₂ B₃ a isIm -
     egloWhRhoHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
        (pathPrefix ω₀ ⟨j, Nat.lt_succ_of_lt hj⟩) c₁ c₂ B₃ a isIm| ≤
      (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m ∧
    |egloWhRhoHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
        (pathPrefix ω₀ ⟨j, Nat.lt_succ_of_lt hj⟩) c₁ c₂ B₃ a isIm| ≤
      (704 * (160000 : ℝ) / c_beta) * egloSScale n m := by
  intro p hn N RB2 m hm c_beta
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcBetaPos : 0 < c_beta := by dsimp only [c_beta]; unfold certEpsDir; positivity
  have hStepAt : ∀ (t : ℕ) (ht : t ≤ j),
      |egloWhRhoHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨t + 1, Nat.succ_lt_succ (lt_of_le_of_lt ht hj)⟩
          (pathPrefix ω₀ ⟨t + 1, Nat.succ_lt_succ (lt_of_le_of_lt ht hj)⟩) c₁ c₂ B₃ a isIm -
       egloWhRhoHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨t, Nat.lt_succ_of_lt (lt_of_le_of_lt ht hj)⟩
          (pathPrefix ω₀ ⟨t, Nat.lt_succ_of_lt (lt_of_le_of_lt ht hj)⟩) c₁ c₂ B₃ a isIm| ≤
        (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m := fun t ht => by
    have htN : t < N := lt_of_le_of_lt ht hj
    let tF : Fin (N + 1) := ⟨t, Nat.lt_succ_of_lt htN⟩
    have hNotStop : ¬ rStop tF (pathPrefix ω₀ tF) := fun hF => by
      have hLe : prefixStop rStop ω₀ ≤ t := (firstFailure_le_iff _ tF).mpr ⟨tF, le_rfl, hF⟩; omega
    have hNotQHat := hCovQHat tF (pathPrefix ω₀ tF) hNotStop
    have hNotCore := hCovCore tF (pathPrefix ω₀ tF) hNotStop
    have hOpenLo := eglo_openLo_of_not_core hn p.C0 p.uMax p.eta1 htN (pathPrefix ω₀ tF) hNotCore
    have hPtT : pathPrefix ω₀ tF (Fin.last t) = ω₀ ⟨t, Nat.lt_succ_of_le htN.le⟩ := by unfold pathPrefix; congr 1
    have h64 := egloWhRhoHat_step_abs_le p hn3 hM hRB2Pos rfl htN (egloCQ_pos p q (by omega)).le hcBetaPos (by norm_num)
      hScaleRatio ω₀ hNotQHat hArea2 (fun c hc => by have h := hOpenLo c hc; rwa [hPtT] at h)
      c₁ c₂ B₃ a isIm (hBetaLo t htN c₁) (stage_cell_velocity_le (certStageOfStep n t) c₁)
      (eglo_hBdySmall_of_bound q hn3 htN.le hLogGe2 hMLe2Pow hMLeN hRB2Lo hBdyCal)
    have hLe88 : (64 : ℝ) / (n : ℝ) ≤ (88 : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hnPos.le
    exact le_trans h64 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLe88 (by positivity))
      (egloSScale_pos (by omega : 2 ≤ n) m).le)
  refine ⟨hStepAt j le_rfl, ?_⟩
  have hCur := egloWhRhoHat_cur_abs_le hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 hj.le ω₀ c₁ c₂ B₃ a isIm
    (fun t ht => hStepAt t ht.le)
  have hjLe2n : (j : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj.le
    have h2 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have h3 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith only [h1, h2, h3, hnPos]
  calc |egloWhRhoHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
          (pathPrefix ω₀ ⟨j, Nat.lt_succ_of_lt hj⟩) c₁ c₂ B₃ a isIm|
      ≤ (j : ℝ) * ((4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m) := hCur
    _ ≤ (2 * (n : ℝ)) * ((4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m) :=
        mul_le_mul_of_nonneg_right hjLe2n (by have := egloSScale_pos (by omega : 2 ≤ n) m; positivity)
    _ = (704 * (160000 : ℝ) / c_beta) * egloSScale n m := by field_simp [hnPos.ne', hcBetaPos.ne'] <;> ring

/-- Explicit `B_norm` and `A_step` definitions for Sub-tails 6 & 7 (`S_k` and `Ŝ_k`). -/
noncomputable def egloRSBnormS (M_dir n : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let m := egloMicroGridM p n
  let c_beta : ℝ := (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)
  let B_aff := egloRSBaff p.R0 M_dir p.C0 p.eta1 n
  let Δ_max := egloRSDeltaMax p.C0 p.eta1 n
  let varB := egloRSvarB p.R0 n
  let M_whStep := (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m
  let M_whTot := (704 * (160000 : ℝ) / c_beta) * egloSScale n m
  208 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) +
  46080058 * (n : ℝ) * Real.log (n : ℝ) * B_aff +
  M_whStep + (4 * Δ_max + 2 * varB) * M_whTot +
  (320000 / (n : ℝ)) * ((32 * Δ_max + 8 * varB) * (64 * egloRScale n m)) +
  (160000 / ((n : ℝ) ^ 2)) * (6 * (64 * egloRScale n m))

noncomputable def egloRSAstepS (n : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let m := egloMicroGridM p n
  let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
  let c_beta : ℝ := (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)
  let R1_max : ℝ := certBand1RateConst / (n : ℝ)
  let H_sl_max : ℝ := egloRSHslMax p.C0 p.eta1 n
  let P_thin_max : ℝ := egloRSPthinMax p.C0 p.eta1 n
  let Δ_max := egloRSDeltaMax p.C0 p.eta1 n
  let varB := egloRSvarB p.R0 n
  let M_whStep := (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m
  let M_whTot := (704 * (160000 : ℝ) / c_beta) * egloSScale n m
  (1024 * (160000 : ℝ) / c_beta) * (egloSScale n m / (n : ℝ)) +
  122880016 * (D_r * R1_max + H_sl_max + P_thin_max) * egloSScale n m +
  M_whStep + (4 * Δ_max + 2 * varB) * M_whTot +
  (320000 / (n : ℝ)) * ((12 * (D_r * R1_max + H_sl_max + P_thin_max) + 32 * Δ_max + 8 * varB) * (64 * egloRScale n m)) +
  (160000 / ((n : ℝ) ^ 2)) * (6 * (64 * egloRScale n m))

/-! ### 2. Tail Bound Definitions & Convergence for Sub-Tails 6–7 & Master `ruleGloEgloRSWithOsc` -/

/-- Explicit vanishing tail bound for Sub-tail 6 (`ruleGloEgloS`). -/
noncomputable def egloRSSTailBound (p : ScheduleBase) (M_dir n : ℕ) : ℝ :=
  let K3 : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3
  let card2 : ℝ := (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
  (2 * K3 * card2) * ((n : ℝ) ^ 2) * Real.exp (-((n : ℝ) ^ ((20 / 100 : ℝ) * p.eta1))) +
  (8 * K3 * card2) * ((n : ℝ) ^ 3) * Real.exp (-((Real.log (n : ℝ)) ^ 2))

lemma egloRSSTailBound_nonneg (p : ScheduleBase) (M_dir n : ℕ) :
    0 ≤ egloRSSTailBound p M_dir n := by
  unfold egloRSSTailBound; positivity

theorem tendsto_egloRSSTailBound_zero (p : ScheduleBase) (M_dir : ℕ) :
    Tendsto (egloRSSTailBound p M_dir) atTop (nhds 0) := by
  have h1 := tendsto_poly_mul_exp_neg_rpow_zero
    (2 * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) *
      (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) 2
    (show (0 : ℝ) < (20 / 100 : ℝ) * p.eta1 by have := p.eta1_pos; positivity)
  have h2 := tendsto_poly_mul_exp_neg_sq_log_zero
    (8 * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) *
      (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) 3
  unfold egloRSSTailBound; dsimp only
  simpa only [add_zero] using h1.add h2

/-- Explicit vanishing tail bound for Sub-tail 7 (`ruleGloEgloSHat`). -/
noncomputable def egloRSSHatTailBound (p : ScheduleBase) (M_dir D₀ n : ℕ) : ℝ :=
  let K3 : ℝ := 2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)
  let card2 : ℝ := (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
  (2 * K3 * card2) * ((n : ℝ) ^ 2) * Real.exp (-((n : ℝ) ^ ((20 / 100 : ℝ) * p.eta1))) +
  (8 * K3 * card2) * ((n : ℝ) ^ 3) * Real.exp (-((Real.log (n : ℝ)) ^ 2))

lemma egloRSSHatTailBound_nonneg (p : ScheduleBase) (M_dir D₀ n : ℕ) :
    0 ≤ egloRSSHatTailBound p M_dir D₀ n := by
  unfold egloRSSHatTailBound; positivity

theorem tendsto_egloRSSHatTailBound_zero (p : ScheduleBase) (M_dir D₀ : ℕ) :
    Tendsto (egloRSSHatTailBound p M_dir D₀) atTop (nhds 0) := by
  have h1 := tendsto_poly_mul_exp_neg_rpow_zero
    (2 * (2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)) *
      (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) 2
    (show (0 : ℝ) < (20 / 100 : ℝ) * p.eta1 by have := p.eta1_pos; positivity)
  have h2 := tendsto_poly_mul_exp_neg_sq_log_zero
    (8 * (2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)) *
      (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) 3
  unfold egloRSSHatTailBound; dsimp only
  simpa only [add_zero] using h1.add h2

/-- Master vanishing tail bound for ALL 7 sub-rules of `ruleGloEgloRSWithOsc`! -/
noncomputable def egloRSWithOscTailBound (p : ScheduleBase) (M_dir D₀ n : ℕ) : ℝ :=
  egloRSBand1LiveTailBound p.R0 M_dir n +
  egloRSBand2GrazLiveTailBound p.R0 M_dir n +
  egloRSOscWeightTailBound p M_dir D₀ n +
  egloRSRTailBound p M_dir n +
  egloRSSTailBound p M_dir n +
  egloRSRHatTailBound p M_dir D₀ n +
  egloRSSHatTailBound p M_dir D₀ n

lemma egloRSWithOscTailBound_nonneg (p : ScheduleBase) (M_dir D₀ n : ℕ) :
    0 ≤ egloRSWithOscTailBound p M_dir D₀ n := by
  unfold egloRSWithOscTailBound
  linarith only [egloRSBand1LiveTailBound_nonneg p.R0 M_dir n,
    egloRSBand2GrazLiveTailBound_nonneg p.R0 M_dir n,
    egloRSOscWeightTailBound_nonneg p M_dir D₀ n,
    egloRSRTailBound_nonneg p M_dir n,
    egloRSSTailBound_nonneg p M_dir n,
    egloRSRHatTailBound_nonneg p M_dir D₀ n,
    egloRSSHatTailBound_nonneg p M_dir D₀ n]

theorem tendsto_egloRSWithOscTailBound_zero (p : ScheduleBase) (M_dir D₀ : ℕ) :
    Tendsto (egloRSWithOscTailBound p M_dir D₀) atTop (nhds 0) := by
  unfold egloRSWithOscTailBound
  have h1 := tendsto_egloRSBand1LiveTailBound_zero p.R0 M_dir
  have h2 := tendsto_egloRSBand2GrazLiveTailBound_zero p.R0 M_dir
  have h3 := tendsto_egloRSOscWeightTailBound_zero p M_dir D₀
  have h4 := tendsto_egloRSRTailBound_zero p M_dir
  have h5 := tendsto_egloRSSTailBound_zero p M_dir
  have h6 := tendsto_egloRSRHatTailBound_zero p M_dir D₀
  have h7 := tendsto_egloRSSHatTailBound_zero p M_dir D₀
  simpa only [add_zero] using (((((h1.add h2).add h3).add h4).add h5).add h6).add h7

/-! ### 3. Shared Asymptotic Calibration for Sub-Tails 6–7 (`exists_N_egloRS_S_calibrations`) -/

set_option maxHeartbeats 8000000 in
/-- **MASTER ASYMPTOTIC CALIBRATION FOR SUB-TAILS 6 & 7 (`S_k` and `Ŝ_k`)**:
    Proves all large-`n` numerical inequalities (`hRate2`, `hBdyCal`, `hBiasS`, `hRatioS`,
    `hDriftS`) needed by `concretePaperSpecFull_egloS_tail_discharged` and
    `concretePaperSpecFull_egloSHat_tail_discharged`. -/
theorem exists_N_egloRS_S_calibrations
    {M_dir D₀ : ℕ} (hM : 0 < M_dir) (hD₀ : 0 < D₀)
    (q : certScheduleBaseActual.DEMParams)
    {c_cell C_area C_stk : ℝ} (hcCellPos : 0 < c_cell) (hCarea : 0 ≤ C_area) (hCstk : 0 ≤ C_stk) (A_stk : ℕ) :
    let p := certScheduleBaseActual
    let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
    let card1D : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
    let card2 : ℝ := (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
    let c_beta : ℝ := (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)
    let R_tot_2 : ℝ := 4 * D_r * certBand1RateConst
    let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
    let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
    ∃ N_S : ℕ, 3 ≤ N_S ∧ ∀ n ≥ N_S,
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let m := egloMicroGridM p n
      let qSl_min : ℝ := Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))
      let qDen_min : ℝ := qSl_min ^ 2
      let M_abs_S : ℝ := 1280010 * ((n : ℝ) ^ 7)
      let p_bad_S : ℝ := 4 * Real.exp (-((Real.log (n : ℝ)) ^ 2))
      let B_norm_S : ℝ := egloRSBnormS M_dir n
      let A_step_S : ℝ := egloRSAstepS n
      let lam_S : ℝ := (1 / (4 * (1 + 2 * R_tot_2) * card2)) *
        egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m
      let R_F : ℝ := (n : ℝ) ^ ((20 / 100 : ℝ) * p.eta1)
      -- Prerequisite base bounds (satisfied for `n ≥ N_cal`):
      (1 ≤ RB2 ∧ (n : ℝ) ^ p.eta1 / 2 ≤ (RB2 : ℝ) ∧ (RB2 : ℝ) ≤ (n : ℝ) ^ p.eta1 ∧
       (2 : ℝ) ≤ Real.log (n : ℝ) ∧
       (n : ℝ) ^ (p.eta1 / 3) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) ∧ m ≤ n ∧
       egloScaleB n m ≤ 4 * ((n : ℝ) ^ 2) ∧ egloScaleB n m ≤ 2 * (((n / m) ^ 2 : ℕ) : ℝ)) →
      -- (1) Rate sum per step ≤ 1 & `hBdyCal`:
      (2 * D_r * certBand1RateConst ≤ (n : ℝ)) ∧
      (egloCQ p q n * ((n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1)) * (48 + 64 * (K_bdy : ℝ)) ≤ 64) ∧
      -- (2) Truncation bias ≤ `(1/4) * c_S * e(0)^{6/5} * egloSScale`:
      ((1 + 2 * R_tot_2) * (card2 * ((N : ℝ) * (M_abs_S / qDen_min) * p_bad_S)) ≤
       (1 / 4 : ℝ) * egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m) ∧
      -- (3) Freedman variance-ratio bound:
      (R_F * (2 * (max 1 (N : ℝ) * (B_norm_S * A_step_S) + (2 * B_norm_S) * lam_S / 3)) ≤ lam_S ^ 2) ∧
      -- (4) Assembled 1-step drift cap (covers BOTH `S_k` and `Ŝ_k` simultaneously!):
      (∀ j ≤ N,
        let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
        let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
        let p_col_max : ℝ := ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) *
            ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
          ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff) *
            ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))
        let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
        let M_cone : ℝ := (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)
        let R1_max : ℝ := certBand1RateConst / (n : ℝ)
        let H_sl_max : ℝ := egloRSHslMax p.C0 p.eta1 n
        let P_thin_max : ℝ := egloRSPthinMax p.C0 p.eta1 n
        let Δ_max : ℝ := egloRSDeltaMax p.C0 p.eta1 n
        let δ_Y_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j
        let ε_Y_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j
        let osc_T3 : ℝ := (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)
        let osc_W : ℝ := 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))
        let D1 : ℕ := Fintype.card (PaperBand1DirIdx p.R0) + 1
        let D2 : ℕ := 2 * Fintype.card (PaperBand1DirIdx p.R0) + 2
        let pairCap1 : ℝ := 2 / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
        let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
        let errE : ℝ := egloRSerrE p.R0 n
        let varB : ℝ := egloRSvarB p.R0 n
        let e_single : ℝ := H_sl_max * P_thin_max + 2 * ((D1 : ℝ) ^ 3) * pairCap1 +
          (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δ_max ^ 2 + 2 * Δ_max * (D_r * R1_max)
        let B0 : ℝ := 64 * egloRScale n m
        let E_u : ℝ := (6 * card1D * e_single + card1D * errE) * B0
        let M_whStep : ℝ := (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m
        let M_whTot : ℝ := (704 * (160000 : ℝ) / c_beta) * egloSScale n m
        let M_F_j : ℝ := egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m
        let M_T2 : ℝ := (48 + 64 * (K_bdy : ℝ)) * ((n : ℝ) ^ 2) * Real.log (n : ℝ)
        let Δ_pick_j : ℝ := ((160000 : ℝ) / ((n : ℝ) ^ 2)) *
          (16 * Δ_max + 2 * (C_area / (n : ℝ)) + (6 / c_beta) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5))
        let ε_ratio : ℝ := 4 * Δ_max + 2 * varB
        let createR_err_j : ℝ := (12 * (160000 : ℝ) / c_beta) * (egloCR n / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m
        (61440008 * egloSScale n m) *
          (card2 * (2 * (H_sl_max * P_thin_max) + (2 * ((D2 : ℝ) ^ 3)) * pairCap) +
           certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (2 * Δ_max) ^ 2 +
           8 * Δ_max * (D_r * R1_max)) +
        card2 * (((1024 * (160000 : ℝ) / c_beta) * (egloSScale n m / (n : ℝ))) * (2 * D_r * R1_max + 2 * P_thin_max) +
          p_col_max * (61440008 * K_ref * egloSScale n m)) +
        M_whTot * (2 * (card1D * errE) + varB ^ 2) +
        2 * (((320000 : ℝ) / (n : ℝ)) * (E_u + (card1D * errE) * (3 * B0) + varB * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)) +
             ((160000 : ℝ) / ((n : ℝ) ^ 2)) * (varB * (3 * B0) + (1 + varB) * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0))) +
        createR_err_j +
        (M_whStep * ε_ratio + Δ_pick_j * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + M_T2) * M_F_j) +
        3 * δ_Y_j * (card1D * ε_Y_j * (131 + max 1 ((D₀ : ℝ) ^ 2) + osc_W) + 2 * (320000 : ℝ) * (osc_T3 + osc_W)) * egloSScale n m +
        24 * Δ_max * δ_Y_j * (320000 : ℝ) * (B0 / (n : ℝ)) ≤
          ((1 / 2 : ℝ) * p.c0) * egloCS p q n * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) := by
  intro p D_r card1D card2 c_beta R_tot_2 K_bdy K_ref
  have hC0Pos := p.C0_pos
  have hEtaPos := p.eta1_pos
  have hEtaSmall := certScheduleBaseActual_eta1_le_small
  have hc0Pos := p.c0_pos
  have hTol1 : 0 < 1 - certGloCoreRelTol := by linarith only [certGloCoreRelTol_le_quarter]
  have hcBetaPos : 0 < c_beta := by dsimp only [c_beta]; unfold certEpsDir; positivity
  have hC2Pos : 0 < card2 := by dsimp only [card2]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hRtot0 : 0 ≤ R_tot_2 := by dsimp only [R_tot_2]; have := certBand1RateConst_pos.le; positivity
  let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
  have hcQeffPos : 0 < c_qRef_eff := mul_pos hTol1 hcCellPos
  let M_Q : ℝ := (Nat.ceil (4 * q.Cstate / p.c0) : ℝ)
  have hMQ0 : 0 ≤ M_Q := Nat.cast_nonneg _
  have hC_aff_pos : 0 < egloRSBaffConst p.R0 M_dir p.C0 p.eta1 :=
    egloRSBaffConst_pos p.R0 M_dir hC0Pos.le hEtaPos.le
  -- Standard `O(1)` numerator constants for linear & quadratic step-rates:
  let C_Hsl : ℝ := 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + 1
  let C_Pth : ℝ := 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax
  let C_Δ : ℝ := 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip
  let C_errE : ℝ := egloRSerrEConst p.R0
  let C_varB : ℝ := 2 * (D_r * certBand1RateConst) + card1D * C_errE
  let C_lin : ℝ := certBand1RateConst + C_Hsl + C_Pth
  have hCHsl0 : 0 ≤ C_Hsl := by dsimp only [C_Hsl]; unfold certAlphaDiscDerivMax; positivity
  have hCPth0 : 0 ≤ C_Pth := by dsimp only [C_Pth]; unfold certAlphaDiscDerivMax; positivity
  have hCΔ0 : 0 ≤ C_Δ := by dsimp only [C_Δ]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
  have hCerrE0 : 0 ≤ C_errE := by
    dsimp only [C_errE]; unfold egloRSerrEConst
    have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity
  have hCvarB0 : 0 ≤ C_varB := by
    dsimp only [C_varB]; have := certBand1RateConst_pos.le; positivity
  have hClin0 : 0 ≤ C_lin := by
    dsimp only [C_lin]; have := certBand1RateConst_pos.le; positivity
  -- Constants for `B_norm_S ≤ C_B_S * n² * (ln n)³` and `A_step_S ≤ C_A_S * (ln n / n) * egloSScale`:
  let C_B_S : ℝ := 208 + 46080058 * egloRSBaffConst p.R0 M_dir p.C0 p.eta1 +
    4 * (4 * (160000 : ℝ) / c_beta) * 88 +
    4 * (4 * C_Δ + 2 * C_varB) * (704 * (160000 : ℝ) / c_beta) +
    4 * (320000 : ℝ) * ((32 * C_Δ + 8 * C_varB) * 64) +
    4 * (160000 : ℝ) * (6 * 64)
  let C_A_S : ℝ := (1024 * (160000 : ℝ) / c_beta) +
    122880016 * (D_r * certBand1RateConst + C_Hsl + C_Pth) +
    (4 * (160000 : ℝ) / c_beta) * 88 +
    (4 * C_Δ + 2 * C_varB) * (704 * (160000 : ℝ) / c_beta) +
    (320000 : ℝ) * ((12 * (D_r * certBand1RateConst + C_Hsl + C_Pth) + 32 * C_Δ + 8 * C_varB) * 64) +
    (160000 : ℝ) * (6 * 64)
  have hCBS_pos : 0 < C_B_S := by dsimp only [C_B_S]; positivity
  have hCAS_pos : 0 < C_A_S := by dsimp only [C_A_S]; have := certBand1RateConst_pos.le; positivity
  let c_lam_S : ℝ := 1 / (4 * (1 + 2 * R_tot_2) * card2)
  have hcLamPos : 0 < c_lam_S := by dsimp only [c_lam_S]; positivity
  -- Thresholds for (1)–(3):
  let N_r1 : ℕ := Nat.ceil (2 * D_r * certBand1RateConst) + 3
  obtain ⟨N_bdy, _, hNbdy⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := M_Q * (48 + 64 * (K_bdy : ℝ)) / 64) (δ := (15 / 100 : ℝ) * p.eta1) (by positivity) 25
  let C_bias : ℝ := 32 * (1 + 2 * R_tot_2) * card2 * 1280010 * 4
  obtain ⟨N_bias, _, hNbias⟩ := exists_N_poly_mul_exp_neg_sq_log_le_one C_bias 11
  -- Ratio thresholds (`n^{1 - 1.47 η₁} ≥ n^{1/2}` and `n^{1 - 1.17 η₁} ≥ n^{1/2}`):
  obtain ⟨N_rat1, _, hNrat1⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (32 * C_B_S * C_A_S) / (c_lam_S ^ 2)) (δ := (1 / 2 : ℝ)) (by norm_num) 3
  obtain ⟨N_rat2, _, hNrat2⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (16 * C_B_S) / c_lam_S) (δ := (1 / 2 : ℝ)) (by norm_num) 2
  -- Drift piece thresholds (8 pieces, each bounded by `(1/16) * p.c0 * egloCS * (ln n / n) * e(j)^{6/5} * egloSScale`!):
  let D1 : ℕ := Fintype.card (PaperBand1DirIdx p.R0) + 1
  let D2 : ℕ := 2 * Fintype.card (PaperBand1DirIdx p.R0) + 2
  let C_pcolA : ℝ := (2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell * 2
  let C_pcolB : ℝ := (2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff * 3
  let C_pairCore : ℝ := (4 / c_qRef_eff) + 4 * C_lin ^ 2
  have hCpcolA0 : 0 ≤ C_pcolA := by dsimp only [C_pcolA]; positivity
  have hCpcolB0 : 0 ≤ C_pcolB := by dsimp only [C_pcolB]; positivity
  have hCpairCore0 : 0 ≤ C_pairCore := by dsimp only [C_pairCore]; positivity
  let C_p1_A : ℝ := 61440008 * (card2 * (2 * ((D2 : ℝ) ^ 3)) * C_pcolA)
  let C_p1_B : ℝ := 61440008 * (card2 * (2 * (C_Hsl * C_Pth) + 2 * ((D2 : ℝ) ^ 3) * (C_pcolB + C_pairCore)) +
    certAlphaDiscStepLip + 4 * C_Δ ^ 2 + 8 * C_Δ * (D_r * certBand1RateConst))
  let C_p2_A : ℝ := card2 * (61440008 * K_ref * C_pcolA)
  let C_p2_B : ℝ := card2 * (((1024 * (160000 : ℝ) / c_beta) * (2 * D_r * certBand1RateConst + 2 * C_Pth)) +
    61440008 * K_ref * C_pcolB)
  let C_p3 : ℝ := (704 * (160000 : ℝ) / c_beta) * (2 * (card1D * C_errE) + C_varB ^ 2)
  let C_eSingle : ℝ := C_Hsl * C_Pth + 2 * ((D1 : ℝ) ^ 3) * (2 / c_qRef_eff + 4 * C_lin ^ 2) +
    certAlphaDiscStepLip / 2 + C_Δ ^ 2 + 2 * C_Δ * (D_r * certBand1RateConst)
  have hCeS0 : 0 ≤ C_eSingle := by
    dsimp only [C_eSingle]; unfold certAlphaDiscStepLip; have := certBand1RateConst_pos.le; positivity
  let C_Eu : ℝ := 6 * card1D * C_eSingle + card1D * C_errE
  let C_p4 : ℝ := 2 * (320000 * 64 * (C_Eu + 3 * card1D * C_errE + C_varB * (C_Eu + 6 * D_r * certBand1RateConst + 6)) +
    160000 * 64 * (3 * C_varB + (1 + C_varB) * (C_Eu + 6 * D_r * certBand1RateConst + 6)))
  let C_p6_A : ℝ := (4 * (160000 : ℝ) / c_beta) * 88 * (4 * C_Δ + 2 * C_varB) +
    (160000 : ℝ) * (72 + 64 * (K_bdy : ℝ)) * (16 * C_Δ + 2 * C_area) * M_Q
  let C_p6_B : ℝ := (160000 : ℝ) * (72 + 64 * (K_bdy : ℝ)) * (6 / c_beta) * (M_Q ^ 2)
  let C_p7_A : ℝ := 3 * (C_stk ^ 2) * card1D * (131 + max 1 ((D₀ : ℝ) ^ 2) + 3)
  let C_p7_B : ℝ := 3 * C_stk * (2 * (320000 : ℝ) * 4)
  let C_p8 : ℝ := 24 * C_Δ * C_stk * (320000 : ℝ) * 64
  -- Exponents (all strictly positive!):
  have hEpsGtEta : (939 / 1000 : ℝ) * certEps0 - (30 / 100 : ℝ) * p.eta1 > (1 / 2 : ℝ) * certEps0 := by
    have hE0 : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
    linarith only [hEtaSmall.2, hE0]
  obtain ⟨N_d1A, _, hNd1A⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (32 / p.c0) * (C_p1_A + C_p2_A)) (δ := (70 / 100 : ℝ) * p.eta1) (by positivity) 0
  obtain ⟨N_d1B, _, hNd1B⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (32 / p.c0) * (C_p1_B + C_p2_B + C_p3 + C_p4)) (δ := (1 / 2 : ℝ) * certEps0)
    (by unfold certEps0; norm_num) 2
  -- Piece 5 (`createR_err`): `(12 * 160000 / c_beta) ≤ (p.c0 / 16) * ln n` via `exp`:
  let N_d5 : ℕ := Nat.ceil (Real.exp ((16 / p.c0) * (12 * (160000 : ℝ) / c_beta))) + 3
  -- Piece 6A & 6B:
  obtain ⟨N_d6A, _, hNd6A⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (32 / p.c0) * C_p6_A) (δ := (1 / 2 : ℝ)) (by norm_num) 26
  obtain ⟨N_d6B, _, hNd6B⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (32 / p.c0) * C_p6_B) (δ := (15 / 100 : ℝ) * p.eta1) (by positivity) 50
  -- Piece 7A & 7B:
  obtain ⟨N_d7A, _, hNd7A⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (32 / p.c0) * C_p7_A) (δ := (10 / 100 : ℝ) * p.eta1) (by positivity) (2 * A_stk)
  obtain ⟨N_d7B, _, hNd7B⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (32 / p.c0) * C_p7_B) (δ := (15 / 1000 : ℝ) * p.eta1) (by positivity) A_stk
  -- Piece 8:
  obtain ⟨N_d8, _, hNd8⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (16 / p.c0) * C_p8) (δ := (1 / 2 : ℝ)) (by norm_num) (A_stk + 1)
  let N_S : ℕ := max 3 (max (max N_r1 (max N_bdy N_bias))
    (max (max N_rat1 N_rat2)
      (max (max N_d1A (max N_d1B N_d5)) (max (max N_d6A N_d6B) (max (max N_d7A N_d7B) N_d8)))))
  refine ⟨N_S, le_max_left _ _, fun n hnGe => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hnGe
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR1 : N_r1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe))
  have hnBdy : N_bdy ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnBias : N_bias ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnRat1 : N_rat1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnRat2 : N_rat2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hTailD : max (max N_d1A (max N_d1B N_d5)) (max (max N_d6A N_d6B) (max (max N_d7A N_d7B) N_d8)) ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hnD1A : N_d1A ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hTailD)
  have hnD1B : N_d1B ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hTailD))
  have hnD5 : N_d5 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hTailD))
  have hnD6A : N_d6A ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hTailD))
  have hnD6B : N_d6B ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hTailD))
  have hnD7A : N_d7A ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hTailD)))
  have hnD7B : N_d7B ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hTailD)))
  have hnD8 : N_d8 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hTailD))
  intro N RB2 m qSl_min qDen_min M_abs_S p_bad_S B_norm_S A_step_S lam_S R_F hPre
  rcases hPre with ⟨hRB2Pos, hRB2Lo, hRB2Hi, hLogGe2, hMGePow, hMLe2Pow, hMLeN, hScaleLe4, hScaleRatio⟩
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hScPos : 0 < egloScaleB n m := egloScaleB_pos n m
  have hSPos : 0 < egloSScale n m := egloSScale_pos (by omega : 2 ≤ n) m
  have hRPos : 0 < egloRScale n m := egloRScale_pos (by omega : 2 ≤ n) m
  have hCSGe1 : (1 : ℝ) ≤ egloCS p q n := egloCS_ge_one p q hn3
  have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have h2 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith only [h1, h2, hnPos]
  have hMaxNLe2n : max 1 (N : ℝ) ≤ 2 * (n : ℝ) := max_le (by linarith only [hnGe1]) hNLe2n
  have hScGePow : (1 / 4 : ℝ) * (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1) ≤ egloScaleB n m := by
    have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (egloMicroGridM_pos p n)
    have hDivGe : (n : ℝ) / (m : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) := by
      have h1 : n < m * (n / m + 1) := by
        have := Nat.lt_div_mul_add (a := n) (egloMicroGridM_pos p n); linarith only [this, mul_comm (n / m) m]
      have h2 : (n : ℝ) ≤ (m : ℝ) * ((n / m + 1 : ℕ) : ℝ) := by exact_mod_cast h1.le
      exact (div_le_iff₀ hmPos).mpr (by linarith only [h2])
    have hDivLo : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - p.eta1 / 3) ≤ (n : ℝ) / (m : ℝ) := by
      have hEq : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - p.eta1 / 3) = (n : ℝ) / (2 * (n : ℝ) ^ (p.eta1 / 3)) := by
        rw [Real.rpow_sub hnPos, Real.rpow_one]; field_simp [(Real.rpow_pos_of_pos hnPos _).ne']
      rw [hEq]; exact div_le_div_of_nonneg_left hnPos.le hmPos hMLe2Pow
    have h1 := pow_le_pow_left₀ (by positivity) (le_trans hDivLo hDivGe) 2
    have hEqL : ((1 / 2 : ℝ) * (n : ℝ) ^ (1 - p.eta1 / 3)) ^ 2 = (1 / 4 : ℝ) * (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1) := by
      rw [mul_pow, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num,
        ← Real.rpow_natCast ((n : ℝ) ^ (1 - p.eta1 / 3)) 2, ← Real.rpow_mul hnPos.le]
      congr 2; push_cast; ring
    have hEqR : (((n / m + 1 : ℕ) : ℝ) ^ 2) = egloScaleB n m := by unfold egloScaleB; push_cast; ring
    rwa [hEqL, hEqR] at h1
  have hE0Lo : (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) ≤ (egloEClock p n 0) ^ ((6 : ℝ) / 5) :=
    (egloEClock_rpow_sixfifths_bounds hn3 (Nat.zero_le _)).1
  -- Helper linear/quadratic step-rate caps:
  have hR1Log : certBand1RateConst / (n : ℝ) ≤ certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)) := by
    calc certBand1RateConst / (n : ℝ) ≤ (certBand1RateConst * Real.log (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hLogGe1 certBand1RateConst_pos.le) hnPos.le
      _ = certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)) := by ring
  have hErrELe : egloRSerrE p.R0 n ≤ C_errE / ((n : ℝ) ^ 2) :=
    egloRSerrE_le_const_div_sq (R0 := p.R0) (by omega : 1 ≤ n)
  have hVarBLe : egloRSvarB p.R0 n ≤ C_varB / (n : ℝ) := by
    unfold egloRSvarB
    have hSq : C_errE / ((n : ℝ) ^ 2) ≤ C_errE / (n : ℝ) :=
      div_le_div_of_nonneg_left hCerrE0 hnPos (by nlinarith only [hnGe1])
    have hM := mul_le_mul_of_nonneg_left (le_trans hErrELe hSq) (Nat.cast_nonneg (α := ℝ) (Fintype.card (Band1StateSig p.R0)))
    dsimp only [C_varB]; linarith only [hM,
      show 2 * ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (certBand1RateConst / (n : ℝ))) +
        (Fintype.card (Band1StateSig p.R0) : ℝ) * (C_errE / (n : ℝ)) =
        (2 * (D_r * certBand1RateConst) + card1D * C_errE) / (n : ℝ) by dsimp only [D_r, card1D] <;> ring]
  have hVarBLog : egloRSvarB p.R0 n ≤ C_varB * (Real.log (n : ℝ) / (n : ℝ)) := by
    calc egloRSvarB p.R0 n ≤ C_varB / (n : ℝ) := hVarBLe
      _ ≤ (C_varB * Real.log (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hLogGe1 hCvarB0) hnPos.le
      _ = C_varB * (Real.log (n : ℝ) / (n : ℝ)) := by ring
  have hΔLe : egloRSDeltaMax p.C0 p.eta1 n = C_Δ * (Real.log (n : ℝ) / (n : ℝ)) := rfl
  have hHslEq : egloRSHslMax p.C0 p.eta1 n = C_Hsl * (Real.log (n : ℝ) / (n : ℝ)) := rfl
  have hPthEq : egloRSPthinMax p.C0 p.eta1 n = C_Pth * (Real.log (n : ℝ) / (n : ℝ)) := rfl
  have hLogOverNLe1 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hnPos]; exact le_trans (Real.log_le_sub_one_of_pos hnPos) (by linarith only [hnPos])
  -- (1) Rate sum & `hBdyCal`:
  have hPart1a : 2 * D_r * certBand1RateConst ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (2 * D_r * certBand1RateConst) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show Nat.ceil (2 * D_r * certBand1RateConst) ≤ n by omega)
    exact le_trans (Nat.le_ceil _) h1
  have hPart1b : egloCQ p q n * ((n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1)) * (48 + 64 * (K_bdy : ℝ)) ≤ 64 := by
    have hB := hNbdy n hnBdy
    have hPowPos : 0 < (n : ℝ) ^ ((15 / 100 : ℝ) * p.eta1) := Real.rpow_pos_of_pos hnPos _
    have hNeg : (n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1) = 1 / (n : ℝ) ^ ((15 / 100 : ℝ) * p.eta1) := by
      rw [show -(15 / 100 : ℝ) * p.eta1 = -((15 / 100 : ℝ) * p.eta1) by ring, Real.rpow_neg hnPos.le, one_div]
    have hCQEq : egloCQ p q n = M_Q * (Real.log (n : ℝ)) ^ 25 := by
      unfold egloCQ egloCS egloCR; dsimp only [M_Q]
      have hSq : (egloL n) ^ 2 = Real.log (n : ℝ) := egloL_sq_eq_log (by omega)
      have h50 : (egloL n) ^ 10 * (egloL n) ^ 40 = (Real.log (n : ℝ)) ^ 25 := by
        rw [← hSq, ← pow_add, ← pow_mul]
      calc (egloL n) ^ 10 * ((Nat.ceil (4 * q.Cstate / p.c0) : ℝ) * (egloL n) ^ 40)
          = (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) * ((egloL n) ^ 10 * (egloL n) ^ 40) := by ring
        _ = _ := by rw [h50]
    rw [hNeg, hCQEq]
    have hEqL : M_Q * (Real.log (n : ℝ)) ^ 25 * (1 / (n : ℝ) ^ ((15 / 100 : ℝ) * p.eta1)) * (48 + 64 * (K_bdy : ℝ)) =
        (M_Q * (48 + 64 * (K_bdy : ℝ)) * (Real.log (n : ℝ)) ^ 25) / ((n : ℝ) ^ ((15 / 100 : ℝ) * p.eta1)) := by ring
    rw [hEqL, div_le_iff₀ hPowPos]
    have hEqB : M_Q * (48 + 64 * (K_bdy : ℝ)) * (Real.log (n : ℝ)) ^ 25 =
        64 * (M_Q * (48 + 64 * (K_bdy : ℝ)) / 64 * (Real.log (n : ℝ)) ^ 25) := by ring
    linarith only [hB, hEqB]
  -- (2) Truncation bias `≤ (1/4) * c_S * e(0)^{6/5} * egloSScale`:
  have hPart2 : (1 + 2 * R_tot_2) * (card2 * ((N : ℝ) * (M_abs_S / qDen_min) * p_bad_S)) ≤
      (1 / 4 : ℝ) * egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m := by
    have hInvQ : 1 / qSl_min ≤ (n : ℝ) := by
      dsimp only [qSl_min]
      rw [one_div, ← Real.exp_neg, neg_neg, mul_comm _ (Real.log (n : ℝ)), ← Real.rpow_def_of_pos hnPos]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnGe1 (by unfold certEps0; norm_num : (1 - (96 / 100 : ℝ) * certEps0) ≤ 1)
    have hInvQ2 : 1 / qDen_min ≤ (n : ℝ) ^ 2 := by
      dsimp only [qDen_min]
      rw [show 1 / (qSl_min ^ 2) = (1 / qSl_min) ^ 2 by rw [one_div_pow]]
      exact pow_le_pow_left₀ (by positivity) hInvQ 2
    have hLHS : (1 + 2 * R_tot_2) * (card2 * ((N : ℝ) * (M_abs_S / qDen_min) * p_bad_S)) ≤
        (1 / 16 : ℝ) * (C_bias * ((n : ℝ) ^ 10) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) := by
      have hDiv : M_abs_S / qDen_min ≤ 1280010 * (n : ℝ) ^ 9 := by
        rw [div_eq_mul_one_div]
        calc M_abs_S * (1 / qDen_min) ≤ (1280010 * (n : ℝ) ^ 7) * ((n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hInvQ2 (by dsimp only [M_abs_S]; positivity)
          _ = 1280010 * (n : ℝ) ^ 9 := by ring
      have hIn : (N : ℝ) * (M_abs_S / qDen_min) * p_bad_S ≤
          (2 * 1280010 * 4) * ((n : ℝ) ^ 10) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
        calc (N : ℝ) * (M_abs_S / qDen_min) * p_bad_S
            ≤ (2 * (n : ℝ)) * (1280010 * (n : ℝ) ^ 9) * (4 * Real.exp (-((Real.log (n : ℝ)) ^ 2))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hNLe2n hDiv (by dsimp only [M_abs_S, qDen_min, qSl_min]; positivity) (by positivity))
                (by dsimp only [p_bad_S]; positivity)
          _ = (2 * 1280010 * 4) * ((n : ℝ) ^ 10) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by ring
      have hM := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIn hC2Pos.le) (by linarith only [hRtot0] : (0 : ℝ) ≤ 1 + 2 * R_tot_2)
      dsimp only [C_bias]
      linarith only [hM, show (1 + 2 * R_tot_2) * (card2 * ((2 * 1280010 * 4) * (n : ℝ) ^ 10 * Real.exp (-((Real.log (n : ℝ)) ^ 2)))) =
        (1 / 16 : ℝ) * ((32 * (1 + 2 * R_tot_2) * card2 * 1280010 * 4) * (n : ℝ) ^ 10 * Real.exp (-((Real.log (n : ℝ)) ^ 2))) by ring]
    have hRHS : (1 / 16 : ℝ) * (1 / (n : ℝ)) ≤ (1 / 4 : ℝ) * egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m := by
      have hSScaleLo : (1 / 4 : ℝ) * (n : ℝ) ^ (3 - (2 / 3 : ℝ) * p.eta1) ≤ egloSScale n m := by
        unfold egloSScale
        have hPow : (n : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1)) = (1 / 4 : ℝ) * (n : ℝ) ^ (3 - (2 / 3 : ℝ) * p.eta1) := by
          rw [show (n : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1)) =
            (1 / 4 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1)) by rw [Real.rpow_one] <;> ring,
            ← Real.rpow_add hnPos]; congr 2; ring
        have hLogSc : (1 / 4 : ℝ) * (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1) ≤ Real.log (n : ℝ) * egloScaleB n m := by
          calc (1 / 4 : ℝ) * (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1) ≤ 1 * egloScaleB n m := by rw [one_mul]; exact hScGePow
            _ ≤ Real.log (n : ℝ) * egloScaleB n m := mul_le_mul_of_nonneg_right hLogGe1 hScPos.le
        have hMul := mul_le_mul_of_nonneg_left hLogSc hnPos.le
        linarith only [hMul, hPow, show (n : ℝ) * (Real.log (n : ℝ) * egloScaleB n m) = (n : ℝ) * Real.log (n : ℝ) * egloScaleB n m by ring]
      have hProdGe1 : (1 : ℝ) ≤ (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ (3 - (2 / 3 : ℝ) * p.eta1) := by
        rw [← Real.rpow_add hnPos]
        exact Real.one_le_rpow hnGe1 (by linarith only [hEtaSmall.1])
      have h1 : (1 / 16 : ℝ) ≤ (1 / 4 : ℝ) * egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m := by
        have hM := mul_le_mul hE0Lo hSScaleLo (by positivity) (Real.rpow_nonneg (egloEClock_pos p n 0).le _)
        have hM2 := mul_le_mul hCSGe1 hM (by positivity) (by positivity)
        have hM3 := mul_le_mul_of_nonneg_left hM2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        linarith only [hM3, hProdGe1,
          show (1 / 4 : ℝ) * (1 * ((n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) * ((1 / 4 : ℝ) * (n : ℝ) ^ (3 - (2 / 3 : ℝ) * p.eta1)))) =
            (1 / 16 : ℝ) * ((n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ (3 - (2 / 3 : ℝ) * p.eta1)) by ring,
          show (1 / 4 : ℝ) * (egloCS p q n * ((egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m)) =
            (1 / 4 : ℝ) * egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m by ring]
      have hInvLe1 : (1 / (n : ℝ)) ≤ 1 := div_le_one_of_le₀ hnGe1 hnPos.le
      linarith only [h1, hInvLe1]
    have hB := hNbias n hnBias
    have hBDiv : C_bias * ((n : ℝ) ^ 10) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) ≤ 1 / (n : ℝ) := by
      rw [le_div_iff₀ hnPos]
      linarith only [hB, show C_bias * ((n : ℝ) ^ 10) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) * (n : ℝ) =
        C_bias * ((n : ℝ) ^ 11) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) by ring]
    linarith only [hLHS, hBDiv, hRHS]
  -- (3) Freedman ratio `R_F * 2 * (max 1 N * B_norm_S * A_step_S + (2 * B_norm_S) * lam_S / 3) ≤ lam_S ^ 2`:
  have hPart3 : R_F * (2 * (max 1 (N : ℝ) * (B_norm_S * A_step_S) + (2 * B_norm_S) * lam_S / 3)) ≤ lam_S ^ 2 := by
    have hLogLeSq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
      rw [sq]; exact by simpa only [mul_one] using mul_le_mul_of_nonneg_left hLogGe1 hLogPos.le
    have hLogSqLeCube : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by
      calc (Real.log (n : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hLogGe1 (sq_nonneg _)
        _ = (Real.log (n : ℝ)) ^ 3 := (pow_succ _ 2).symm
    have hLogLeCube : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := le_trans hLogLeSq hLogSqLeCube
    have hSScaleLe : egloSScale n m ≤ 4 * ((n : ℝ) ^ 3) * Real.log (n : ℝ) := by
      unfold egloSScale
      have h1 := mul_le_mul_of_nonneg_left hScaleLe4 (mul_nonneg hnPos.le hLogPos.le)
      linarith only [h1, show (n : ℝ) * Real.log (n : ℝ) * (4 * (n : ℝ) ^ 2) = 4 * (n : ℝ) ^ 3 * Real.log (n : ℝ) by ring]
    have hRS : egloRScale n m = (n : ℝ) * egloSScale n m := by unfold egloRScale egloSScale; ring
    have hBnormLe : B_norm_S ≤ C_B_S * ((n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 3) := by
      dsimp only [B_norm_S]; unfold egloRSBnormS
      have hT1 : 208 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) ≤ 208 * ((n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left hLogLeCube (by positivity)
      have hT2 : 46080058 * (n : ℝ) * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n =
          (46080058 * egloRSBaffConst p.R0 M_dir p.C0 p.eta1) * ((n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 3) := by
        unfold egloRSBaff; ring
      have hT3 : (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m ≤
          (4 * (4 * (160000 : ℝ) / c_beta) * 88) * ((n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 3) := by
        calc _ ≤ (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * (4 * ((n : ℝ) ^ 3) * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hSScaleLe (by positivity)
          _ = (4 * (4 * (160000 : ℝ) / c_beta) * 88) * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by field_simp [hnPos.ne'] <;> ring
          _ ≤ (4 * (4 * (160000 : ℝ) / c_beta) * 88) * ((n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 3) :=
              mul_le_mul_of_nonneg_left hLogLeCube (by positivity)
      have hT4 : (4 * egloRSDeltaMax p.C0 p.eta1 n + 2 * egloRSvarB p.R0 n) * ((704 * (160000 : ℝ) / c_beta) * egloSScale n m) ≤
          (4 * (4 * C_Δ + 2 * C_varB) * (704 * (160000 : ℝ) / c_beta)) * ((n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 3) := by
        have hLin : 4 * egloRSDeltaMax p.C0 p.eta1 n + 2 * egloRSvarB p.R0 n ≤ (4 * C_Δ + 2 * C_varB) * (Real.log (n : ℝ) / (n : ℝ)) := by
          rw [hΔLe]; linarith only [hVarBLog]
        calc _ ≤ ((4 * C_Δ + 2 * C_varB) * (Real.log (n : ℝ) / (n : ℝ))) * ((704 * (160000 : ℝ) / c_beta) * (4 * ((n : ℝ) ^ 3) * Real.log (n : ℝ))) :=
              mul_le_mul hLin (mul_le_mul_of_nonneg_left hSScaleLe (by positivity)) (by positivity) (by positivity)
          _ = (4 * (4 * C_Δ + 2 * C_varB) * (704 * (160000 : ℝ) / c_beta)) * ((n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 2) := by
              field_simp [hnPos.ne'] <;> ring
          _ ≤ (4 * (4 * C_Δ + 2 * C_varB) * (704 * (160000 : ℝ) / c_beta)) * ((n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 3) :=
              mul_le_mul_of_nonneg_left hLogSqLeCube (by positivity)
      have hT5 : (320000 / (n : ℝ)) * ((32 * egloRSDeltaMax p.C0 p.eta1 n + 8 * egloRSvarB p.R0 n) * (64 * egloRScale n m)) ≤
          (4 * (320000 : ℝ) * ((32 * C_Δ + 8 * C_varB) * 64)) * ((n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 3) := by
        have hLin : 32 * egloRSDeltaMax p.C0 p.eta1 n + 8 * egloRSvarB p.R0 n ≤ (32 * C_Δ + 8 * C_varB) * (Real.log (n : ℝ) / (n : ℝ)) := by
          rw [hΔLe]; linarith only [hVarBLog]
        rw [hRS]
        calc _ ≤ (320000 / (n : ℝ)) * (((32 * C_Δ + 8 * C_varB) * (Real.log (n : ℝ) / (n : ℝ))) * (64 * ((n : ℝ) * (4 * ((n : ℝ) ^ 3) * Real.log (n : ℝ))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hLin (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSScaleLe hnPos.le) (by norm_num))
                (by positivity) (by positivity)) (by positivity)
          _ = (4 * (320000 : ℝ) * ((32 * C_Δ + 8 * C_varB) * 64)) * ((n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 2) := by
              field_simp [hnPos.ne'] <;> ring
          _ ≤ (4 * (320000 : ℝ) * ((32 * C_Δ + 8 * C_varB) * 64)) * ((n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 3) :=
              mul_le_mul_of_nonneg_left hLogSqLeCube (by positivity)
      have hT6 : (160000 / ((n : ℝ) ^ 2)) * (6 * (64 * egloRScale n m)) ≤
          (4 * (160000 : ℝ) * (6 * 64)) * ((n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 3) := by
        rw [hRS]
        calc _ ≤ (160000 / ((n : ℝ) ^ 2)) * (6 * (64 * ((n : ℝ) * (4 * ((n : ℝ) ^ 3) * Real.log (n : ℝ))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSScaleLe hnPos.le) (by norm_num)) (by norm_num)) (by positivity)
          _ = (4 * (160000 : ℝ) * (6 * 64)) * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by field_simp [hnPos.ne'] <;> ring
          _ ≤ (4 * (160000 : ℝ) * (6 * 64)) * ((n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 3) :=
              mul_le_mul_of_nonneg_left hLogLeCube (by positivity)
      dsimp only [C_B_S, c_beta, p, m] at hT1 hT2 hT3 hT4 hT5 hT6 ⊢; linarith only [hT1, hT2, hT3, hT4, hT5, hT6]
    have hAstepLe : A_step_S ≤ C_A_S * (Real.log (n : ℝ) / (n : ℝ)) * egloSScale n m := by
      dsimp only [A_step_S]; unfold egloRSAstepS
      have hInvLog : 1 / (n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hLogGe1 hnPos.le
      have hRateSum : D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n ≤
          (D_r * certBand1RateConst + C_Hsl + C_Pth) * (Real.log (n : ℝ) / (n : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hR1Log (Nat.cast_nonneg (α := ℝ) (Fintype.card (PaperBand1DirIdx p.R0)))
        rw [hHslEq, hPthEq]; dsimp only [D_r] at h1 ⊢; linarith only [h1]
      have hT1 : (1024 * (160000 : ℝ) / c_beta) * (egloSScale n m / (n : ℝ)) ≤
          (1024 * (160000 : ℝ) / c_beta) * (Real.log (n : ℝ) / (n : ℝ)) * egloSScale n m := by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hInvLog hSPos.le) (show 0 ≤ 1024 * (160000 : ℝ) / c_beta by positivity)
        linarith only [h1, show (1024 * (160000 : ℝ) / c_beta) * (1 / (n : ℝ) * egloSScale n m) =
          (1024 * (160000 : ℝ) / c_beta) * (egloSScale n m / (n : ℝ)) by ring,
          show (1024 * (160000 : ℝ) / c_beta) * (Real.log (n : ℝ) / (n : ℝ) * egloSScale n m) =
          (1024 * (160000 : ℝ) / c_beta) * (Real.log (n : ℝ) / (n : ℝ)) * egloSScale n m by ring]
      have hT2 : 122880016 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) * egloSScale n m ≤
          (122880016 * (D_r * certBand1RateConst + C_Hsl + C_Pth)) * (Real.log (n : ℝ) / (n : ℝ)) * egloSScale n m := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRateSum (by norm_num : (0 : ℝ) ≤ 122880016)) hSPos.le
        linarith only [h1, show 122880016 * ((D_r * certBand1RateConst + C_Hsl + C_Pth) * (Real.log (n : ℝ) / (n : ℝ))) * egloSScale n m =
          (122880016 * (D_r * certBand1RateConst + C_Hsl + C_Pth)) * (Real.log (n : ℝ) / (n : ℝ)) * egloSScale n m by ring]
      have hT3 : (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m ≤
          ((4 * (160000 : ℝ) / c_beta) * 88) * (Real.log (n : ℝ) / (n : ℝ)) * egloSScale n m := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInvLog (show 0 ≤ (4 * (160000 : ℝ) / c_beta) * 88 by positivity)) hSPos.le
        linarith only [h1, show (4 * (160000 : ℝ) / c_beta) * 88 * (1 / (n : ℝ)) * egloSScale n m =
          (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m by ring]
      have hT4 : (4 * egloRSDeltaMax p.C0 p.eta1 n + 2 * egloRSvarB p.R0 n) * ((704 * (160000 : ℝ) / c_beta) * egloSScale n m) ≤
          ((4 * C_Δ + 2 * C_varB) * (704 * (160000 : ℝ) / c_beta)) * (Real.log (n : ℝ) / (n : ℝ)) * egloSScale n m := by
        have hLin : 4 * egloRSDeltaMax p.C0 p.eta1 n + 2 * egloRSvarB p.R0 n ≤ (4 * C_Δ + 2 * C_varB) * (Real.log (n : ℝ) / (n : ℝ)) := by
          rw [hΔLe]; linarith only [hVarBLog]
        have h1 := mul_le_mul_of_nonneg_right hLin (show 0 ≤ (704 * (160000 : ℝ) / c_beta) * egloSScale n m by positivity)
        linarith only [h1, show (4 * C_Δ + 2 * C_varB) * (Real.log (n : ℝ) / (n : ℝ)) * ((704 * (160000 : ℝ) / c_beta) * egloSScale n m) =
          ((4 * C_Δ + 2 * C_varB) * (704 * (160000 : ℝ) / c_beta)) * (Real.log (n : ℝ) / (n : ℝ)) * egloSScale n m by ring]
      have hT5 : (320000 / (n : ℝ)) * ((12 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) +
            32 * egloRSDeltaMax p.C0 p.eta1 n + 8 * egloRSvarB p.R0 n) * (64 * egloRScale n m)) ≤
          ((320000 : ℝ) * ((12 * (D_r * certBand1RateConst + C_Hsl + C_Pth) + 32 * C_Δ + 8 * C_varB) * 64)) *
            (Real.log (n : ℝ) / (n : ℝ)) * egloSScale n m := by
        have hLin : 12 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) +
              32 * egloRSDeltaMax p.C0 p.eta1 n + 8 * egloRSvarB p.R0 n ≤
            (12 * (D_r * certBand1RateConst + C_Hsl + C_Pth) + 32 * C_Δ + 8 * C_varB) * (Real.log (n : ℝ) / (n : ℝ)) := by
          rw [hΔLe]; linarith only [hRateSum, hVarBLog]
        rw [hRS]
        have hEq : (320000 / (n : ℝ)) * ((12 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) +
            32 * egloRSDeltaMax p.C0 p.eta1 n + 8 * egloRSvarB p.R0 n) * (64 * ((n : ℝ) * egloSScale n m))) =
          (320000 * 64) * (12 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) +
            32 * egloRSDeltaMax p.C0 p.eta1 n + 8 * egloRSvarB p.R0 n) * egloSScale n m := by
          field_simp [hnPos.ne'] <;> ring
        rw [hEq]
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLin (by norm_num : (0 : ℝ) ≤ 320000 * 64)) hSPos.le
        linarith only [h1, show 320000 * 64 * ((12 * (D_r * certBand1RateConst + C_Hsl + C_Pth) + 32 * C_Δ + 8 * C_varB) *
            (Real.log (n : ℝ) / (n : ℝ))) * egloSScale n m =
          (320000 : ℝ) * ((12 * (D_r * certBand1RateConst + C_Hsl + C_Pth) + 32 * C_Δ + 8 * C_varB) * 64) *
            (Real.log (n : ℝ) / (n : ℝ)) * egloSScale n m by ring]
      have hT6 : (160000 / ((n : ℝ) ^ 2)) * (6 * (64 * egloRScale n m)) ≤
          ((160000 : ℝ) * (6 * 64)) * (Real.log (n : ℝ) / (n : ℝ)) * egloSScale n m := by
        rw [hRS]
        have hEq : (160000 / ((n : ℝ) ^ 2)) * (6 * (64 * ((n : ℝ) * egloSScale n m))) =
            ((160000 : ℝ) * (6 * 64)) * (1 / (n : ℝ)) * egloSScale n m := by field_simp [hnPos.ne'] <;> ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInvLog (by norm_num)) hSPos.le
      dsimp only [C_A_S, c_beta, D_r, p, m] at hT1 hT2 hT3 hT4 hT5 hT6 ⊢; linarith only [hT1, hT2, hT3, hT4, hT5, hT6]
    have hBnorm0 : 0 ≤ B_norm_S := by
      dsimp only [B_norm_S]; unfold egloRSBnormS egloRSBaff egloRSDeltaMax egloRSvarB egloRSerrE egloRSstepB egloRSe1
      unfold certAlphaDiscDerivMax certAlphaDiscStepLip
      have := certBand1RateConst_pos.le; have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity
    have hAstep0 : 0 ≤ A_step_S := by
      dsimp only [A_step_S]; unfold egloRSAstepS egloRSHslMax egloRSPthinMax egloRSDeltaMax egloRSvarB egloRSerrE egloRSstepB egloRSe1
      unfold certAlphaDiscDerivMax certAlphaDiscStepLip
      have := certBand1RateConst_pos.le; have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity
    have hLamPos : 0 < lam_S := by
      dsimp only [lam_S]; have := egloEClock_pos p n 0; positivity
    -- Bound Piece 1 (`2 * R_F * max 1 N * B_norm_S * A_step_S ≤ (1/2) * lam_S ^ 2`):
    have hTerm1 : R_F * (2 * (max 1 (N : ℝ) * (B_norm_S * A_step_S))) ≤ (1 / 2 : ℝ) * lam_S ^ 2 := by
      have hLHS : R_F * (2 * (max 1 (N : ℝ) * (B_norm_S * A_step_S))) ≤
          (4 * C_B_S * C_A_S) * R_F * ((n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 4) * egloSScale n m := by
        calc R_F * (2 * (max 1 (N : ℝ) * (B_norm_S * A_step_S)))
            ≤ R_F * (2 * ((2 * (n : ℝ)) * ((C_B_S * ((n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 3)) *
                (C_A_S * (Real.log (n : ℝ) / (n : ℝ)) * egloSScale n m)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul hMaxNLe2n (mul_le_mul hBnormLe hAstepLe hAstep0 (by positivity))
                  (mul_nonneg hBnorm0 hAstep0) (by positivity)) (by norm_num)) (by dsimp only [R_F]; positivity)
          _ = (4 * C_B_S * C_A_S) * R_F * ((n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 4) * egloSScale n m := by
              field_simp [hnPos.ne'] <;> ring
      have hLamLo : c_lam_S * ((n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1)) * egloSScale n m ≤ lam_S := by
        have h1 := mul_le_mul hCSGe1 hE0Lo (by positivity) (by linarith only [hCSGe1])
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hcLamPos.le) hSPos.le
        dsimp only [lam_S, c_lam_S] at h2 ⊢
        linarith only [h2,
          show 1 / (4 * (1 + 2 * R_tot_2) * card2) * (1 * (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1)) * egloSScale n m =
            1 / (4 * (1 + 2 * R_tot_2) * card2) * (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) * egloSScale n m by ring,
          show 1 / (4 * (1 + 2 * R_tot_2) * card2) * (egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5)) * egloSScale n m =
            1 / (4 * (1 + 2 * R_tot_2) * card2) * egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m by ring]
      have hLamSqLo : (1 / 4 : ℝ) * (c_lam_S ^ 2) * ((n : ℝ) ^ (3 - (127 / 100 : ℝ) * p.eta1)) * Real.log (n : ℝ) * egloSScale n m ≤ lam_S ^ 2 := by
        have hSq := pow_le_pow_left₀ (by positivity) hLamLo 2
        have hPow : ((n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1)) ^ 2 = (n : ℝ) ^ (-(60 / 100 : ℝ) * p.eta1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]; congr 1; push_cast; ring
        have hScLo2 : (1 / 4 : ℝ) * (n : ℝ) ^ (3 - (2 / 3 : ℝ) * p.eta1) * Real.log (n : ℝ) ≤ egloSScale n m := by
          unfold egloSScale
          have h1 := mul_le_mul_of_nonneg_left hScGePow (mul_nonneg hnPos.le hLogPos.le)
          have h2 : (n : ℝ) * Real.log (n : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1)) =
              (1 / 4 : ℝ) * (n : ℝ) ^ (3 - (2 / 3 : ℝ) * p.eta1) * Real.log (n : ℝ) := by
            rw [show (n : ℝ) * Real.log (n : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1)) =
              (1 / 4 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1)) * Real.log (n : ℝ) by rw [Real.rpow_one] <;> ring,
              ← Real.rpow_add hnPos]; congr 3; ring
          linarith only [h1, h2, show (n : ℝ) * Real.log (n : ℝ) * egloScaleB n m = (n : ℝ) * Real.log (n : ℝ) * egloScaleB n m by ring]
        have hPowComb : (n : ℝ) ^ (3 - (127 / 100 : ℝ) * p.eta1) ≤
            (n : ℝ) ^ (-(60 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ (3 - (2 / 3 : ℝ) * p.eta1) := by
          rw [← Real.rpow_add hnPos]
          exact Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hEtaPos])
        calc (1 / 4 : ℝ) * (c_lam_S ^ 2) * ((n : ℝ) ^ (3 - (127 / 100 : ℝ) * p.eta1)) * Real.log (n : ℝ) * egloSScale n m
            ≤ (1 / 4 : ℝ) * (c_lam_S ^ 2) * ((n : ℝ) ^ (-(60 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ (3 - (2 / 3 : ℝ) * p.eta1)) * Real.log (n : ℝ) * egloSScale n m :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowComb (by positivity)) hLogPos.le) hSPos.le
          _ = (c_lam_S ^ 2) * ((n : ℝ) ^ (-(60 / 100 : ℝ) * p.eta1)) * ((1 / 4 : ℝ) * (n : ℝ) ^ (3 - (2 / 3 : ℝ) * p.eta1) * Real.log (n : ℝ)) * egloSScale n m := by ring
          _ ≤ (c_lam_S ^ 2) * ((n : ℝ) ^ (-(60 / 100 : ℝ) * p.eta1)) * egloSScale n m * egloSScale n m :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScLo2 (by positivity)) hSPos.le
          _ = (c_lam_S * ((n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1)) * egloSScale n m) ^ 2 := by
              rw [mul_pow, mul_pow, hPow] <;> ring
          _ ≤ lam_S ^ 2 := hSq
      have hR1 := hNrat1 n hnRat1
      have hPow1 : R_F * ((n : ℝ) ^ 2) * ((n : ℝ) ^ (1 / 2 : ℝ)) ≤ (n : ℝ) ^ (3 - (127 / 100 : ℝ) * p.eta1) := by
        dsimp only [R_F]
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
        exact Real.rpow_le_rpow_of_exponent_le hnGe1 (by push_cast; linarith only [hEtaSmall.1])
      have hC1 : (4 * C_B_S * C_A_S) * ((Real.log (n : ℝ)) ^ 3) ≤ ((1 / 8 : ℝ) * (c_lam_S ^ 2)) * ((n : ℝ) ^ (1 / 2 : ℝ)) := by
        have hEq : (4 * C_B_S * C_A_S) * ((Real.log (n : ℝ)) ^ 3) =
            ((1 / 8 : ℝ) * (c_lam_S ^ 2)) * ((32 * C_B_S * C_A_S) / (c_lam_S ^ 2) * ((Real.log (n : ℝ)) ^ 3)) := by
          field_simp [hcLamPos.ne'] <;> ring
        rw [hEq]; exact mul_le_mul_of_nonneg_left hR1 (by positivity)
      have hMid := mul_le_mul_of_nonneg_right hC1 (show 0 ≤ R_F * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * egloSScale n m by dsimp only [R_F]; positivity)
      have hPowM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow1 (show 0 ≤ (1 / 8 : ℝ) * (c_lam_S ^ 2) by positivity))
        (mul_nonneg hLogPos.le hSPos.le)
      linarith only [hLHS, hMid, hPowM, hLamSqLo,
        show (4 * C_B_S * C_A_S) * (Real.log (n : ℝ)) ^ 3 * (R_F * (n : ℝ) ^ 2 * Real.log (n : ℝ) * egloSScale n m) =
          (4 * C_B_S * C_A_S) * R_F * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 4 * egloSScale n m by ring,
        show (1 / 8 : ℝ) * c_lam_S ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) * (R_F * (n : ℝ) ^ 2 * Real.log (n : ℝ) * egloSScale n m) =
          (1 / 8 : ℝ) * c_lam_S ^ 2 * (R_F * (n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ)) * (Real.log (n : ℝ) * egloSScale n m) by ring,
        show (1 / 8 : ℝ) * c_lam_S ^ 2 * (n : ℝ) ^ (3 - (127 / 100 : ℝ) * p.eta1) * (Real.log (n : ℝ) * egloSScale n m) =
          (1 / 2 : ℝ) * ((1 / 4 : ℝ) * c_lam_S ^ 2 * (n : ℝ) ^ (3 - (127 / 100 : ℝ) * p.eta1) * Real.log (n : ℝ) * egloSScale n m) by ring]
    -- Bound Piece 2 (`R_F * 2 * ((2 * B_norm_S) * lam_S / 3) ≤ (1/2) * lam_S ^ 2`):
    have hTerm2 : R_F * (2 * ((2 * B_norm_S) * lam_S / 3)) ≤ (1 / 2 : ℝ) * lam_S ^ 2 := by
      have hLamLo : (1 / 4 : ℝ) * c_lam_S * ((n : ℝ) ^ (3 - (97 / 100 : ℝ) * p.eta1)) * Real.log (n : ℝ) ≤ lam_S := by
        dsimp only [lam_S, c_lam_S]
        have hScLo2 : (1 / 4 : ℝ) * (n : ℝ) ^ (3 - (2 / 3 : ℝ) * p.eta1) * Real.log (n : ℝ) ≤ egloSScale n m := by
          unfold egloSScale
          have h1 := mul_le_mul_of_nonneg_left hScGePow (mul_nonneg hnPos.le hLogPos.le)
          have h2 : (n : ℝ) * Real.log (n : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1)) =
              (1 / 4 : ℝ) * (n : ℝ) ^ (3 - (2 / 3 : ℝ) * p.eta1) * Real.log (n : ℝ) := by
            rw [show (n : ℝ) * Real.log (n : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1)) =
              (1 / 4 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1)) * Real.log (n : ℝ) by rw [Real.rpow_one] <;> ring,
              ← Real.rpow_add hnPos]; congr 3; ring
          linarith only [h1, h2]
        have hPowComb : (n : ℝ) ^ (3 - (97 / 100 : ℝ) * p.eta1) ≤
            (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ (3 - (2 / 3 : ℝ) * p.eta1) := by
          rw [← Real.rpow_add hnPos]
          exact Real.rpow_le_rpow_of_exponent_le hnGe1 (by linarith only [hEtaPos])
        have hM1 := mul_le_mul hE0Lo hScLo2 (by positivity) (Real.rpow_nonneg (egloEClock_pos p n 0).le _)
        have hM2 := mul_le_mul hCSGe1 hM1 (by positivity) (by linarith only [hCSGe1])
        have hM3 := mul_le_mul_of_nonneg_left hM2 (by positivity : 0 ≤ 1 / (4 * (1 + 2 * R_tot_2) * card2))
        have hM0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowComb (by positivity : 0 ≤ (1 / 4 : ℝ) * (1 / (4 * (1 + 2 * R_tot_2) * card2)))) hLogPos.le
        linarith only [hM0, hM3,
          show (1 / 4 : ℝ) * (1 / (4 * (1 + 2 * R_tot_2) * card2)) *
            ((n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ (3 - (2 / 3 : ℝ) * p.eta1)) * Real.log (n : ℝ) =
            1 / (4 * (1 + 2 * R_tot_2) * card2) * (1 * ((n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) *
              ((1 / 4 : ℝ) * (n : ℝ) ^ (3 - (2 / 3 : ℝ) * p.eta1) * Real.log (n : ℝ)))) by ring,
          show 1 / (4 * (1 + 2 * R_tot_2) * card2) * (egloCS p q n * ((egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m)) =
            1 / (4 * (1 + 2 * R_tot_2) * card2) * egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m by ring]
      have hR2 := hNrat2 n hnRat2
      have hPow2 : R_F * ((n : ℝ) ^ 2) * ((n : ℝ) ^ (1 / 2 : ℝ)) ≤ (n : ℝ) ^ (3 - (97 / 100 : ℝ) * p.eta1) := by
        dsimp only [R_F]
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
        exact Real.rpow_le_rpow_of_exponent_le hnGe1 (by push_cast; linarith only [hEtaSmall.1])
      have hSub : R_F * (2 * B_norm_S) ≤ (1 / 2 : ℝ) * lam_S := by
        have h1 : R_F * (2 * B_norm_S) ≤ (2 * C_B_S) * R_F * ((n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 3) := by
          have hM := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBnormLe (by norm_num : (0 : ℝ) ≤ 2)) (show (0 : ℝ) ≤ R_F by dsimp only [R_F]; positivity)
          linarith only [hM, show R_F * (2 * (C_B_S * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3)) =
            (2 * C_B_S) * R_F * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 by ring]
        have hC2 : (2 * C_B_S) * ((Real.log (n : ℝ)) ^ 2) ≤ ((1 / 8 : ℝ) * c_lam_S) * ((n : ℝ) ^ (1 / 2 : ℝ)) := by
          have hEq : (2 * C_B_S) * ((Real.log (n : ℝ)) ^ 2) = ((1 / 8 : ℝ) * c_lam_S) * ((16 * C_B_S) / c_lam_S * ((Real.log (n : ℝ)) ^ 2)) := by
            field_simp [hcLamPos.ne'] <;> ring
          rw [hEq]; exact mul_le_mul_of_nonneg_left hR2 (by positivity)
        have hMid := mul_le_mul_of_nonneg_right hC2 (show 0 ≤ R_F * ((n : ℝ) ^ 2) * Real.log (n : ℝ) by dsimp only [R_F]; positivity)
        have hPowM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow2 (show 0 ≤ (1 / 8 : ℝ) * c_lam_S by positivity)) hLogPos.le
        linarith only [h1, hMid, hPowM, hLamLo,
          show (2 * C_B_S) * (Real.log (n : ℝ)) ^ 2 * (R_F * (n : ℝ) ^ 2 * Real.log (n : ℝ)) =
            (2 * C_B_S) * R_F * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 by ring,
          show (1 / 8 : ℝ) * c_lam_S * (n : ℝ) ^ (1 / 2 : ℝ) * (R_F * (n : ℝ) ^ 2 * Real.log (n : ℝ)) =
            (1 / 8 : ℝ) * c_lam_S * (R_F * (n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ)) * Real.log (n : ℝ) by ring,
          show (1 / 8 : ℝ) * c_lam_S * (n : ℝ) ^ (3 - (97 / 100 : ℝ) * p.eta1) * Real.log (n : ℝ) =
            (1 / 2 : ℝ) * ((1 / 4 : ℝ) * c_lam_S * (n : ℝ) ^ (3 - (97 / 100 : ℝ) * p.eta1) * Real.log (n : ℝ)) by ring]
      have hMul := mul_le_mul_of_nonneg_right hSub hLamPos.le
      have hB2NN : 0 ≤ R_F * (2 * B_norm_S) * lam_S := by dsimp only [R_F]; positivity
      linarith only [hMul, hB2NN,
        show R_F * (2 * ((2 * B_norm_S) * lam_S / 3)) = (2 / 3 : ℝ) * (R_F * (2 * B_norm_S) * lam_S) by ring,
        show (1 / 2 : ℝ) * lam_S * lam_S = (1 / 2 : ℝ) * lam_S ^ 2 by ring]
    linarith only [hTerm1, hTerm2,
      show R_F * (2 * (max 1 (N : ℝ) * (B_norm_S * A_step_S) + (2 * B_norm_S) * lam_S / 3)) =
        R_F * (2 * (max 1 (N : ℝ) * (B_norm_S * A_step_S))) + R_F * (2 * ((2 * B_norm_S) * lam_S / 3)) by ring]
  -- (4) Assembled 1-step drift cap (8 pieces, each ≤ (1/16) * p.c0 * egloCS * (ln n / n) * e(j)^{6/5} * egloSScale!):
  refine ⟨hPart1a, hPart1b, hPart2, hPart3, fun j hj => ?_⟩
  intro c_qRef_eff' Q_min p_col_max M_4cyc M_cone R1_max H_sl_max P_thin_max Δ_max δ_Y_j ε_Y_j
    osc_T3 osc_W D1' D2' pairCap1 pairCap errE varB e_single B0 E_u M_whStep M_whTot M_F_j M_T2
    Δ_pick_j ε_ratio createR_err_j
  have hEClk := egloEClock_rpow_sixfifths_bounds hn3 hj
  have hEPos : 0 < egloEClock p n j := egloEClock_pos p n j
  have hEPowPos : 0 < (egloEClock p n j) ^ ((6 : ℝ) / 5) := Real.rpow_pos_of_pos hEPos _
  have hBasePos : 0 < (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m := by positivity
  -- Common `p_col_max`, `pairCap`, `pairCap1`, `e_single`, `E_u` upper bounds:
  have hExtLe : (extMomentOrder n : ℝ) ≤ 3 * ((Real.log (n : ℝ)) ^ 2) := by
    have h1 : (extMomentOrder n : ℝ) ≤ ((Real.log (n : ℝ)) ^ 2) + 2 := by
      unfold extMomentOrder; push_cast
      have hC := Nat.ceil_lt_add_one (sq_nonneg (Real.log (n : ℝ)))
      linarith only [hC]
    have h2 : (2 : ℝ) ≤ 2 * ((Real.log (n : ℝ)) ^ 2) := by nlinarith only [hLogGe1]
    linarith only [h1, h2]
  have hPcolLe : p_col_max ≤ C_pcolA * ((n : ℝ) ^ (-(1 : ℝ) - p.eta1)) +
      C_pcolB * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (96 / 100 : ℝ) * certEps0)) := by
    have h1 : (n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2)) ≤ 2 * ((n : ℝ) ^ (-(1 : ℝ) - p.eta1)) := by
      have hRB2PosR : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2Pos
      have hEq : 2 * ((n : ℝ) ^ (-(1 : ℝ) - p.eta1)) = (n : ℝ) / (((n : ℝ) ^ p.eta1 / 2) * ((n : ℝ) ^ 2)) := by
        rw [show -(1 : ℝ) - p.eta1 = -(1 + p.eta1) by ring, Real.rpow_neg hnPos.le, Real.rpow_add hnPos, Real.rpow_one]
        field_simp [hnPos.ne', (Real.rpow_pos_of_pos hnPos _).ne']
      rw [hEq]
      exact div_le_div_of_nonneg_left hnPos.le (by positivity) (mul_le_mul_of_nonneg_right hRB2Lo (sq_nonneg _))
    have h2 : (extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
        3 * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (96 / 100 : ℝ) * certEps0)) := by
      rw [show -(1 : ℝ) - (96 / 100 : ℝ) * certEps0 = -(1 + (96 / 100 : ℝ) * certEps0) by ring, Real.rpow_neg hnPos.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hExtLe (Real.rpow_pos_of_pos hnPos _).le
    have hA := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell by positivity)
    have hB := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff by positivity)
    dsimp only [p_col_max, C_pcolA, C_pcolB, c_qRef_eff', c_qRef_eff] at hA hB ⊢
    linarith only [hA, hB]
  have hSubPow : ∀ {e₁ e₂ : ℝ}, e₁ ≤ e₂ → (n : ℝ) ^ e₁ ≤ (n : ℝ) ^ e₂ := fun h => Real.rpow_le_rpow_of_exponent_le hnGe1 h
  have hPow939 : (2 + M_4cyc + M_cone) / Q_min ≤ (4 / c_qRef_eff) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
    have hE0 : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
    have hM4Le : M_4cyc ≤ (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) := le_rfl
    have hMcLe : M_cone ≤ (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) := hSubPow (by linarith only [hE0])
    have h1Le : (1 : ℝ) ≤ (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) := Real.one_le_rpow hnGe1 (by linarith only [hE0])
    have hNum : 2 + M_4cyc + M_cone ≤ 4 * (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) := by linarith only [hM4Le, hMcLe, h1Le]
    have hQPos : 0 < Q_min := by dsimp only [Q_min, c_qRef_eff']; positivity
    calc (2 + M_4cyc + M_cone) / Q_min
        ≤ (4 * (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)) / (c_qRef_eff * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) :=
          div_le_div_of_nonneg_right hNum hQPos.le
      _ = (4 / c_qRef_eff) * ((n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := by ring
      _ = (4 / c_qRef_eff) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
          rw [← Real.rpow_sub hnPos]; congr 2; ring
  have hSqLin : (R1_max + H_sl_max + P_thin_max) ^ 2 ≤ (C_lin ^ 2) * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
    have hSum : R1_max + H_sl_max + P_thin_max ≤ C_lin * (Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp only [R1_max, H_sl_max, P_thin_max, C_lin]; rw [hHslEq, hPthEq]; linarith only [hR1Log]
    have hSq := pow_le_pow_left₀ (by dsimp only [R1_max, H_sl_max, P_thin_max]; unfold egloRSHslMax egloRSPthinMax certAlphaDiscDerivMax; have := certBand1RateConst_pos.le; positivity) hSum 2
    have hInv2 : 1 / ((n : ℝ) ^ 2) ≤ (n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0) := by
      rw [one_div, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hnPos.le]
      exact hSubPow (by unfold certEps0; norm_num)
    calc (R1_max + H_sl_max + P_thin_max) ^ 2
        ≤ (C_lin * (Real.log (n : ℝ) / (n : ℝ))) ^ 2 := hSq
      _ = (C_lin ^ 2) * ((Real.log (n : ℝ)) ^ 2) * (1 / ((n : ℝ) ^ 2)) := by ring
      _ ≤ (C_lin ^ 2) * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) :=
          mul_le_mul_of_nonneg_left hInv2 (by positivity)
  have hLogSqGe1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ hLogGe1
  have hPairCapLe : pairCap ≤ C_pcolA * ((n : ℝ) ^ (-(1 : ℝ) - p.eta1)) +
      (C_pcolB + C_pairCore) * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
    have hPow96 : (n : ℝ) ^ (-(1 : ℝ) - (96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0) :=
      hSubPow (by unfold certEps0; norm_num)
    have hPB := mul_le_mul_of_nonneg_left hPow96 (show 0 ≤ C_pcolB * ((Real.log (n : ℝ)) ^ 2) by positivity)
    have h4L := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogSqGe1 (show 0 ≤ 4 / c_qRef_eff by positivity))
      (Real.rpow_nonneg hnPos.le (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0))
    dsimp only [pairCap, C_pairCore]
    linarith only [hPcolLe, hPB, hPow939, h4L, hSqLin]
  have hPow2To939 : 1 / ((n : ℝ) ^ 2) ≤ (n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0) := by
    rw [one_div, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hnPos.le]
    exact hSubPow (by unfold certEps0; norm_num)
  have hInvN939 : (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2) ≤ ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hPow2To939 (sq_nonneg _)
  have hLogOverN2 : Real.log (n : ℝ) / ((n : ℝ) ^ 2) ≤ ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) :=
    le_trans (div_le_div_of_nonneg_right (by rw [sq]; exact by simpa only [mul_one] using mul_le_mul_of_nonneg_left hLogGe1 hLogPos.le) (sq_nonneg _)) hInvN939
  have hPow96to939 : (n : ℝ) ^ (-(1 : ℝ) - (96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0) :=
    hSubPow (by unfold certEps0; norm_num)
  have hPairCap1Le : pairCap1 ≤ (2 / c_qRef_eff + 4 * C_lin ^ 2) * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
    have h2Q : 2 / Q_min ≤ (2 / c_qRef_eff) * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
      have hEq : 2 / Q_min = (2 / c_qRef_eff) * ((n : ℝ) ^ (-(1 : ℝ) - (96 / 100 : ℝ) * certEps0)) := by
        dsimp only [Q_min, c_qRef_eff']
        rw [show -(1 : ℝ) - (96 / 100 : ℝ) * certEps0 = -(1 + (96 / 100 : ℝ) * certEps0) by ring, Real.rpow_neg hnPos.le, div_mul_eq_div_div]
        ring
      rw [hEq]
      calc (2 / c_qRef_eff) * ((n : ℝ) ^ (-(1 : ℝ) - (96 / 100 : ℝ) * certEps0))
          ≤ (2 / c_qRef_eff) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := mul_le_mul_of_nonneg_left hPow96to939 (by positivity)
        _ = (2 / c_qRef_eff) * 1 * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by ring
        _ ≤ (2 / c_qRef_eff) * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogSqGe1 (by positivity)) (Real.rpow_nonneg hnPos.le _)
    dsimp only [pairCap1]; linarith only [h2Q, hSqLin]
  -- Group Pieces 1, 2, 3, 4 into two clean powers (`n^{-1 - η₁}` and `(ln n)² * n^{-1 - 0.939 ε₀}`):
  have hLogOverNGe : (n : ℝ) ^ (-(1 : ℝ) - (30 / 100 : ℝ) * p.eta1) ≤
      (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
    have hEq : (n : ℝ) ^ (-(1 : ℝ) - (30 / 100 : ℝ) * p.eta1) = (1 / (n : ℝ)) * (n : ℝ) ^ (-(30 / 100 : ℝ) * p.eta1) := by
      rw [show -(1 : ℝ) - (30 / 100 : ℝ) * p.eta1 = -(1 : ℝ) + (-(30 / 100 : ℝ) * p.eta1) by ring,
        Real.rpow_add hnPos, Real.rpow_neg_one, one_div]
    rw [hEq]
    exact mul_le_mul (div_le_div_of_nonneg_right hLogGe1 hnPos.le) hEClk.1 (Real.rpow_nonneg hnPos.le _) (by positivity)
  have hPiece1234 :
      (61440008 * egloSScale n m) *
        (card2 * (2 * (H_sl_max * P_thin_max) + (2 * ((D2' : ℝ) ^ 3)) * pairCap) +
         certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (2 * Δ_max) ^ 2 +
         8 * Δ_max * (D_r * R1_max)) +
      card2 * (((1024 * (160000 : ℝ) / c_beta) * (egloSScale n m / (n : ℝ))) * (2 * D_r * R1_max + 2 * P_thin_max) +
        p_col_max * (61440008 * K_ref * egloSScale n m)) +
      M_whTot * (2 * (card1D * errE) + varB ^ 2) +
      2 * (((320000 : ℝ) / (n : ℝ)) * (E_u + (card1D * errE) * (3 * B0) + varB * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)) +
           ((160000 : ℝ) / ((n : ℝ) ^ 2)) * (varB * (3 * B0) + (1 + varB) * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0))) ≤
      ((1 / 16 : ℝ) * p.c0) * egloCS p q n * (Real.log (n : ℝ) / (n : ℝ)) *
        (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m := by
    have hP1 : (61440008 * egloSScale n m) *
          (card2 * (2 * (H_sl_max * P_thin_max) + (2 * ((D2' : ℝ) ^ 3)) * pairCap) +
           certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (2 * Δ_max) ^ 2 +
           8 * Δ_max * (D_r * R1_max)) ≤
        (C_p1_A * ((n : ℝ) ^ (-(1 : ℝ) - p.eta1)) +
         C_p1_B * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0))) * egloSScale n m := by
      have hHP : H_sl_max * P_thin_max ≤ (C_Hsl * C_Pth) * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
        dsimp only [H_sl_max, P_thin_max]; rw [hHslEq, hPthEq]
        have hEq : C_Hsl * (Real.log (n : ℝ) / (n : ℝ)) * (C_Pth * (Real.log (n : ℝ) / (n : ℝ))) =
            (C_Hsl * C_Pth) * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2)) := by ring
        rw [hEq]; exact le_trans (mul_le_mul_of_nonneg_left hInvN939 (mul_nonneg hCHsl0 hCPth0)) (le_of_eq (by ring))
      have hD2Sq : (2 * Δ_max) ^ 2 ≤ (4 * C_Δ ^ 2) * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
        dsimp only [Δ_max]; rw [hΔLe]
        have hEq : (2 * (C_Δ * (Real.log (n : ℝ) / (n : ℝ)))) ^ 2 = (4 * C_Δ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2)) := by ring
        rw [hEq]; exact le_trans (mul_le_mul_of_nonneg_left hInvN939 (by positivity)) (le_of_eq (by ring))
      have hDR1 : 8 * Δ_max * (D_r * R1_max) ≤ (8 * C_Δ * (D_r * certBand1RateConst)) * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
        dsimp only [Δ_max, R1_max]; rw [hΔLe]
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR1Log (Nat.cast_nonneg (α := ℝ) (Fintype.card (PaperBand1DirIdx p.R0))))
          (show 0 ≤ 8 * (C_Δ * (Real.log (n : ℝ) / (n : ℝ))) by positivity)
        have hEq : 8 * (C_Δ * (Real.log (n : ℝ) / (n : ℝ))) * (D_r * (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)))) =
            (8 * C_Δ * (D_r * certBand1RateConst)) * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2)) := by ring
        exact le_trans h1 (by rw [hEq]; exact le_trans (mul_le_mul_of_nonneg_left hInvN939 (by have := certBand1RateConst_pos.le; positivity)) (le_of_eq (by ring)))
      have hLipT : certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) ≤
          certAlphaDiscStepLip * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hLogOverN2 (by unfold certAlphaDiscStepLip; norm_num)
      have hInner : card2 * (2 * (H_sl_max * P_thin_max) + (2 * ((D2' : ℝ) ^ 3)) * pairCap) +
            certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (2 * Δ_max) ^ 2 +
            8 * Δ_max * (D_r * R1_max) ≤
          (card2 * (2 * ((D2 : ℝ) ^ 3)) * C_pcolA) * ((n : ℝ) ^ (-(1 : ℝ) - p.eta1)) +
          (card2 * (2 * (C_Hsl * C_Pth) + 2 * ((D2 : ℝ) ^ 3) * (C_pcolB + C_pairCore)) +
            certAlphaDiscStepLip + 4 * C_Δ ^ 2 + 8 * C_Δ * (D_r * certBand1RateConst)) *
            ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
        have hM1 := mul_le_mul_of_nonneg_left hPairCapLe (show 0 ≤ 2 * ((D2 : ℝ) ^ 3) by positivity)
        have hIn : 2 * (H_sl_max * P_thin_max) + 2 * ((D2 : ℝ) ^ 3) * pairCap ≤
            (2 * ((D2 : ℝ) ^ 3) * C_pcolA) * ((n : ℝ) ^ (-(1 : ℝ) - p.eta1)) +
            (2 * (C_Hsl * C_Pth) + 2 * ((D2 : ℝ) ^ 3) * (C_pcolB + C_pairCore)) *
              ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
          linarith only [hHP, hM1,
            show 2 * ((D2 : ℝ) ^ 3) * (C_pcolA * (n : ℝ) ^ (-(1 : ℝ) - p.eta1) +
                (C_pcolB + C_pairCore) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) =
              (2 * ((D2 : ℝ) ^ 3) * C_pcolA) * (n : ℝ) ^ (-(1 : ℝ) - p.eta1) +
              (2 * ((D2 : ℝ) ^ 3) * (C_pcolB + C_pairCore)) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0) by ring]
        have hM2 := mul_le_mul_of_nonneg_left hIn hC2Pos.le
        dsimp only [D2', D2] at hM2 ⊢; linarith only [hM2, hLipT, hD2Sq, hDR1]
      have hFin := mul_le_mul_of_nonneg_left hInner (show 0 ≤ 61440008 * egloSScale n m by positivity)
      dsimp only [C_p1_A, C_p1_B]; linarith only [hFin]
    have hP2 : card2 * (((1024 * (160000 : ℝ) / c_beta) * (egloSScale n m / (n : ℝ))) * (2 * D_r * R1_max + 2 * P_thin_max) +
          p_col_max * (61440008 * K_ref * egloSScale n m)) ≤
        (C_p2_A * ((n : ℝ) ^ (-(1 : ℝ) - p.eta1)) +
         C_p2_B * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0))) * egloSScale n m := by
      have h2RP : 2 * D_r * R1_max + 2 * P_thin_max ≤ (2 * D_r * certBand1RateConst + 2 * C_Pth) * (Real.log (n : ℝ) / (n : ℝ)) := by
        dsimp only [R1_max, P_thin_max]; rw [hPthEq]
        have h1 := mul_le_mul_of_nonneg_left hR1Log (show 0 ≤ 2 * D_r by positivity)
        linarith only [h1]
      have hPickT : ((1024 * (160000 : ℝ) / c_beta) * (egloSScale n m / (n : ℝ))) * (2 * D_r * R1_max + 2 * P_thin_max) ≤
          ((1024 * (160000 : ℝ) / c_beta) * (2 * D_r * certBand1RateConst + 2 * C_Pth)) *
            ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) * egloSScale n m := by
        calc _ ≤ ((1024 * (160000 : ℝ) / c_beta) * (egloSScale n m / (n : ℝ))) *
              ((2 * D_r * certBand1RateConst + 2 * C_Pth) * (Real.log (n : ℝ) / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left h2RP (by positivity)
          _ = ((1024 * (160000 : ℝ) / c_beta) * (2 * D_r * certBand1RateConst + 2 * C_Pth)) *
              (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) * egloSScale n m := by ring
          _ ≤ ((1024 * (160000 : ℝ) / c_beta) * (2 * D_r * certBand1RateConst + 2 * C_Pth)) *
              (((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0))) * egloSScale n m :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogOverN2 (by have := certBand1RateConst_pos.le; positivity)) hSPos.le
          _ = _ := by ring
      have hPcol939 : p_col_max ≤ C_pcolA * ((n : ℝ) ^ (-(1 : ℝ) - p.eta1)) +
          C_pcolB * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
        have hB := mul_le_mul_of_nonneg_left hPow96to939 (show 0 ≤ C_pcolB * ((Real.log (n : ℝ)) ^ 2) by positivity)
        linarith only [hPcolLe, hB]
      have hAllT := mul_le_mul_of_nonneg_right hPcol939 (show 0 ≤ 61440008 * K_ref * egloSScale n m by positivity)
      have hSum := mul_le_mul_of_nonneg_left (add_le_add hPickT hAllT) hC2Pos.le
      dsimp only [C_p2_A, C_p2_B]; linarith only [hSum]
    have hP3 : M_whTot * (2 * (card1D * errE) + varB ^ 2) ≤
        C_p3 * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) * egloSScale n m := by
      have h1 : 2 * (card1D * errE) + varB ^ 2 ≤ (2 * (card1D * C_errE) + C_varB ^ 2) * (1 / ((n : ℝ) ^ 2)) := by
        have hV2 : varB ^ 2 ≤ (C_varB ^ 2) * (1 / ((n : ℝ) ^ 2)) := by
          have h0 : 0 ≤ varB := by dsimp only [varB]; unfold egloRSvarB egloRSerrE egloRSstepB egloRSe1; have := certBand1RateConst_pos.le; have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity
          have hSq := pow_le_pow_left₀ h0 hVarBLe 2
          linarith only [hSq, show (C_varB / (n : ℝ)) ^ 2 = C_varB ^ 2 * (1 / (n : ℝ) ^ 2) by ring]
        have hE2 := mul_le_mul_of_nonneg_left hErrELe (show 0 ≤ 2 * card1D by positivity)
        linarith only [hE2, hV2, show 2 * card1D * (C_errE / (n : ℝ) ^ 2) = 2 * (card1D * C_errE) * (1 / (n : ℝ) ^ 2) by ring]
      have h2 : 1 / ((n : ℝ) ^ 2) ≤ ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
        calc 1 / ((n : ℝ) ^ 2) ≤ 1 * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by rw [one_mul]; exact hPow2To939
          _ ≤ ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) :=
              mul_le_mul_of_nonneg_right hLogSqGe1 (Real.rpow_nonneg hnPos.le _)
      have h3 := mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))) (show 0 ≤ M_whTot by dsimp only [M_whTot]; positivity)
      dsimp only [M_whTot, C_p3] at h3 ⊢; linarith only [h3]
    have hP4 : 2 * (((320000 : ℝ) / (n : ℝ)) * (E_u + (card1D * errE) * (3 * B0) + varB * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)) +
           ((160000 : ℝ) / ((n : ℝ) ^ 2)) * (varB * (3 * B0) + (1 + varB) * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0))) ≤
        C_p4 * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) * egloSScale n m := by
      have hRS : egloRScale n m = (n : ℝ) * egloSScale n m := by unfold egloRScale egloSScale; ring
      have hB0Eq : B0 = 64 * (n : ℝ) * egloSScale n m := by dsimp only [B0]; rw [hRS]; ring
      have hB0Pos : 0 < B0 := by dsimp only [B0]; positivity
      have hδYjLe : δ_Y_j ≤ Real.log (n : ℝ) / (n : ℝ) := by
        dsimp only [δ_Y_j]
        have hE1 : egloEClock p n j ≤ (n : ℝ) ^ (-(p.eta1 / 8)) := (egloEClock_bounds p (by omega : 1 < n) le_rfl hj).2.1
        have h7B := hNd7B n hnD7B
        have hCstkLog : C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j ≤ 1 := by
          have hPowPos : 0 < (n : ℝ) ^ ((15 / 1000 : ℝ) * p.eta1) := Real.rpow_pos_of_pos hnPos _
          have hP1 : (n : ℝ) ^ (-(p.eta1 / 8)) ≤ (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1) := hSubPow (by linarith only [hEtaPos])
          have hP2 : C_stk * (Real.log (n : ℝ)) ^ A_stk ≤ (n : ℝ) ^ ((15 / 1000 : ℝ) * p.eta1) := by
            have h1 : (32 / p.c0) * C_p7_B * (Real.log (n : ℝ)) ^ A_stk ≤ (n : ℝ) ^ ((15 / 1000 : ℝ) * p.eta1) := h7B
            have hScale : C_stk ≤ (32 / p.c0) * C_p7_B := by
              dsimp only [C_p7_B]
              have hC0Le1 : p.c0 ≤ 1 := by linarith only [p.c0_le_eta1_div_8, hEtaSmall.1]
              have hDivGe1 : (1 : ℝ) ≤ 32 / p.c0 := by rw [le_div_iff₀ hc0Pos]; linarith only [hC0Le1]
              nlinarith only [hCstk, hDivGe1]
            exact le_trans (mul_le_mul_of_nonneg_right hScale (pow_nonneg hLogPos.le _)) h1
          calc C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j
              ≤ (n : ℝ) ^ ((15 / 1000 : ℝ) * p.eta1) * (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1) :=
                mul_le_mul hP2 (le_trans hE1 hP1) hEPos.le hPowPos.le
            _ = 1 := by rw [← Real.rpow_add hnPos]; simp
        calc δ_Y_j = (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) * (Real.log (n : ℝ) / (n : ℝ)) := by dsimp only [δ_Y_j] <;> ring
          _ ≤ 1 * (Real.log (n : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right hCstkLog (by positivity)
          _ = Real.log (n : ℝ) / (n : ℝ) := one_mul _
      have heSingleLe : e_single ≤ C_eSingle * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
        have hHP : H_sl_max * P_thin_max ≤ (C_Hsl * C_Pth) * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
          dsimp only [H_sl_max, P_thin_max]; rw [hHslEq, hPthEq]
          have hEq : C_Hsl * (Real.log (n : ℝ) / (n : ℝ)) * (C_Pth * (Real.log (n : ℝ) / (n : ℝ))) = (C_Hsl * C_Pth) * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2)) := by ring
          rw [hEq]; exact le_trans (mul_le_mul_of_nonneg_left hInvN939 (mul_nonneg hCHsl0 hCPth0)) (le_of_eq (by ring))
        have hLip : (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) ≤
            (certAlphaDiscStepLip / 2) * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hLogOverN2 (by unfold certAlphaDiscStepLip; norm_num)
        have hD2 : Δ_max ^ 2 ≤ (C_Δ ^ 2) * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
          dsimp only [Δ_max]; rw [hΔLe]
          have hEq : (C_Δ * (Real.log (n : ℝ) / (n : ℝ))) ^ 2 = (C_Δ ^ 2) * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2)) := by ring
          rw [hEq]; exact le_trans (mul_le_mul_of_nonneg_left hInvN939 (by positivity)) (le_of_eq (by ring))
        have hDR : 2 * Δ_max * (D_r * R1_max) ≤ (2 * C_Δ * (D_r * certBand1RateConst)) * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
          dsimp only [Δ_max, R1_max]; rw [hΔLe]
          have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR1Log (Nat.cast_nonneg (α := ℝ) (Fintype.card (PaperBand1DirIdx p.R0))))
            (show 0 ≤ 2 * (C_Δ * (Real.log (n : ℝ) / (n : ℝ))) by positivity)
          have hEq : 2 * (C_Δ * (Real.log (n : ℝ) / (n : ℝ))) * (D_r * (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)))) =
              (2 * C_Δ * (D_r * certBand1RateConst)) * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2)) := by ring
          exact le_trans h1 (by rw [hEq]; exact le_trans (mul_le_mul_of_nonneg_left hInvN939 (by have := certBand1RateConst_pos.le; positivity)) (le_of_eq (by ring)))
        have hM1 := mul_le_mul_of_nonneg_left hPairCap1Le (show 0 ≤ 2 * ((D1 : ℝ) ^ 3) by positivity)
        dsimp only [e_single, C_eSingle, D1', D1] at hM1 ⊢; linarith only [hHP, hM1, hLip, hD2, hDR]
      have hErr939 : errE ≤ C_errE * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
        calc errE ≤ C_errE * (1 / ((n : ℝ) ^ 2)) := by rw [mul_one_div]; exact hErrELe
          _ ≤ C_errE * (1 * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0))) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hPow2To939 hCerrE0
          _ ≤ C_errE * (((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLogSqGe1 (Real.rpow_nonneg hnPos.le _)) hCerrE0
          _ = _ := by ring
      have hEuLe : E_u ≤ C_Eu * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) * B0 := by
        have h1 := mul_le_mul_of_nonneg_left heSingleLe (show 0 ≤ 6 * card1D by positivity)
        have h2 := mul_le_mul_of_nonneg_left hErr939 (show 0 ≤ card1D by positivity)
        have h12 : 6 * card1D * e_single + card1D * errE ≤
            C_Eu * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
          dsimp only [C_Eu]; linarith only [h1, h2]
        have h3 := mul_le_mul_of_nonneg_right h12 hB0Pos.le
        dsimp only [E_u]; linarith only [h3]
      -- Also bound `E_u ≤ C_Eu * (ln n / n) * B0` (since `(ln n)^2 * n^{-1 - 0.939 ε₀} ≤ ln n / n`!):
      have h939LeLogN : ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) ≤ Real.log (n : ℝ) / (n : ℝ) := by
        have h1 : (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) =
            (Real.log (n : ℝ) / (n : ℝ)) * (Real.log (n : ℝ) * (n : ℝ) ^ (-(939 / 1000 : ℝ) * certEps0)) := by
          rw [show -(1 : ℝ) - (939 / 1000 : ℝ) * certEps0 = -(1 : ℝ) + (-(939 / 1000 : ℝ) * certEps0) by ring,
            Real.rpow_add hnPos, Real.rpow_neg_one] <;> ring
        rw [h1]
        have hLogLePow : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((939 / 1000 : ℝ) * certEps0) := by
          have hE0 : (0 : ℝ) < (939 / 1000 : ℝ) * certEps0 := by unfold certEps0; norm_num
          -- Use `hNd1B` (`C * (ln n)^2 ≤ n^{0.5 ε₀}`) or simpler: `ln n ≤ (n^{0.939 ε₀} - 1) / (0.939 ε₀)`?
          -- Even simpler: `n^{0.939 ε₀} ≥ n^{0.5 ε₀}`, and from `hNd1B` or `Real.log_le_rpow_div`:
          have hL := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnPos ((939 / 1000 : ℝ) * certEps0))
          rw [Real.log_rpow hnPos] at hL
          -- Wait: `0.939 * ε₀ * ln n ≤ n^{0.939 ε₀}` is weak; we need `ln n ≤ n^{0.939 ε₀}`!
          -- We HAVE `hNd1B`: `(32 / p.c0) * (C_p1_B + ...) * (ln n)^2 ≤ n^{0.5 ε₀}`! And `C_p1_B ≥ 61440008 * certAlphaDiscStepLip ≥ 1`!
          have hB1 := hNd1B n hnD1B
          have hCGe1 : (1 : ℝ) ≤ (32 / p.c0) * (C_p1_B + C_p2_B + C_p3 + C_p4) := by
            have h1 : (1 : ℝ) ≤ C_p1_B := by
              have hLipPos : (1 : ℝ) ≤ 61440008 * certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
              have hNN : 0 ≤ card2 * (2 * (C_Hsl * C_Pth) + 2 * ((D2 : ℝ) ^ 3) * (C_pcolB + C_pairCore)) +
                  4 * C_Δ ^ 2 + 8 * C_Δ * (D_r * certBand1RateConst) := by have := certBand1RateConst_pos.le; positivity
              dsimp only [C_p1_B]; linarith only [hLipPos, hNN]
            have hC0Le1 : p.c0 ≤ 1 := by linarith only [p.c0_le_eta1_div_8, hEtaSmall.1]
            have hDivGe1 : (1 : ℝ) ≤ 32 / p.c0 := by rw [le_div_iff₀ hc0Pos]; linarith only [hC0Le1]
            have hP234 : 0 ≤ C_p2_B + C_p3 + C_p4 := by
              dsimp only [C_p2_B, C_p3, C_p4, C_Eu]; have := certBand1RateConst_pos.le; positivity
            nlinarith only [h1, hDivGe1, hP234]
          have hLogLeSq' : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
            rw [sq]; exact by simpa only [mul_one] using mul_le_mul_of_nonneg_left hLogGe1 hLogPos.le
          have hSqLeHalf : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ ((1 / 2 : ℝ) * certEps0) := by
            have := mul_le_mul_of_nonneg_right hCGe1 (sq_nonneg (Real.log (n : ℝ)))
            linarith only [this, hB1]
          exact le_trans (le_trans hLogLeSq' hSqLeHalf) (hSubPow (by unfold certEps0; norm_num))
        have hProdLe1 : Real.log (n : ℝ) * (n : ℝ) ^ (-(939 / 1000 : ℝ) * certEps0) ≤ 1 := by
          calc Real.log (n : ℝ) * (n : ℝ) ^ (-(939 / 1000 : ℝ) * certEps0)
              ≤ (n : ℝ) ^ ((939 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ (-(939 / 1000 : ℝ) * certEps0) :=
                mul_le_mul_of_nonneg_right hLogLePow (Real.rpow_nonneg hnPos.le _)
            _ = 1 := by rw [← Real.rpow_add hnPos]; simp
        exact (mul_le_mul_of_nonneg_left hProdLe1 (by positivity)).trans (le_of_eq (mul_one _))
      have hCEu0 : 0 ≤ C_Eu := by dsimp only [C_Eu]; positivity
      have hEuLogN : E_u ≤ C_Eu * (Real.log (n : ℝ) / (n : ℝ)) * B0 :=
        calc E_u
            ≤ (C_Eu * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0))) * B0 := hEuLe
          _ = (C_Eu * (((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)))) * B0 := by ring
          _ ≤ (C_Eu * (Real.log (n : ℝ) / (n : ℝ))) * B0 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h939LeLogN hCEu0) hB0Pos.le
      have hInnerSum : E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0 ≤
          (C_Eu + 6 * D_r * certBand1RateConst + 6) * (Real.log (n : ℝ) / (n : ℝ)) * B0 := by
        have h6R : 6 * (D_r * R1_max) ≤ (6 * D_r * certBand1RateConst) * (Real.log (n : ℝ) / (n : ℝ)) := by
          dsimp only [R1_max]
          have h1 := mul_le_mul_of_nonneg_left hR1Log (show 0 ≤ 6 * D_r by positivity)
          linarith only [h1]
        have h1 := mul_le_mul_of_nonneg_right (show 6 * (D_r * R1_max) + 6 * δ_Y_j ≤ (6 * D_r * certBand1RateConst + 6) * (Real.log (n : ℝ) / (n : ℝ)) by linarith only [h6R, hδYjLe]) hB0Pos.le
        linarith only [hEuLogN, h1]
      have hVarNN : 0 ≤ varB := by
        dsimp only [varB]; unfold egloRSvarB egloRSerrE egloRSstepB egloRSe1
        have := certBand1RateConst_pos.le; have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity
      have hInnerNN : 0 ≤ E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0 := by
        dsimp only [E_u, e_single, pairCap1, Q_min, c_qRef_eff', errE, R1_max, H_sl_max, P_thin_max, Δ_max, δ_Y_j]
        unfold egloRSHslMax egloRSPthinMax egloRSDeltaMax egloRSerrE egloRSstepB egloRSe1 certAlphaDiscDerivMax certAlphaDiscStepLip
        have := certBand1RateConst_pos.le; have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity
      have hVarInner : varB * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0) ≤
          (C_varB * (C_Eu + 6 * D_r * certBand1RateConst + 6)) * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) * B0 := by
        calc varB * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)
            ≤ (C_varB / (n : ℝ)) * ((C_Eu + 6 * D_r * certBand1RateConst + 6) * (Real.log (n : ℝ) / (n : ℝ)) * B0) :=
              mul_le_mul hVarBLe hInnerSum hInnerNN (by positivity)
          _ = (C_varB * (C_Eu + 6 * D_r * certBand1RateConst + 6)) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) * B0 := by ring
          _ ≤ (C_varB * (C_Eu + 6 * D_r * certBand1RateConst + 6)) * (((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0))) * B0 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogOverN2 (by dsimp only [C_Eu]; have := certBand1RateConst_pos.le; positivity)) hB0Pos.le
          _ = _ := by ring
      have hBr1 : E_u + (card1D * errE) * (3 * B0) + varB * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0) ≤
          (C_Eu + 3 * card1D * C_errE + C_varB * (C_Eu + 6 * D_r * certBand1RateConst + 6)) *
            ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) * B0 := by
        have h3E := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hErr939 (show 0 ≤ 3 * card1D by positivity)) hB0Pos.le
        linarith only [hEuLe, h3E, hVarInner,
          show (card1D * errE) * (3 * B0) = (3 * card1D * errE) * B0 by ring,
          show (3 * card1D) * (C_errE * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) * B0 =
            (3 * card1D * C_errE) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0) * B0 by ring]
      have hVarLeC : varB ≤ C_varB := le_trans hVarBLe (div_le_self hCvarB0 hnGe1)
      have hBr2 : (1 / (n : ℝ)) * (varB * (3 * B0) + (1 + varB) * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)) ≤
          (3 * C_varB + (1 + C_varB) * (C_Eu + 6 * D_r * certBand1RateConst + 6)) *
            ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) * B0 := by
        have hA : (1 / (n : ℝ)) * (varB * (3 * B0)) ≤ (3 * C_varB) * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) * B0 := by
          calc (1 / (n : ℝ)) * (varB * (3 * B0))
              ≤ (1 / (n : ℝ)) * ((C_varB / (n : ℝ)) * (3 * B0)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hVarBLe (by positivity)) (by positivity)
            _ = (3 * C_varB) * (1 / ((n : ℝ) ^ 2)) * B0 := by ring
            _ ≤ (3 * C_varB) * (((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0))) * B0 := by
                have h2 : 1 / ((n : ℝ) ^ 2) ≤ ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by
                  calc 1 / ((n : ℝ) ^ 2) ≤ 1 * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) := by rw [one_mul]; exact hPow2To939
                    _ ≤ _ := mul_le_mul_of_nonneg_right hLogSqGe1 (Real.rpow_nonneg hnPos.le _)
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hB0Pos.le
            _ = _ := by ring
        have hB : (1 / (n : ℝ)) * ((1 + varB) * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)) ≤
            ((1 + C_varB) * (C_Eu + 6 * D_r * certBand1RateConst + 6)) *
              ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) * B0 := by
          calc _ ≤ (1 / (n : ℝ)) * ((1 + C_varB) * ((C_Eu + 6 * D_r * certBand1RateConst + 6) * (Real.log (n : ℝ) / (n : ℝ)) * B0)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only [hVarLeC]) hInnerSum hInnerNN (by linarith only [hCvarB0])) (by positivity)
            _ = ((1 + C_varB) * (C_Eu + 6 * D_r * certBand1RateConst + 6)) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) * B0 := by ring
            _ ≤ ((1 + C_varB) * (C_Eu + 6 * D_r * certBand1RateConst + 6)) *
                (((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0))) * B0 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogOverN2 (by dsimp only [C_Eu]; have := certBand1RateConst_pos.le; positivity)) hB0Pos.le
            _ = _ := by ring
        rw [mul_add]; linarith only [hA, hB]
      have hM1 := mul_le_mul_of_nonneg_left hBr1 (show 0 ≤ (320000 : ℝ) / (n : ℝ) by positivity)
      have hM2 := mul_le_mul_of_nonneg_left hBr2 (show 0 ≤ (160000 : ℝ) / (n : ℝ) by positivity)
      have hComb := mul_le_mul_of_nonneg_left (add_le_add hM1 hM2) (by norm_num : (0 : ℝ) ≤ 2)
      have hEqL : 2 * ((320000 : ℝ) / (n : ℝ) * (E_u + card1D * errE * (3 * B0) + varB * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)) +
          (160000 : ℝ) / (n : ℝ) * (1 / (n : ℝ) * (varB * (3 * B0) + (1 + varB) * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)))) =
        2 * (((320000 : ℝ) / (n : ℝ)) * (E_u + (card1D * errE) * (3 * B0) + varB * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)) +
          ((160000 : ℝ) / ((n : ℝ) ^ 2)) * (varB * (3 * B0) + (1 + varB) * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0))) := by ring
      have hEqR : 2 * ((320000 : ℝ) / (n : ℝ) * ((C_Eu + 3 * card1D * C_errE + C_varB * (C_Eu + 6 * D_r * certBand1RateConst + 6)) *
            (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0) * B0) +
          (160000 : ℝ) / (n : ℝ) * ((3 * C_varB + (1 + C_varB) * (C_Eu + 6 * D_r * certBand1RateConst + 6)) *
            (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0) * B0)) =
        C_p4 * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) * egloSScale n m := by
        rw [hB0Eq]; dsimp only [C_p4]; field_simp [hnPos.ne'] <;> ring
      linarith only [hComb, hEqL, hEqR]
    -- Combine `(C_p1_A + C_p2_A) * n^{-1 - η₁}` and `(C_p1_B + C_p2_B + C_p3 + C_p4) * (ln n)² * n^{-1 - 0.939 ε₀}`:
    have hD1A : (C_p1_A + C_p2_A) * ((n : ℝ) ^ (-(1 : ℝ) - p.eta1)) ≤
        ((1 / 32 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
      have hA := hNd1A n hnD1A; rw [pow_zero, mul_one] at hA
      have hPowSplit : (n : ℝ) ^ (-(1 : ℝ) - p.eta1) = (n : ℝ) ^ (-(70 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ (-(1 : ℝ) - (30 / 100 : ℝ) * p.eta1) := by
        rw [← Real.rpow_add hnPos]; congr 1; ring
      have hC1 : (C_p1_A + C_p2_A) * (n : ℝ) ^ (-(70 / 100 : ℝ) * p.eta1) ≤ (1 / 32 : ℝ) * p.c0 := by
        have hPos70 : 0 < (n : ℝ) ^ ((70 / 100 : ℝ) * p.eta1) := Real.rpow_pos_of_pos hnPos _
        rw [show -(70 / 100 : ℝ) * p.eta1 = -((70 / 100 : ℝ) * p.eta1) by ring, Real.rpow_neg hnPos.le, ← div_eq_mul_inv, div_le_iff₀ hPos70]
        have hEq : (C_p1_A + C_p2_A) = ((1 / 32 : ℝ) * p.c0) * ((32 / p.c0) * (C_p1_A + C_p2_A)) := by field_simp [hc0Pos.ne'] <;> ring
        rw [hEq]; exact mul_le_mul_of_nonneg_left hA (by positivity)
      calc (C_p1_A + C_p2_A) * ((n : ℝ) ^ (-(1 : ℝ) - p.eta1))
          = ((C_p1_A + C_p2_A) * (n : ℝ) ^ (-(70 / 100 : ℝ) * p.eta1)) * (n : ℝ) ^ (-(1 : ℝ) - (30 / 100 : ℝ) * p.eta1) := by rw [hPowSplit] <;> ring
        _ ≤ ((1 / 32 : ℝ) * p.c0) * ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) :=
            mul_le_mul hC1 hLogOverNGe (Real.rpow_nonneg hnPos.le _) (by positivity)
        _ = _ := by ring
    have hD1B : (C_p1_B + C_p2_B + C_p3 + C_p4) * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0)) ≤
        ((1 / 32 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
      have hB := hNd1B n hnD1B
      have hPowSplit : (n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0) ≤
          (n : ℝ) ^ (-((1 / 2 : ℝ) * certEps0)) * (n : ℝ) ^ (-(1 : ℝ) - (30 / 100 : ℝ) * p.eta1) := by
        rw [← Real.rpow_add hnPos]
        exact hSubPow (by linarith only [hEpsGtEta])
      have hC2 : (C_p1_B + C_p2_B + C_p3 + C_p4) * ((Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ (-((1 / 2 : ℝ) * certEps0)) ≤ (1 / 32 : ℝ) * p.c0 := by
        have hPosH : 0 < (n : ℝ) ^ ((1 / 2 : ℝ) * certEps0) := Real.rpow_pos_of_pos hnPos _
        rw [Real.rpow_neg hnPos.le, ← div_eq_mul_inv, div_le_iff₀ hPosH]
        have hEq : (C_p1_B + C_p2_B + C_p3 + C_p4) * ((Real.log (n : ℝ)) ^ 2) =
            ((1 / 32 : ℝ) * p.c0) * ((32 / p.c0) * (C_p1_B + C_p2_B + C_p3 + C_p4) * ((Real.log (n : ℝ)) ^ 2)) := by
          field_simp [hc0Pos.ne'] <;> ring
        rw [hEq]; exact mul_le_mul_of_nonneg_left hB (by positivity)
      calc (C_p1_B + C_p2_B + C_p3 + C_p4) * ((Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 : ℝ) - (939 / 1000 : ℝ) * certEps0))
          ≤ ((C_p1_B + C_p2_B + C_p3 + C_p4) * ((Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ (-((1 / 2 : ℝ) * certEps0))) *
              (n : ℝ) ^ (-(1 : ℝ) - (30 / 100 : ℝ) * p.eta1) := by
            have hCPNN : 0 ≤ (C_p1_B + C_p2_B + C_p3 + C_p4) * (Real.log (n : ℝ)) ^ 2 := by
              dsimp only [C_p1_B, C_p2_B, C_p3, C_p4, C_Eu]; unfold certAlphaDiscStepLip; have := certBand1RateConst_pos.le; positivity
            have h1 := mul_le_mul_of_nonneg_left hPowSplit hCPNN
            linarith only [h1,
              show (C_p1_B + C_p2_B + C_p3 + C_p4) * (Real.log (n : ℝ)) ^ 2 *
                ((n : ℝ) ^ (-((1 / 2 : ℝ) * certEps0)) * (n : ℝ) ^ (-(1 : ℝ) - (30 / 100 : ℝ) * p.eta1)) =
                (C_p1_B + C_p2_B + C_p3 + C_p4) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-((1 / 2 : ℝ) * certEps0)) *
                (n : ℝ) ^ (-(1 : ℝ) - (30 / 100 : ℝ) * p.eta1) by ring]
        _ ≤ ((1 / 32 : ℝ) * p.c0) * ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) :=
            mul_le_mul hC2 hLogOverNGe (Real.rpow_nonneg hnPos.le _) (by positivity)
        _ = _ := by ring
    have hCSMul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCSGe1 (show 0 ≤ (1 / 16 : ℝ) * p.c0 by positivity)) hBasePos.le
    have hSum14 := mul_le_mul_of_nonneg_right (add_le_add hD1A hD1B) hSPos.le
    linarith only [hP1, hP2, hP3, hP4, hSum14, hCSMul]
  -- Piece 5 (`createR_err_j ≤ (1/16) * p.c0 * egloCS * (ln n / n) * e(j)^{6/5} * egloSScale`):
  have hPiece5 : createR_err_j ≤
      ((1 / 16 : ℝ) * p.c0) * egloCS p q n * (Real.log (n : ℝ) / (n : ℝ)) *
        (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m := by
    have hLogGe : (16 / p.c0) * (12 * (160000 : ℝ) / c_beta) ≤ Real.log (n : ℝ) := by
      have hExpLe : Real.exp ((16 / p.c0) * (12 * (160000 : ℝ) / c_beta)) ≤ (n : ℝ) := by
        have h1 : (Nat.ceil (Real.exp ((16 / p.c0) * (12 * (160000 : ℝ) / c_beta))) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show Nat.ceil (Real.exp ((16 / p.c0) * (12 * (160000 : ℝ) / c_beta))) ≤ n by omega)
        exact le_trans (Nat.le_ceil _) h1
      exact (Real.le_log_iff_exp_le hnPos).mpr hExpLe
    have hCoeff : 12 * (160000 : ℝ) / c_beta ≤ ((1 / 16 : ℝ) * p.c0) * Real.log (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hLogGe (show 0 ≤ (1 / 16 : ℝ) * p.c0 by positivity)
      have hEq : ((1 / 16 : ℝ) * p.c0) * ((16 / p.c0) * (12 * (160000 : ℝ) / c_beta)) = 12 * (160000 : ℝ) / c_beta := by
        field_simp [hc0Pos.ne'] <;> ring
      linarith only [h1, hEq]
    have hCRLeCS : egloCR n ≤ egloCS p q n := (egloCR_le_egloCS p q (by omega)).1
    have hM := mul_le_mul hCoeff hCRLeCS (egloCR_pos (by omega : 2 ≤ n)).le (by positivity)
    have hM2 := mul_le_mul_of_nonneg_right hM (show 0 ≤ (1 / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m by positivity)
    dsimp only [createR_err_j]
    linarith only [hM2,
      show 12 * (160000 : ℝ) / c_beta * egloCR n * (1 / (n : ℝ) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) =
        12 * (160000 : ℝ) / c_beta * (egloCR n / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m by ring,
      show (1 / 16 : ℝ) * p.c0 * Real.log (n : ℝ) * egloCS p q n * (1 / (n : ℝ) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) =
        (1 / 16 : ℝ) * p.c0 * egloCS p q n * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m by ring]
  -- Piece 6 (`M_whStep * ε_ratio + Δ_pick_j * (...) * M_F_j ≤ (1/16) * p.c0 * ...`):
  have hPiece6 : M_whStep * ε_ratio + Δ_pick_j * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + M_T2) * M_F_j ≤
      ((1 / 16 : ℝ) * p.c0) * egloCS p q n * (Real.log (n : ℝ) / (n : ℝ)) *
        (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m := by
    have hCQEq : egloCQ p q n = M_Q * (Real.log (n : ℝ)) ^ 25 := by
      unfold egloCQ egloCS egloCR; dsimp only [M_Q]
      have hSq : (egloL n) ^ 2 = Real.log (n : ℝ) := egloL_sq_eq_log (by omega)
      have h50 : (egloL n) ^ 10 * (egloL n) ^ 40 = (Real.log (n : ℝ)) ^ 25 := by
        rw [← hSq, ← pow_add, ← pow_mul]
      calc (egloL n) ^ 10 * ((Nat.ceil (4 * q.Cstate / p.c0) : ℝ) * (egloL n) ^ 40)
          = (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) * ((egloL n) ^ 10 * (egloL n) ^ 40) := by ring
        _ = _ := by rw [h50]
    have hEPowHi : (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ (n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1) := by
      calc (egloEClock p n j) ^ ((6 : ℝ) / 5)
          ≤ ((n : ℝ) ^ (-(p.eta1 / 8))) ^ ((6 : ℝ) / 5) :=
            Real.rpow_le_rpow hEPos.le (egloEClock_bounds p (by omega : 1 < n) le_rfl hj).2.1 (by norm_num)
        _ = (n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1) := by rw [← Real.rpow_mul hnPos.le]; congr 1; ring
    have hT61 : M_whStep * ε_ratio ≤
        ((4 * (160000 : ℝ) / c_beta) * 88 * (4 * C_Δ + 2 * C_varB)) *
          ((Real.log (n : ℝ)) ^ 26 / ((n : ℝ) ^ (1 / 2 : ℝ))) *
          ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) := by
      have hEpsLe : ε_ratio ≤ (4 * C_Δ + 2 * C_varB) * (Real.log (n : ℝ) / (n : ℝ)) := by
        dsimp only [ε_ratio, Δ_max, varB]; rw [hΔLe]; linarith only [hVarBLog]
      have hPowHalf : 1 / (n : ℝ) ≤ (1 / ((n : ℝ) ^ (1 / 2 : ℝ))) * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
        have h1 : 1 / (n : ℝ) = (1 / ((n : ℝ) ^ (1 / 2 : ℝ))) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [one_div, one_div, ← Real.rpow_neg hnPos.le, ← Real.rpow_add hnPos,
              show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
        rw [h1]
        exact mul_le_mul_of_nonneg_left (le_trans (hSubPow (by linarith only [hEtaSmall.1])) hEClk.1) (by positivity)
      have hLog26 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 26 := one_le_pow₀ hLogGe1
      calc M_whStep * ε_ratio
          ≤ ((4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m) *
              ((4 * C_Δ + 2 * C_varB) * (Real.log (n : ℝ) / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hEpsLe (by dsimp only [M_whStep]; positivity)
        _ = ((4 * (160000 : ℝ) / c_beta) * 88 * (4 * C_Δ + 2 * C_varB)) *
              (1 / (n : ℝ)) * ((Real.log (n : ℝ) / (n : ℝ)) * egloSScale n m) := by ring
        _ ≤ ((4 * (160000 : ℝ) / c_beta) * 88 * (4 * C_Δ + 2 * C_varB)) *
              ((1 / ((n : ℝ) ^ (1 / 2 : ℝ))) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) *
              ((Real.log (n : ℝ) / (n : ℝ)) * egloSScale n m) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowHalf (by positivity)) (by positivity)
        _ = ((4 * (160000 : ℝ) / c_beta) * 88 * (4 * C_Δ + 2 * C_varB)) *
              (1 / ((n : ℝ) ^ (1 / 2 : ℝ))) *
              ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) := by ring
        _ ≤ ((4 * (160000 : ℝ) / c_beta) * 88 * (4 * C_Δ + 2 * C_varB)) *
              ((Real.log (n : ℝ)) ^ 26 / ((n : ℝ) ^ (1 / 2 : ℝ))) *
              ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hLog26 (Real.rpow_pos_of_pos hnPos _).le) (by positivity)) hBasePos.le
    have hBrT2 : 12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + M_T2 ≤
        (72 + 64 * (K_bdy : ℝ)) * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
      have h1Log : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith only [hLogGe2]
      have h12 := mul_le_mul_of_nonneg_left h1Log (show 0 ≤ 12 * ((n : ℝ) ^ 2) by positivity)
      dsimp only [M_T2]; linarith only [h12]
    have hProdMF : ((160000 : ℝ) / ((n : ℝ) ^ 2)) * ((72 + 64 * (K_bdy : ℝ)) * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) * M_F_j =
        ((160000 : ℝ) * (72 + 64 * (K_bdy : ℝ))) * egloCQ p q n * (1 / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m := by
      dsimp only [M_F_j]; unfold egloSScale; field_simp [hnPos.ne'] <;> ring
    have hT62 : Δ_pick_j * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + M_T2) * M_F_j ≤
        (((160000 : ℝ) * (72 + 64 * (K_bdy : ℝ)) * (16 * C_Δ + 2 * C_area) * M_Q) *
          ((Real.log (n : ℝ)) ^ 26 / ((n : ℝ) ^ (1 / 2 : ℝ))) +
         C_p6_B * ((Real.log (n : ℝ)) ^ 50 / ((n : ℝ) ^ ((15 / 100 : ℝ) * p.eta1)))) *
          ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) := by
      have hΔpNN : 0 ≤ Δ_pick_j := by
        dsimp only [Δ_pick_j, Δ_max]; unfold egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip
        have := (egloCQ_pos p q (n := n) (by omega)).le; have := hEPowPos.le; positivity
      have hMFNN : 0 ≤ M_F_j := by
        dsimp only [M_F_j]; have := (egloCQ_pos p q (n := n) (by omega)).le; have := hEPowPos.le; have := hScPos.le; positivity
      have hStep1 : Δ_pick_j * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + M_T2) * M_F_j ≤
          (16 * Δ_max + 2 * (C_area / (n : ℝ)) + (6 / c_beta) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5)) *
            (((160000 : ℝ) * (72 + 64 * (K_bdy : ℝ))) * egloCQ p q n * (1 / (n : ℝ)) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBrT2 hΔpNN) hMFNN
        have hEq : Δ_pick_j * ((72 + 64 * (K_bdy : ℝ)) * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) * M_F_j =
            (16 * Δ_max + 2 * (C_area / (n : ℝ)) + (6 / c_beta) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5)) *
              (((160000 : ℝ) / ((n : ℝ) ^ 2)) * ((72 + 64 * (K_bdy : ℝ)) * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) * M_F_j) := by
          dsimp only [Δ_pick_j] <;> ring
        rw [hEq, hProdMF] at h1; exact h1
      have hPartA : (16 * Δ_max + 2 * (C_area / (n : ℝ))) *
            (((160000 : ℝ) * (72 + 64 * (K_bdy : ℝ))) * egloCQ p q n * (1 / (n : ℝ)) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) ≤
          ((160000 : ℝ) * (72 + 64 * (K_bdy : ℝ)) * (16 * C_Δ + 2 * C_area) * M_Q) *
            ((Real.log (n : ℝ)) ^ 26 / ((n : ℝ) ^ (1 / 2 : ℝ))) *
            ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) := by
        have hCareaLog : C_area / (n : ℝ) ≤ C_area * (Real.log (n : ℝ) / (n : ℝ)) := by
          calc C_area / (n : ℝ) ≤ (C_area * Real.log (n : ℝ)) / (n : ℝ) :=
                div_le_div_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hLogGe1 hCarea) hnPos.le
            _ = C_area * (Real.log (n : ℝ) / (n : ℝ)) := by ring
        have hLin : 16 * Δ_max + 2 * (C_area / (n : ℝ)) ≤ (16 * C_Δ + 2 * C_area) * (Real.log (n : ℝ) / (n : ℝ)) := by
          dsimp only [Δ_max]; rw [hΔLe]; linarith only [hCareaLog]
        have hInvLe : 1 / (n : ℝ) ≤ 1 / ((n : ℝ) ^ (1 / 2 : ℝ)) := by
          have hHalf : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
            calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := hSubPow (by norm_num)
              _ = (n : ℝ) := Real.rpow_one (n : ℝ)
          exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hnPos _) hHalf
        have h1 : (16 * Δ_max + 2 * (C_area / (n : ℝ))) *
            (((160000 : ℝ) * (72 + 64 * (K_bdy : ℝ))) * egloCQ p q n * (1 / (n : ℝ)) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) ≤
          ((16 * C_Δ + 2 * C_area) * (Real.log (n : ℝ) / (n : ℝ))) *
            (((160000 : ℝ) * (72 + 64 * (K_bdy : ℝ))) * (M_Q * (Real.log (n : ℝ)) ^ 25) * (1 / ((n : ℝ) ^ (1 / 2 : ℝ))) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) := by
          rw [hCQEq]
          exact mul_le_mul hLin (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hInvLe (by positivity)) hEPowPos.le) hSPos.le)
            (by positivity) (by positivity)
        have hEqR : ((16 * C_Δ + 2 * C_area) * (Real.log (n : ℝ) / (n : ℝ))) *
              (((160000 : ℝ) * (72 + 64 * (K_bdy : ℝ))) * (M_Q * (Real.log (n : ℝ)) ^ 25) * (1 / ((n : ℝ) ^ (1 / 2 : ℝ))) *
                (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) =
            ((160000 : ℝ) * (72 + 64 * (K_bdy : ℝ)) * (16 * C_Δ + 2 * C_area) * M_Q) *
              ((Real.log (n : ℝ)) ^ 25 / ((n : ℝ) ^ (1 / 2 : ℝ))) *
              ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) := by ring
        have hLog25Le26 : (Real.log (n : ℝ)) ^ 25 ≤ (Real.log (n : ℝ)) ^ 26 := by
          calc (Real.log (n : ℝ)) ^ 25 = (Real.log (n : ℝ)) ^ 25 * 1 := (mul_one _).symm
            _ ≤ (Real.log (n : ℝ)) ^ 25 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hLogGe1 (pow_nonneg hLogPos.le 25)
            _ = (Real.log (n : ℝ)) ^ 26 := (pow_succ _ 25).symm
        exact le_trans h1 (by rw [hEqR]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hLog25Le26 (Real.rpow_pos_of_pos hnPos _).le) (by positivity)) hBasePos.le)
      have hPartB : ((6 / c_beta) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5)) *
            (((160000 : ℝ) * (72 + 64 * (K_bdy : ℝ))) * egloCQ p q n * (1 / (n : ℝ)) *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) ≤
          C_p6_B * ((Real.log (n : ℝ)) ^ 50 / ((n : ℝ) ^ ((15 / 100 : ℝ) * p.eta1))) *
            ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) := by
        rw [hCQEq]
        have hInvLog : 1 / (n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hLogGe1 hnPos.le
        have hNeg : (n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1) = 1 / (n : ℝ) ^ ((15 / 100 : ℝ) * p.eta1) := by
          rw [show -(15 / 100 : ℝ) * p.eta1 = -((15 / 100 : ℝ) * p.eta1) by ring, Real.rpow_neg hnPos.le, one_div]
        have hEHi2 : (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 / (n : ℝ) ^ ((15 / 100 : ℝ) * p.eta1) :=
          le_trans hEPowHi (le_of_eq hNeg)
        have h1 : ((6 / c_beta) * (M_Q * (Real.log (n : ℝ)) ^ 25) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) *
              (((160000 : ℝ) * (72 + 64 * (K_bdy : ℝ))) * (M_Q * (Real.log (n : ℝ)) ^ 25) * (1 / (n : ℝ)) *
                (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) =
            C_p6_B * ((Real.log (n : ℝ)) ^ 50 * (egloEClock p n j) ^ ((6 : ℝ) / 5)) *
              ((1 / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) := by
          dsimp only [C_p6_B] <;> ring
        rw [h1]
        have hCp6B0 : 0 ≤ C_p6_B := by dsimp only [C_p6_B]; positivity
        have hFacNN : 0 ≤ C_p6_B * ((Real.log (n : ℝ)) ^ 50 * (1 / (n : ℝ) ^ ((15 / 100 : ℝ) * p.eta1))) := by positivity
        have h2 := mul_le_mul
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEHi2 (pow_nonneg hLogPos.le 50)) hCp6B0)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hInvLog hEPowPos.le) hSPos.le)
          (by positivity) hFacNN
        linarith only [h2,
          show C_p6_B * ((Real.log (n : ℝ)) ^ 50 * (1 / (n : ℝ) ^ ((15 / 100 : ℝ) * p.eta1))) *
            (Real.log (n : ℝ) / (n : ℝ) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) =
            C_p6_B * ((Real.log (n : ℝ)) ^ 50 / (n : ℝ) ^ ((15 / 100 : ℝ) * p.eta1)) *
            (Real.log (n : ℝ) / (n : ℝ) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) by ring]
      linarith only [hStep1, hPartA, hPartB,
        show (16 * Δ_max + 2 * (C_area / (n : ℝ)) + (6 / c_beta) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5)) *
          (160000 * (72 + 64 * (K_bdy : ℝ)) * egloCQ p q n * (1 / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) =
          (16 * Δ_max + 2 * (C_area / (n : ℝ))) *
            (160000 * (72 + 64 * (K_bdy : ℝ)) * egloCQ p q n * (1 / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) +
          (6 / c_beta * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5)) *
            (160000 * (72 + 64 * (K_bdy : ℝ)) * egloCQ p q n * (1 / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) by ring]
    have h6A : C_p6_A * ((Real.log (n : ℝ)) ^ 26 / ((n : ℝ) ^ (1 / 2 : ℝ))) ≤ (1 / 32 : ℝ) * p.c0 := by
      have hA := hNd6A n hnD6A
      rw [mul_div_assoc', div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
      have hEq : C_p6_A * (Real.log (n : ℝ)) ^ 26 = ((1 / 32 : ℝ) * p.c0) * ((32 / p.c0) * C_p6_A * (Real.log (n : ℝ)) ^ 26) := by
        field_simp [hc0Pos.ne'] <;> ring
      rw [hEq]; exact mul_le_mul_of_nonneg_left hA (by positivity)
    have h6B : C_p6_B * ((Real.log (n : ℝ)) ^ 50 / ((n : ℝ) ^ ((15 / 100 : ℝ) * p.eta1))) ≤ (1 / 32 : ℝ) * p.c0 := by
      have hB := hNd6B n hnD6B
      rw [mul_div_assoc', div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
      have hEq : C_p6_B * (Real.log (n : ℝ)) ^ 50 = ((1 / 32 : ℝ) * p.c0) * ((32 / p.c0) * C_p6_B * (Real.log (n : ℝ)) ^ 50) := by
        field_simp [hc0Pos.ne'] <;> ring
      rw [hEq]; exact mul_le_mul_of_nonneg_left hB (by positivity)
    have hSum6 := mul_le_mul_of_nonneg_right (add_le_add h6A h6B) hBasePos.le
    have hCSMul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCSGe1 (show 0 ≤ (1 / 16 : ℝ) * p.c0 by positivity)) hBasePos.le
    dsimp only [C_p6_A] at hSum6
    linarith only [hT61, hT62, hSum6, hCSMul]
  -- Piece 7 (`3 * δ_Y_j * (card1D * ε_Y_j * (131 + max 1 D₀² + osc_W) + 2 * 320000 * (osc_T3 + osc_W)) * egloSScale`):
  have hPiece7 : 3 * δ_Y_j * (card1D * ε_Y_j * (131 + max 1 ((D₀ : ℝ) ^ 2) + osc_W) +
        2 * (320000 : ℝ) * (osc_T3 + osc_W)) * egloSScale n m ≤
      ((1 / 16 : ℝ) * p.c0) * egloCS p q n * (Real.log (n : ℝ) / (n : ℝ)) *
        (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m := by
    have hOscLe1 : (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) ≤ 1 := by
      rw [show -(0.065 : ℝ) * p.eta1 = -((0.065 : ℝ) * p.eta1) by ring, Real.rpow_neg hnPos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hnGe1 (by positivity))
    have hOscWLe3 : osc_W ≤ 3 := by dsimp only [osc_W]; linarith only [hOscLe1]
    have hT7A : 3 * δ_Y_j * (card1D * ε_Y_j * (131 + max 1 ((D₀ : ℝ) ^ 2) + osc_W)) ≤
        ((1 / 32 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
      have h7A := hNd7A n hnD7A
      have hC7A : C_p7_A * ((Real.log (n : ℝ)) ^ (2 * A_stk)) * ((n : ℝ) ^ (-(10 / 100 : ℝ) * p.eta1)) ≤ (1 / 32 : ℝ) * p.c0 := by
        have hPos10 : 0 < (n : ℝ) ^ ((10 / 100 : ℝ) * p.eta1) := Real.rpow_pos_of_pos hnPos _
        rw [show -(10 / 100 : ℝ) * p.eta1 = -((10 / 100 : ℝ) * p.eta1) by ring, Real.rpow_neg hnPos.le, ← div_eq_mul_inv, div_le_iff₀ hPos10]
        have hEq : C_p7_A * (Real.log (n : ℝ)) ^ (2 * A_stk) = ((1 / 32 : ℝ) * p.c0) * ((32 / p.c0) * C_p7_A * (Real.log (n : ℝ)) ^ (2 * A_stk)) := by
          field_simp [hc0Pos.ne'] <;> ring
        rw [hEq]; exact mul_le_mul_of_nonneg_left h7A (by positivity)
      have hBr : 131 + max 1 ((D₀ : ℝ) ^ 2) + osc_W ≤ 131 + max 1 ((D₀ : ℝ) ^ 2) + 3 := by linarith only [hOscWLe3]
      calc 3 * δ_Y_j * (card1D * ε_Y_j * (131 + max 1 ((D₀ : ℝ) ^ 2) + osc_W))
          ≤ 3 * δ_Y_j * (card1D * ε_Y_j * (131 + max 1 ((D₀ : ℝ) ^ 2) + 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBr (by dsimp only [ε_Y_j]; positivity)) (by dsimp only [δ_Y_j]; positivity)
        _ = C_p7_A * ((Real.log (n : ℝ)) ^ (2 * A_stk)) * (Real.log (n : ℝ) / (n : ℝ)) * ((egloEClock p n j) ^ 2) := by
            dsimp only [C_p7_A, δ_Y_j, ε_Y_j]; rw [pow_mul, sq] <;> ring
        _ ≤ C_p7_A * ((Real.log (n : ℝ)) ^ (2 * A_stk)) * (Real.log (n : ℝ) / (n : ℝ)) *
              ((n : ℝ) ^ (-(10 / 100 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_left hEClk.2.2 (by dsimp only [C_p7_A]; positivity)
        _ = (C_p7_A * ((Real.log (n : ℝ)) ^ (2 * A_stk)) * ((n : ℝ) ^ (-(10 / 100 : ℝ) * p.eta1))) *
              ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := by ring
        _ ≤ ((1 / 32 : ℝ) * p.c0) * ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_right hC7A (by positivity)
        _ = _ := by ring
    have hT7B : 3 * δ_Y_j * (2 * (320000 : ℝ) * (osc_T3 + osc_W)) ≤
        ((1 / 32 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
      have h7B := hNd7B n hnD7B
      have hC7B : C_p7_B * ((Real.log (n : ℝ)) ^ A_stk) * ((n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1)) ≤ (1 / 32 : ℝ) * p.c0 := by
        have hPos15 : 0 < (n : ℝ) ^ ((15 / 1000 : ℝ) * p.eta1) := Real.rpow_pos_of_pos hnPos _
        rw [show -(15 / 1000 : ℝ) * p.eta1 = -((15 / 1000 : ℝ) * p.eta1) by ring, Real.rpow_neg hnPos.le, ← div_eq_mul_inv, div_le_iff₀ hPos15]
        have hEq : C_p7_B * (Real.log (n : ℝ)) ^ A_stk = ((1 / 32 : ℝ) * p.c0) * ((32 / p.c0) * C_p7_B * (Real.log (n : ℝ)) ^ A_stk) := by
          field_simp [hc0Pos.ne'] <;> ring
        rw [hEq]; exact mul_le_mul_of_nonneg_left h7B (by positivity)
      have hPow15 : (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) =
          (n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1) := by
        rw [← Real.rpow_add hnPos]; congr 1; ring
      calc 3 * δ_Y_j * (2 * (320000 : ℝ) * (osc_T3 + osc_W))
          = C_p7_B * ((Real.log (n : ℝ)) ^ A_stk) * (Real.log (n : ℝ) / (n : ℝ)) *
              (egloEClock p n j * (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) := by
            dsimp only [C_p7_B, δ_Y_j, osc_T3, osc_W] <;> ring
        _ ≤ C_p7_B * ((Real.log (n : ℝ)) ^ A_stk) * (Real.log (n : ℝ) / (n : ℝ)) *
              (((n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) * (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEClk.2.1 (Real.rpow_nonneg hnPos.le _)) (by dsimp only [C_p7_B]; positivity)
        _ = (C_p7_B * ((Real.log (n : ℝ)) ^ A_stk) * ((n : ℝ) ^ (-(15 / 1000 : ℝ) * p.eta1))) *
              ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := by rw [← hPow15] <;> ring
        _ ≤ ((1 / 32 : ℝ) * p.c0) * ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_right hC7B (by positivity)
        _ = _ := by ring
    have hSum7 := mul_le_mul_of_nonneg_right (add_le_add hT7A hT7B) hSPos.le
    have hCSMul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCSGe1 (show 0 ≤ (1 / 16 : ℝ) * p.c0 by positivity)) hBasePos.le
    linarith only [hSum7, hCSMul,
      show 3 * δ_Y_j * (card1D * ε_Y_j * (131 + max 1 ((D₀ : ℝ) ^ 2) + osc_W) + 2 * (320000 : ℝ) * (osc_T3 + osc_W)) * egloSScale n m =
        (3 * δ_Y_j * (card1D * ε_Y_j * (131 + max 1 ((D₀ : ℝ) ^ 2) + osc_W)) +
         3 * δ_Y_j * (2 * (320000 : ℝ) * (osc_T3 + osc_W))) * egloSScale n m by ring]
  -- Piece 8 (`24 * Δ_max * δ_Y_j * 320000 * (B0 / n)`):
  have hPiece8 : 24 * Δ_max * δ_Y_j * (320000 : ℝ) * (B0 / (n : ℝ)) ≤
      ((1 / 16 : ℝ) * p.c0) * egloCS p q n * (Real.log (n : ℝ) / (n : ℝ)) *
        (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m := by
    have h8 := hNd8 n hnD8
    have hB0Div : B0 / (n : ℝ) = 64 * egloSScale n m := by
      have hRS : egloRScale n m = (n : ℝ) * egloSScale n m := by unfold egloRScale egloSScale; ring
      dsimp only [B0]; rw [hRS]
      calc 64 * ((n : ℝ) * egloSScale n m) / (n : ℝ)
          = (64 * egloSScale n m) * ((n : ℝ) / (n : ℝ)) := by ring
        _ = 64 * egloSScale n m := by rw [div_self hnPos.ne', mul_one]
    have hPow8 : (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) / (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hDiv : (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) / (n : ℝ) =
          (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1 - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hnPos, sub_eq_add_neg]
      rw [hDiv]
      exact hSubPow (by linarith only [hEtaSmall.1])
    have hC8 : C_p8 * ((Real.log (n : ℝ)) ^ (A_stk + 1)) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) ≤ (1 / 16 : ℝ) * p.c0 := by
      have hPosH : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hnPos _
      rw [Real.rpow_neg hnPos.le, ← div_eq_mul_inv, div_le_iff₀ hPosH]
      have hEq : C_p8 * (Real.log (n : ℝ)) ^ (A_stk + 1) = ((1 / 16 : ℝ) * p.c0) * ((16 / p.c0) * C_p8 * (Real.log (n : ℝ)) ^ (A_stk + 1)) := by
        field_simp [hc0Pos.ne'] <;> ring
      rw [hEq]; exact mul_le_mul_of_nonneg_left h8 (by positivity)
    have hMain8 : 24 * Δ_max * δ_Y_j * (320000 : ℝ) * (B0 / (n : ℝ)) ≤
        ((1 / 16 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m := by
      rw [hB0Div]; dsimp only [Δ_max, δ_Y_j]; rw [hΔLe]
      calc 24 * (C_Δ * (Real.log (n : ℝ) / (n : ℝ))) *
              (C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j) *
              (320000 : ℝ) * (64 * egloSScale n m)
          = C_p8 * ((Real.log (n : ℝ)) ^ (A_stk + 1)) * (egloEClock p n j / (n : ℝ)) *
              ((Real.log (n : ℝ) / (n : ℝ)) * egloSScale n m) := by dsimp only [C_p8]; have hP := pow_succ (Real.log (n : ℝ)) A_stk; rw [hP]; ring
        _ ≤ C_p8 * ((Real.log (n : ℝ)) ^ (A_stk + 1)) *
              (((n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) / (n : ℝ)) *
              ((Real.log (n : ℝ) / (n : ℝ)) * egloSScale n m) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hEClk.2.1 hnPos.le) (by dsimp only [C_p8]; positivity)) (by positivity)
        _ = C_p8 * ((Real.log (n : ℝ)) ^ (A_stk + 1)) * ((n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) / (n : ℝ)) *
              ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) := by ring
        _ ≤ (C_p8 * ((Real.log (n : ℝ)) ^ (A_stk + 1)) * ((n : ℝ) ^ (-(1 / 2 : ℝ)))) *
              ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow8 (by dsimp only [C_p8]; positivity)) hBasePos.le
        _ ≤ ((1 / 16 : ℝ) * p.c0) * ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) :=
            mul_le_mul_of_nonneg_right hC8 hBasePos.le
        _ = _ := by ring
    have hCSMul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCSGe1 (show 0 ≤ (1 / 16 : ℝ) * p.c0 by positivity)) hBasePos.le
    linarith only [hMain8, hCSMul]
  -- Sum all pieces (`5 * (1/16) = 5/16 ≤ 1/2`):
  have hRHSNN : 0 ≤ p.c0 * egloCS p q n * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m := by positivity
  linarith only [hPiece1234, hPiece5, hPiece6, hPiece7, hPiece8, hRHSNN]


/-! ### 4. Sub-Tail 6 Discharged (`ruleGloEgloS`, `χ = 1`) -/

lemma pathPrefix_stepExtPath_at_j {S : Type*} {N j : ℕ} (hj : j < N)
    (ω₀ : Fin (N + 1) → S) (s' : S) :
    pathPrefix (stepExtPath ω₀ j s') ⟨j, Nat.lt_succ_of_lt hj⟩ =
      pathPrefix ω₀ ⟨j, Nat.lt_succ_of_lt hj⟩ := by
  funext i
  unfold pathPrefix stepExtPath
  have hNe : ¬ (i.1 = j + 1) := by have := i.2; simp only [Fin.val_mk] at this; omega
  simp only [hNe, ↓reduceIte]

lemma pathPrefix_stepExtPath_eq_of_hist_eq {S : Type*} {N j : ℕ} (hj : j < N)
    {ω' ω₀ : Fin (N + 1) → S}
    (hH : (pathFiltration S N).hist j ω' = (pathFiltration S N).hist j ω₀) :
    pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ =
      pathPrefix (stepExtPath ω₀ j (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)) ⟨j + 1, Nat.succ_lt_succ hj⟩ := by
  have hAg := agree_of_pathFiltration_eq hj.le hH
  funext i
  unfold pathPrefix stepExtPath
  by_cases hEq : i.1 = j + 1
  · simp only [hEq, ↓reduceIte]
  · simp only [hEq, ↓reduceIte]
    have hiLe : i.1 ≤ j := by have := i.2; simp only [Fin.val_mk] at this; omega
    exact hAg ⟨i.1, Nat.lt_succ_of_le (le_trans hiLe hj.le)⟩ hiLe

set_option maxHeartbeats 4000000 in
/-- **SUB-TAIL 6 DISCHARGED (`ruleGloEgloS`, `χ = 1`)**:
    Complete first-failure tail bound `≤ egloRSSTailBound p M_dir n → 0` on
    `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` at `certScheduleBaseActual`. -/
theorem concretePaperSpecFull_egloS_tail_discharged
    {n M_dir D₀ : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir) (hD₀ : 0 < D₀)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    {c_cell C_area C_stk : ℝ} (hcCellPos : 0 < c_cell) (hCarea : 0 ≤ C_area) (hCstk : 0 ≤ C_stk) (A_stk : ℕ)
    (rExtExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))))
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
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
    -- Base calibration inputs (from `exists_N_egloRS_base_calibrations`):
    (hRB2Pos : 1 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
    (hRB2GeR0 : certScheduleBaseActual.R0 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
    (hRB2LeN : Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) ≤ n)
    (hRB2Lo : (n : ℝ) ^ certScheduleBaseActual.eta1 / 2 ≤ ((Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℕ) : ℝ))
    (hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ))
    (hMLe2Pow : (egloMicroGridM certScheduleBaseActual n : ℝ) ≤ 2 * (n : ℝ) ^ (certScheduleBaseActual.eta1 / 3))
    (hMLeN : egloMicroGridM certScheduleBaseActual n ≤ n)
    (hScaleLe4 : egloScaleB n (egloMicroGridM certScheduleBaseActual n) ≤ 4 * ((n : ℝ) ^ 2))
    (hScaleRatio : egloScaleB n (egloMicroGridM certScheduleBaseActual n) ≤
      2 * (((n / egloMicroGridM certScheduleBaseActual n) ^ 2 : ℕ) : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hQSlN : ∀ c : PaperRefinedCell certScheduleBaseActual.R0, paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
        Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
            (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
            certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k c)
    (hActN : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k,
        c_cell * ((n : ℝ) ^ 2) ≤ ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) *
          ∏ d : PaperBand1DirIdx certScheduleBaseActual.R0, band1BetaTotStepGen (gridTreeGet certStageGrid)
            (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d) ∧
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
    (hGeomN : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ {d : ℤ × ℤ}, IsPrimitiveVec d → d ≠ (0, 0) → ∀ v : Fin n × Fin n,
      let lamC : PaperRefinedCell certScheduleBaseActual.R0 → ℝ := fun c =>
        (165000 : ℝ) * lambdaLine (Set.indicator (paperRefinedPoly certScheduleBaseActual.R0 M_dir c) (fun _ => (1 : ℝ)))
          d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
      (∀ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir (certStageOfStep n k), 0 ≤ lamC c) ∧
      (∑ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir (certStageOfStep n k), lamC c ≤ (165000 : ℝ) / (rInfVec d : ℝ)) ∧
      (∀ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir (certStageOfStep n k),
        isBand2SubstCell (by omega : 0 < n) certScheduleBaseActual.R0 M_dir (lineThroughPt d v) c →
        unifiedStagePCell certScheduleBaseActual.R0 M_dir (certStageOfStep n k) c *
          (((lineThroughPt d v ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) /
            ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ)) ≤ lamC c / (n : ℝ)))
    (hAreaN : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0 →
      0 < polyArea certScheduleBaseActual.R0 M_dir c ∧
      |polyArea certScheduleBaseActual.R0 M_dir c * ((n : ℝ) ^ 2) /
          ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) - 1| ≤
        C_area / (n : ℝ) ∧ C_area / (n : ℝ) ≤ 1 / 2)
    (hBetaLo : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)) ≤
        ∏ d : PaperBand1DirIdx certScheduleBaseActual.R0, band1BetaTotStep M_dir n k d.1 (c.band1Band d))
    (hGrazN :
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
    (hEpsSqLe1 : ((Fintype.card (Band1StateSig certScheduleBaseActual.R0) : ℝ) ^ 2) *
      (C_stk * (Real.log (n : ℝ)) ^ A_stk * ((n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 8)))) ≤ 1)
    (hEps1Le1 : (Fintype.card (Band1StateSig certScheduleBaseActual.R0) : ℝ) *
      (C_stk * (Real.log (n : ℝ)) ^ A_stk * ((n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 8)))) ≤ 1)
    (hDel3 : 3 * egloRSDeltaMax certScheduleBaseActual.C0 certScheduleBaseActual.eta1 n ≤ 1)
    (hPthinLe1 : egloRSPthinMax certScheduleBaseActual.C0 certScheduleBaseActual.eta1 n ≤ 1)
    (hB1Sub : 16 * (extMomentOrder n : ℝ) /
      Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤ (n : ℝ))
    (hB2Sub : (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℝ) *
      (16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) +
        (extMomentOrder n : ℝ) / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))))) *
      (9 * certScheduleBaseActual.C0 * certScheduleBaseActual.eta1 * Real.log (n : ℝ)) ≤ (n : ℝ) * Real.log (n : ℝ))
    (hMvSub : ((Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) * (n / M_dir + 2) : ℕ) : ℝ) *
      (certBand1RateConst / (n : ℝ)) ≤ 2 * ((Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * certBand1RateConst))
    (hInvLogQ : 1 / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) +
      ((Real.log (n : ℝ)) ^ 2) / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤ (n : ℝ))
    (hScaleSumN : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      0 < polyArea certScheduleBaseActual.R0 M_dir c →
      let m := egloMicroGridM certScheduleBaseActual n
      let hm : 0 < m := egloMicroGridM_pos certScheduleBaseActual n
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
      (nonEmptySq.card : ℝ) * egloScaleB n m ≤
        3 * ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (hOsc3N : ∀ (c₁ c₂ : PaperRefinedCell certScheduleBaseActual.R0)
      (B₃ : MicroSubCell certScheduleBaseActual.R0 (egloMicroGridM certScheduleBaseActual n)),
      ∀ v ∈ microSubCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (egloMicroGridM_pos certScheduleBaseActual n) B₃,
        |(band3CollinearPairs (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) v
            (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₁)
            (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₂) : ℝ) -
          egloT3 (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
            (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
            (egloMicroGridM_pos certScheduleBaseActual n) c₁ c₂ B₃| ≤
          (n : ℝ) ^ (-(0.065 : ℝ) * certScheduleBaseActual.eta1) * ((n : ℝ) ^ (2 : ℕ)) * Real.log (n : ℝ))
    -- `S`-specific calibration bounds (from `exists_N_egloRS_S_calibrations`):
    (hRate2 : 2 * (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    (hBdyCal :
      let p := certScheduleBaseActual
      let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
      egloCQ p q n * ((n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1)) * (48 + 64 * (K_bdy : ℝ)) ≤ 64)
    (hBiasS :
      let p := certScheduleBaseActual
      let N := Nat.floor (certMass * (n : ℝ))
      let m := egloMicroGridM p n
      let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
      let card2 : ℝ := (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
      let R_tot_2 : ℝ := 4 * D_r * certBand1RateConst
      let qDen_min : ℝ := (Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))) ^ 2
      (1 + 2 * R_tot_2) * (card2 * ((N : ℝ) * ((1280010 * ((n : ℝ) ^ 7)) / qDen_min) *
        (4 * Real.exp (-((Real.log (n : ℝ)) ^ 2))))) ≤
        (1 / 4 : ℝ) * egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m)
    (hRatioS :
      let p := certScheduleBaseActual
      let N := Nat.floor (certMass * (n : ℝ))
      let m := egloMicroGridM p n
      let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
      let card2 : ℝ := (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
      let R_tot_2 : ℝ := 4 * D_r * certBand1RateConst
      let B_norm_S : ℝ := egloRSBnormS M_dir n
      let A_step_S : ℝ := egloRSAstepS n
      let lam_S : ℝ := (1 / (4 * (1 + 2 * R_tot_2) * card2)) *
        egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m
      ((n : ℝ) ^ ((20 / 100 : ℝ) * p.eta1)) *
        (2 * (max 1 (N : ℝ) * (B_norm_S * A_step_S) + (2 * B_norm_S) * lam_S / 3)) ≤ lam_S ^ 2)
    (hDriftS : ∀ j ≤ Nat.floor (certMass * (n : ℝ)),
      let p := certScheduleBaseActual
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let m := egloMicroGridM p n
      let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
      let card1D : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
      let card2 : ℝ := (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
      let c_beta : ℝ := (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)
      let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
      let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
      let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
      let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
      let p_col_max : ℝ := ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) *
          ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
        ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff) *
          ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))
      let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
      let M_cone : ℝ := (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)
      let R1_max : ℝ := certBand1RateConst / (n : ℝ)
      let H_sl_max : ℝ := egloRSHslMax p.C0 p.eta1 n
      let P_thin_max : ℝ := egloRSPthinMax p.C0 p.eta1 n
      let Δ_max : ℝ := egloRSDeltaMax p.C0 p.eta1 n
      let δ_Y_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j
      let ε_Y_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j
      let osc_T3 : ℝ := (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)
      let osc_W : ℝ := 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))
      let D1 : ℕ := Fintype.card (PaperBand1DirIdx p.R0) + 1
      let D2 : ℕ := 2 * Fintype.card (PaperBand1DirIdx p.R0) + 2
      let pairCap1 : ℝ := 2 / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
      let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
      let errE : ℝ := egloRSerrE p.R0 n
      let varB : ℝ := egloRSvarB p.R0 n
      let e_single : ℝ := H_sl_max * P_thin_max + 2 * ((D1 : ℝ) ^ 3) * pairCap1 +
        (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δ_max ^ 2 + 2 * Δ_max * (D_r * R1_max)
      let B0 : ℝ := 64 * egloRScale n m
      let E_u : ℝ := (6 * card1D * e_single + card1D * errE) * B0
      let M_whStep : ℝ := (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m
      let M_whTot : ℝ := (704 * (160000 : ℝ) / c_beta) * egloSScale n m
      let M_F_j : ℝ := egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m
      let M_T2 : ℝ := (48 + 64 * (K_bdy : ℝ)) * ((n : ℝ) ^ 2) * Real.log (n : ℝ)
      let Δ_pick_j : ℝ := ((160000 : ℝ) / ((n : ℝ) ^ 2)) *
        (16 * Δ_max + 2 * (C_area / (n : ℝ)) + (6 / c_beta) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5))
      let ε_ratio : ℝ := 4 * Δ_max + 2 * varB
      let createR_err_j : ℝ := (12 * (160000 : ℝ) / c_beta) * (egloCR n / (n : ℝ)) *
        (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m
      (61440008 * egloSScale n m) *
        (card2 * (2 * (H_sl_max * P_thin_max) + (2 * ((D2 : ℝ) ^ 3)) * pairCap) +
         certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (2 * Δ_max) ^ 2 +
         8 * Δ_max * (D_r * R1_max)) +
      card2 * (((1024 * (160000 : ℝ) / c_beta) * (egloSScale n m / (n : ℝ))) * (2 * D_r * R1_max + 2 * P_thin_max) +
        p_col_max * (61440008 * K_ref * egloSScale n m)) +
      M_whTot * (2 * (card1D * errE) + varB ^ 2) +
      2 * (((320000 : ℝ) / (n : ℝ)) * (E_u + (card1D * errE) * (3 * B0) + varB * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)) +
           ((160000 : ℝ) / ((n : ℝ) ^ 2)) * (varB * (3 * B0) + (1 + varB) * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0))) +
      createR_err_j +
      (M_whStep * ε_ratio + Δ_pick_j * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + M_T2) * M_F_j) +
      3 * δ_Y_j * (card1D * ε_Y_j * (131 + max 1 ((D₀ : ℝ) ^ 2) + osc_W) + 2 * (320000 : ℝ) * (osc_T3 + osc_W)) * egloSScale n m +
      24 * Δ_max * δ_Y_j * (320000 : ℝ) * (B0 / (n : ℝ)) ≤
        ((1 / 2 : ℝ) * p.c0) * egloCS p q n * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let rS := ruleGloEgloS p hn M_dir RB2 (egloCS p q n)
    μ.probOf (fun ω => prefixStop rS ω ≤ N ∧ prefixStop rS ω ≤ prefixStop rStop ω) ≤
      egloRSSTailBound p M_dir n := by
  intro p hn N RB2 spec μ rS
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hC00 : 0 ≤ p.C0 := p.C0_pos.le
  have huMax0 : 0 ≤ p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have hEta0 : 0 ≤ p.eta1 := p.eta1_pos.le
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  have hArea2 : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
      polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ≤ 2 := fun c hc hNE => by
    have h := hAreaN c hc hNE
    linarith only [(abs_le.mp h.2.1).2, h.2.2]
  let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
  let card2 : ℝ := (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
  let c_beta : ℝ := (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)
  have hcBetaPos : 0 < c_beta := by dsimp only [c_beta]; unfold certEpsDir; positivity
  let R_tot_2 : ℝ := 4 * D_r * certBand1RateConst
  let qSl : ℕ → PaperRefinedCell p.R0 → ℝ := fun t c =>
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t c
  let isLive : EgloTripIdx p.R0 M_dir m → Prop := fun idx => egloSIsLive p.R0 idx.2.1.1 idx.2.2.1
  let T_exit : EgloTripIdx p.R0 M_dir m → ℕ := fun idx => egloExitS n p.R0 idx.2.1.1 idx.2.2.1
  let X : EgloTripIdx p.R0 M_dir m → (Fin 2 × PaperBand1DirIdx p.R0 → Bool) →
      (k : Fin (N + 1)) → (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ :=
    fun idx σ k pref =>
      egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (pref (Fin.last k.1)) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
      egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k pref idx.1.1 idx.2.1.1 idx.2.2.1
        (fun d => σ (0, d)) (fun d => σ (1, d))
  let qDen : EgloTripIdx p.R0 M_dir m → ℕ → ℝ := fun idx t =>
    qSl t idx.2.1.1 * qSl t idx.2.2.1.cell
  let rRate : EgloTripIdx p.R0 M_dir m → ℕ → (Fin 2 × PaperBand1DirIdx p.R0) → ℝ :=
    fun idx j => prod2Rates M_dir n j idx.2.1.1 idx.2.2.1.cell
  let qSl_min : ℝ := Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))
  let qDen_min : ℝ := qSl_min ^ 2
  let B_norm_S : ℝ := egloRSBnormS M_dir n
  let A_step_S : ℝ := egloRSAstepS n
  let M_abs_S : ℝ := 1280010 * ((n : ℝ) ^ 7)
  let lam_S : ℝ := (1 / (4 * (1 + 2 * R_tot_2) * card2)) *
    egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m
  let R_F : ℝ := (n : ℝ) ^ ((20 / 100 : ℝ) * p.eta1)
  let p_bad_S : ℝ := 4 * Real.exp (-((Real.log (n : ℝ)) ^ 2))
  have hBnormPos : 0 < B_norm_S := by
    dsimp only [B_norm_S]; unfold egloRSBnormS egloRSBaff egloRSDeltaMax egloRSvarB egloRSerrE egloRSstepB egloRSe1
    unfold certAlphaDiscDerivMax certAlphaDiscStepLip certEpsDir
    have := egloRSBaffConst_pos p.R0 M_dir hC00 hEta0; have := certBand1RateConst_pos
    have := egloRScCap_pos; have := certMaxStageRate_pos_rs
    have := egloRScale_pos (by omega : 2 ≤ n) m; have := egloSScale_pos (by omega : 2 ≤ n) m
    positivity
  have hAstepPos : 0 < A_step_S := by
    dsimp only [A_step_S]; unfold egloRSAstepS egloRSHslMax egloRSPthinMax egloRSDeltaMax egloRSvarB egloRSerrE egloRSstepB egloRSe1
    unfold certAlphaDiscDerivMax certAlphaDiscStepLip certEpsDir
    have := certBand1RateConst_pos; have := egloRScCap_pos; have := certMaxStageRate_pos_rs
    have := egloRScale_pos (by omega : 2 ≤ n) m; have := egloSScale_pos (by omega : 2 ≤ n) m
    positivity
  have hLamPos : 0 < lam_S := by
    dsimp only [lam_S, R_tot_2, card2]
    have := egloCS_pos p q (by omega : 2 ≤ n); have := egloEClock_pos p n 0
    have := egloSScale_pos (by omega : 2 ≤ n) m; have := certBand1RateConst_pos.le
    have : (0 : ℝ) < (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hDel2 : 2 * egloRSDeltaMax p.C0 p.eta1 n ≤ 1 := by
    have hD0 : 0 ≤ egloRSDeltaMax p.C0 p.eta1 n := by unfold egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
    linarith only [hDel3, hD0]
  have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have h2 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith only [h1, h2, hnPos]
  have hMain := concretePaperSpecFull_prodMetzler_truncated_firstFailure_tail_var (M_dir := M_dir) (RB2 := RB2)
    p hn3 rStop isLive T_exit X qDen rRate
    (c_bar := egloCS p q n) (Scale := egloSScale n m) (c_drift := (1 / 2 : ℝ) * p.c0) (R_tot := R_tot_2)
    (qDen_min := qDen_min) (B_norm := B_norm_S) (A_step := A_step_S) (M_abs := M_abs_S)
    (lam := lam_S) (R_F := R_F) (p_bad := p_bad_S)
    (egloCS_pos p q (by omega : 2 ≤ n)) (egloSScale_pos (by omega : 2 ≤ n) m)
    (by have := p.c0_pos; positivity) (by have := p.c0_pos; linarith only [this])
    (fun idx t => mul_pos (Real.exp_pos _) (Real.exp_pos _))
    (by dsimp only [qDen_min, qSl_min]; positivity) hBnormPos hAstepPos
    (by dsimp only [M_abs_S]; positivity) hLamPos (by dsimp only [p_bad_S]; positivity)
    hRatioS
    -- `hQDenLo`:
    (fun idx hLive j hj hjEx => by
      have h2 := hQSlN idx.2.1.1 hLive.1 (j + 1) (Nat.succ_le_of_lt hj) (le_trans hjEx (min_le_left _ _))
      have h3 := hQSlN idx.2.2.1.cell hLive.2 (j + 1) (Nat.succ_le_of_lt hj) (le_trans hjEx (min_le_right _ _))
      have hq0 : 0 ≤ qSl_min := (Real.exp_pos _).le
      calc qDen_min = qSl_min * qSl_min := by dsimp only [qDen_min]; ring
        _ ≤ qDen idx (j + 1) := mul_le_mul h2 h3 hq0 (Real.exp_pos _).le)
    -- `hRates`:
    (fun idx _ j hj => (prod2Rates_bounds hn hM hDiv80k hMSize hnSize hRate2 idx.2.1.1 idx.2.2.1.cell).1 j hj)
    -- `hRateSum`:
    (fun idx _ => (prod2Rates_bounds hn hM hDiv80k hMSize hnSize hRate2 idx.2.1.1 idx.2.2.1.cell).2)
    -- `hInitAndMart`:
    (fun idx _ ω hProb => by
      have hInit0 : ω 0 = initFullState n (PaperBand1LineIdx n p.R0) := by
        by_contra hNe
        have h0 : μ.prob ω = 0 := by
          change (if ω 0 = initFullState n (PaperBand1LineIdx n p.R0) then (1 : ℝ) else 0) * _ = 0
          simp only [hNe, ↓reduceIte, zero_mul]
        linarith only [hProb, h0]
      have hZero : (∑ σ : Fin 2 × PaperBand1DirIdx p.R0 → Bool, |X idx σ 0 (pathPrefix ω 0) / qDen idx 0|) = 0 := by
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hX0 : X idx σ 0 (pathPrefix ω 0) = 0 := by
          dsimp only [X]
          have hSt0 : pathPrefix ω 0 (Fin.last 0) = initFullState n (PaperBand1LineIdx n p.R0) := by
            unfold pathPrefix; simpa using hInit0
          have hSig : σ = prod2SigEquiv p.R0 (fun d => σ (0, d), fun d => σ (1, d)) := by
            funext ⟨i, d⟩; fin_cases i <;> rfl
          have hPref0 : pathPrefix ω 0 0 = initFullState n (PaperBand1LineIdx n p.R0) := by
            unfold pathPrefix; simpa using hInit0
          have hS0Eq : egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (pathPrefix ω 0 (Fin.last 0)) idx.1.1 idx.2.1.1 idx.2.2.1 σ =
              egloSOpen hn p.R0 M_dir RB2 hm (pathPrefix ω 0 0) idx.1.1 idx.2.1.1 idx.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) := by
            rw [hSt0, hPref0]
            conv_lhs => rw [hSig]
            exact egloSOpenWt_eq_egloSOpen hn p.R0 M_dir RB2 hm _ idx.1.1 idx.2.1.1 idx.2.2.1 _ _
          change egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (pathPrefix ω 0 (Fin.last 0)) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
            egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 0 (pathPrefix ω 0) idx.1.1 idx.2.1.1 idx.2.2.1
              (fun d => σ (0, d)) (fun d => σ (1, d)) = 0
          rw [hS0Eq]
          exact egloSOpen_sub_egloTSClean_init_eq_zero hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1
            (pathPrefix ω 0) hPref0 idx.1.1 idx.2.1.1 idx.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d))
        rw [hX0, zero_div, abs_zero]
      rw [hZero, zero_add]
      have hRtot0 : 0 ≤ R_tot_2 := by dsimp only [R_tot_2]; have := certBand1RateConst_pos.le; positivity
      have hC2Pos : 0 < card2 := by dsimp only [card2]; exact Nat.cast_pos.mpr Fintype.card_pos
      have hLamTerm : (1 + 2 * R_tot_2) * (card2 * lam_S) =
          (1 / 4 : ℝ) * egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m := by
        dsimp only [lam_S]
        have hDen : (1 + 2 * R_tot_2) ≠ 0 := by linarith only [hRtot0]
        field_simp [hDen, hC2Pos.ne'] <;> ring
      have hSplit : (1 + 2 * R_tot_2) * (card2 * (lam_S + (N : ℝ) * (M_abs_S / qDen_min) * p_bad_S)) =
          (1 + 2 * R_tot_2) * (card2 * lam_S) +
          (1 + 2 * R_tot_2) * (card2 * ((N : ℝ) * (M_abs_S / qDen_min) * p_bad_S)) := by ring
      rw [hSplit, hLamTerm]
      have hBiasS' : (1 + 2 * R_tot_2) * (card2 * ((N : ℝ) * (M_abs_S / qDen_min) * p_bad_S)) ≤
          (1 / 4 : ℝ) * egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m := hBiasS
      linarith only [hBiasS'])
    -- `hRawAbs`:
    (fun idx _ σ j hj ω => by
      have hS1 := abs_egloSOpenWt_le hn p.R0 M_dir RB2 hm (fun _ => 1) (fun _ => by norm_num)
        (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1))) idx.1.1 idx.2.1.1 idx.2.2.1 σ
      have hS0 := abs_egloSOpenWt_le hn p.R0 M_dir RB2 hm (fun _ => 1) (fun _ => by norm_num)
        (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j)) idx.1.1 idx.2.1.1 idx.2.2.1 σ
      have hT1 := abs_egloTSClean_le hn3 p.R0 M_dir RB2 hm hC00 huMax0 hEta0 (by norm_num : (0 : ℝ) ≤ 320000)
        ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1
        (unifiedStepCellDensity_le hn (Nat.succ_le_of_lt hj) idx.1.1) (fun d => σ (0, d)) (fun d => σ (1, d))
      have hT0 := abs_egloTSClean_le hn3 p.R0 M_dir RB2 hm hC00 huMax0 hEta0 (by norm_num : (0 : ℝ) ≤ 320000)
        ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1
        (unifiedStepCellDensity_le hn hj.le idx.1.1) (fun d => σ (0, d)) (fun d => σ (1, d))
      have hN6 : 0 ≤ (n : ℝ) ^ 6 := by positivity
      have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h67 : (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 7 := by
        calc (n : ℝ) ^ 6 = (n : ℝ) ^ 6 * 1 := (mul_one _).symm
          _ ≤ (n : ℝ) ^ 6 * (n : ℝ) := mul_le_mul_of_nonneg_left hnGe1 hN6
          _ = (n : ℝ) ^ 7 := (pow_succ _ 6).symm
      have hN67 : (N : ℝ) * ((n : ℝ) ^ 6) ≤ 2 * ((n : ℝ) ^ 7) := by
        calc (N : ℝ) * ((n : ℝ) ^ 6) ≤ (2 * (n : ℝ)) * ((n : ℝ) ^ 6) := mul_le_mul_of_nonneg_right hNLe2n hN6
          _ = 2 * ((n : ℝ) ^ 7) := by ring
      have hTri1 := abs_sub (X idx σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩))
        (X idx σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩))
      have hTriA := abs_sub
        (egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1))) idx.1.1 idx.2.1.1 idx.2.2.1 σ)
        (egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
          (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)))
      have hTriB := abs_sub
        (egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j)) idx.1.1 idx.2.1.1 idx.2.2.1 σ)
        (egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
          (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)))
      dsimp only [X, M_abs_S] at hTri1 ⊢
      linarith only [hTri1, hTriA, hTriB, hS1, hS0, hT1, hT0, h67, hN67,
        show ((N : ℝ) + 2 * (320000 : ℝ)) * (n : ℝ) ^ 6 = (N : ℝ) * (n : ℝ) ^ 6 + 640000 * (n : ℝ) ^ 6 by ring])
    -- `hCondBad`:
    (fun idx hLive σ j hj ω hjCut => by
      refine condExp_le_of_pos_fiber μ ℱ j _ p_bad_S (by dsimp only [p_bad_S]; positivity) ω fun ω₀ hHist hProb => ?_
      have hjCut0 : j < prefixStop (ruleOrCut rStop (T_exit idx)) ω₀ :=
        lt_prefixStop_of_hist_eq hj.le (ruleOrCut rStop (T_exit idx)) hHist hjCut
      rcases (lt_prefixStop_ruleOrCut_iff rStop (T_exit idx) ω₀ hj.le).mp hjCut0 with ⟨hjI, hjEx⟩
      have hEx2 : j ≤ paperRefinedCellExitTick n p.R0 idx.2.1.1 := le_trans hjEx.le (min_le_left _ _)
      have hEx3 : j ≤ paperRefinedCellExitTick n p.R0 idx.2.2.1.cell := le_trans hjEx.le (min_le_right _ _)
      have hG := egloRS_state_good_of_lt_stop hn3 hM hDiv80k hMSize q hcCellPos hCstk A_stk
        rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk hRB2Pos hRB2GeR0 hRB2LeN hLogGe2 hnSize
        hQSlN hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN hδYLeLog hEps1Le1 hDel3 hPthinLe1
        hB1Sub hB2Sub hMvSub hInvLogQ hScaleSumN j hj ω₀ hjI hProb
      rcases hG with ⟨hNotAb, _, hNonempty, _, _, _, _, _, _, _, hCellAffBad⟩
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hNotStop : ¬ rStop jF (pathPrefix ω₀ jF) := fun hF => by
        have hLe : prefixStop rStop ω₀ ≤ j := (firstFailure_le_iff _ jF).mpr ⟨jF, le_rfl, hF⟩; omega
      have hNotQ := hCovQ jF (pathPrefix ω₀ jF) hNotStop
      have hBdy := eglo_hBdySmall_of_bound q hn3 hj.le hLogGe2 hMLe2Pow hMLeN hRB2Lo hBdyCal
      set st := ω₀ ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hPtJ : pathPrefix ω₀ jF (Fin.last j) = st := by unfold pathPrefix; congr 1
      let P_bad : FullProcessState n (PaperBand1LineIdx n p.R0) → Prop := fun s' =>
        B_norm_S < |(1 / qDen idx (j + 1)) *
          (X idx σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix (stepExtPath ω₀ j s') ⟨j + 1, Nat.succ_lt_succ hj⟩) -
           X idx σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω₀ ⟨j, Nat.lt_succ_of_lt hj⟩))|
      rw [condExp_congr_fiber μ ℱ j ω₀ (g := badIndicator (fun ω' => P_bad (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)))
        (fun ω' hH' => by
          unfold badIndicator
          refine if_congr ?_ rfl rfl
          have hP1 := pathPrefix_stepExtPath_eq_of_hist_eq hj hH'
          have hP0 := pathPrefix_eq_of_hist_eq hj.le hH'
          dsimp only [P_bad]
          rw [hP1, hP0])]
      have hStep2 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.2.1.1
      have hStep3 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.2.2.1.cell
      have hVar2 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.2.1.1).2 (fun d => σ (0, d))
      have hVar3 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.2.2.1.cell).2 (fun d => σ (1, d))
      have hcQ1 : egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT := hTolCalN j hj
        have hB : (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) ≤ 1 :=
          pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hB0 : 0 ≤ (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) := by
          unfold certEpsDir; positivity
        have hTol1 : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        have hTol0 : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_nonneg
        have hQNN : 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_nonneg (egloCQ_pos p q (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le _)
        nlinarith only [hT, hB, hB0, hTol1, hTol0, hQNN]
      have hOpenWt3 : egloT3 hn p.R0 M_dir RB2 hm idx.1.1 idx.2.1.1 idx.2.2.1 *
          ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1).card : ℝ) ≤
          2 * (64 * egloRScale n m) * qSl j idx.2.2.1.cell := by
        have h := eglo_openWt3_le_of_not_egloQ p hn3 M_dir RB2 hRB2Pos jF (pathPrefix ω₀ jF) hNotQ hcQ1 idx.1.1 idx.2.1.1 idx.2.2 hEx3
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hOpenWt2 : (∑ ij : Fin m × Fin m,
          egloT2 hn p.R0 M_dir RB2 hm idx.1.1 ⟨idx.2.1.1, ij.1, ij.2⟩ idx.2.2.1 *
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨idx.2.1.1, ij.1, ij.2⟩).card : ℝ)) ≤
          2 * (64 * egloRScale n m) * qSl j idx.2.1.1 := by
        have h := eglo_openWt2_le_of_not_egloQ p hn3 hM hRB2Pos (egloCQ_pos p q (by omega)).le hScaleRatio
          jF (pathPrefix ω₀ jF) hNotQ hBdy idx.1.1 idx.2.1.1 idx.2.1.2 hLive.1 hEx2 idx.2.2.1
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hεSqJ : ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        refine le_trans ?_ hEpsSqLe1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
          (sq_nonneg _)
      have hε1J : (Fintype.card (Band1StateSig p.R0) : ℝ) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        refine le_trans ?_ hEps1Le1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
          (Nat.cast_nonneg _)
      have hWhB := eglo_whRho_cur_and_step_le hn3 hM q rStop hCovCore hCovQ hRB2Pos hRB2Lo hLogGe2
        hMLe2Pow hMLeN hScaleRatio hArea2 hBetaLo hBdyCal hj ω₀ hjI idx.1.1 idx.2.1.1 idx.2.2.1
      have hBadBound := condExp_badIndicator_of_cellAff_le2 (M_dir := M_dir) (RB2 := RB2) hn hj p.C0 p.uMax p.eta1
        ω₀ hProb hNotAb hNonempty idx.2.1.1 idx.2.2.1.cell
        (B_aff := egloRSBaff p.R0 M_dir p.C0 p.eta1 n) (p_cell := 2 * Real.exp (-((Real.log (n : ℝ)) ^ 2)))
        P_bad
        (fun s hPickO hAff2 hAff3 => by
          dsimp only [P_bad]; push Not
          set st' := stepFromCoins spec.linePts st s.1 s.2.1 s.2.2
          set ω_ext := stepExtPath ω₀ j st'
          have hExtJ1 : ω_ext ⟨j + 1, Nat.succ_lt_succ hj⟩ = st' := by
            dsimp only [ω_ext]; unfold stepExtPath; simp
          have hExtJ : ω_ext ⟨j, Nat.lt_succ_of_le hj.le⟩ = st := by
            dsimp only [ω_ext]; unfold stepExtPath
            have hNe : ¬ (j = j + 1) := by omega
            simp only [hNe, ↓reduceIte]; rfl
          have hSubO : st'.openSet ⊆ st.openSet := stepFromCoins_openSet_subset _ _ _ _ _
          have hPfxLe := pathPrefix_stepExtPath_at_j hj ω₀ st'
          have hWhExt := egloWhRho_stepExtPath_eq hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 hj ω₀ st' idx.1.1 idx.2.1.1 idx.2.2.1
          have hTS := egloTSClean_norm_step_diff_le hn3 hm hj hC00 huMax0 hEta0 idx.1.1 idx.2.1.1 idx.2.2.1
            ω_ext (by rw [hExtJ1, hExtJ]; exact hSubO)
            (W_cap := 64 * egloRScale n m) (B_aff := egloRSBaff p.R0 M_dir p.C0 p.eta1 n)
            (T_max := 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) (Δ_max := egloRSDeltaMax p.C0 p.eta1 n)
            (varB := egloRSvarB p.R0 n)
            (M_whTot := (704 * (160000 : ℝ) / c_beta) * egloSScale n m)
            (M_whStep := (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m)
            (ρ_next_max := 320000) (u_max := 160000)
            (by positivity) hDel2 (by norm_num) (by norm_num)
            (by rw [hPfxLe]; exact hWhB.2)
            (by rw [hWhExt, hPfxLe]; exact hWhB.1)
            (unifiedStepCellDensity_le hn (Nat.succ_le_of_lt hj) idx.1.1)
            (stage_cell_velocity_le (certStageOfStep n j) idx.1.1)
            (by rw [hExtJ1, hExtJ]; exact hAff2)
            (by rw [hExtJ1, hExtJ]; exact hAff3)
            (egloBTrip_le_64_egloRScale M_dir hn3 hRB2Pos hm idx.1.1 idx.2.1.1 idx.2.2.1)
            (by rw [hExtJ]; exact hOpenWt3)
            (by rw [hExtJ]; exact hOpenWt2)
            (egloT3_le_24_sq_log hn3 hRB2Pos hm idx.1.1 idx.2.1.1 idx.2.2.1)
            (fun ij => egloT2_le_24_sq_log hn3 hRB2Pos hm idx.1.1 ⟨idx.2.1.1, ij.1, ij.2⟩ idx.2.2.1)
            (fun c hc => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc
              rcases hc with rfl | rfl
              · exact hStep2.1
              · exact hStep3.1)
            (fun d => σ (0, d)) (fun d => σ (1, d)) hVar2 hVar3
          rw [hPfxLe] at hTS
          have hqPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
          have hSOpen := egloSOpenWt_step_diff_le_of_affected hn hm (fun _ => 1) (fun _ => by norm_num)
            st st' s.1 hSubO rfl hPickO idx.1.1 idx.2.1.1 idx.2.2.1
            (M_create := 52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.2.1.1 * qSl j idx.2.2.1.cell)
            (M_v := 7680001 * ((n : ℝ) * Real.log (n : ℝ)) * qSl j idx.2.1.1)
            (M_w := 7680028 * ((n : ℝ) * Real.log (n : ℝ)) * qSl j idx.2.2.1.cell)
            (by have := (hqPos j idx.2.1.1).le; have := (hqPos j idx.2.2.1.cell).le; positivity)
            (by have := (hqPos j idx.2.1.1).le; positivity)
            (by have := (hqPos j idx.2.2.1.cell).le; positivity)
            (fun _ => by
              rw [band3CollinearPairs_symm]
              exact eglo_Mw_R_le_of_hStk2 hn3 hRB2Pos hm st idx.2.1.1 idx.2.2.1 s.1 hScaleLe4 (le_trans hεSqJ (by norm_num))
                (hStk.hStk2 j hj ω₀ hjI idx.2.1.1 idx.2.2.1 idx.2.1.2 (liveMicroCellIdx_cell_mem idx.2.2) hLive.1 hLive.2 hEx2 hEx3 s.1 hPickO))
            (fun v hv => eglo_Mv_S_le_of_hStkS3 hn3 hRB2Pos hj.le st idx.1.1 idx.2.1.1 v hε1J
              (hStk.hStkS3 j hj ω₀ hjI idx.1.1 idx.2.1.1 idx.1.2 idx.2.1.2 hLive.1 hEx2 v (Finset.mem_inter.mp hv).1))
            (fun w hw => eglo_Mw_S_le_of_hStkS2 hn3 hRB2Pos hm hj.le st idx.1.1 idx.2.2.1 w hScaleLe4 hε1J
              (hStk.hStkS2 j hj ω₀ hjI idx.1.1 idx.2.2.1 idx.1.2 (liveMicroCellIdx_cell_mem idx.2.2) hLive.2 hEx3 w (Finset.mem_inter.mp hw).1))
            σ
          have hqDenPos : 0 < qDen idx (j + 1) := mul_pos (hqPos _ _) (hqPos _ _)
          have hSOpenNorm : |(1 / qDen idx (j + 1)) *
              (egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st' idx.1.1 idx.2.1.1 idx.2.2.1 σ -
               egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ)| ≤
              208 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) +
              30720058 * (n : ℝ) * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n := by
            rw [abs_mul, abs_of_pos (one_div_pos.mpr hqDenPos)]
            refine le_trans (mul_le_mul_of_nonneg_left hSOpen (one_div_nonneg.mpr hqDenPos.le)) ?_
            have hAC : (1 / qDen idx (j + 1)) * (52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.2.1.1 * qSl j idx.2.2.1.cell) ≤
                208 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
              have hEq : (1 / qDen idx (j + 1)) * (52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.2.1.1 * qSl j idx.2.2.1.cell) =
                  52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) *
                    ((qSl j idx.2.1.1 / qSl (j + 1) idx.2.1.1) * (qSl j idx.2.2.1.cell / qSl (j + 1) idx.2.2.1.cell)) := by
                dsimp only [qDen]; field_simp [(hqPos _ _).ne'] <;> ring
              rw [hEq]
              have hR23 : (qSl j idx.2.1.1 / qSl (j + 1) idx.2.1.1) * (qSl j idx.2.2.1.cell / qSl (j + 1) idx.2.2.1.cell) ≤ 4 := by
                calc _ ≤ 2 * 2 := mul_le_mul hStep2.2 hStep3.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (by norm_num)
                  _ = 4 := by norm_num
              have hM := mul_le_mul_of_nonneg_left hR23 (by positivity : (0 : ℝ) ≤ 52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))
              linarith only [hM]
            have hAV : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.2.2.1.cell)).card : ℝ) *
                (7680001 * ((n : ℝ) * Real.log (n : ℝ)) * qSl j idx.2.1.1)) ≤
                15360002 * (n : ℝ) * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n := by
              have hEq : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.2.2.1.cell)).card : ℝ) *
                  (7680001 * ((n : ℝ) * Real.log (n : ℝ)) * qSl j idx.2.1.1)) =
                  7680001 * ((n : ℝ) * Real.log (n : ℝ)) *
                    ((((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.2.2.1.cell)).card : ℝ) / qSl (j + 1) idx.2.2.1.cell) *
                     (qSl j idx.2.1.1 / qSl (j + 1) idx.2.1.1)) := by
                dsimp only [qDen]; field_simp [(hqPos _ _).ne'] <;> ring
              rw [hEq]
              have hM := mul_le_mul_of_nonneg_left
                (mul_le_mul hAff3 hStep2.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (egloRSBaff_pos p.R0 M_dir hC00 hEta0 hn3).le)
                (by positivity : (0 : ℝ) ≤ 7680001 * ((n : ℝ) * Real.log (n : ℝ)))
              linarith only [hM]
            have hAW : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.2.1.1)).card : ℝ) *
                (7680028 * ((n : ℝ) * Real.log (n : ℝ)) * qSl j idx.2.2.1.cell)) ≤
                15360056 * (n : ℝ) * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n := by
              have hEq : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.2.1.1)).card : ℝ) *
                  (7680028 * ((n : ℝ) * Real.log (n : ℝ)) * qSl j idx.2.2.1.cell)) =
                  7680028 * ((n : ℝ) * Real.log (n : ℝ)) *
                    ((((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.2.1.1)).card : ℝ) / qSl (j + 1) idx.2.1.1) *
                     (qSl j idx.2.2.1.cell / qSl (j + 1) idx.2.2.1.cell)) := by
                dsimp only [qDen]; field_simp [(hqPos _ _).ne'] <;> ring
              rw [hEq]
              have hM := mul_le_mul_of_nonneg_left
                (mul_le_mul hAff2 hStep3.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (egloRSBaff_pos p.R0 M_dir hC00 hEta0 hn3).le)
                (by positivity : (0 : ℝ) ≤ 7680028 * ((n : ℝ) * Real.log (n : ℝ)))
              linarith only [hM]
            rw [mul_add, mul_add]; linarith only [hAC, hAV, hAW]
          have hPfx1 : pathPrefix ω_ext ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) = st' := by
            unfold pathPrefix; exact hExtJ1
          have hPfx0 : pathPrefix ω₀ ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j) = st := by
            unfold pathPrefix; rfl
          have hSplit : (1 / qDen idx (j + 1)) *
              (X idx σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω_ext ⟨j + 1, Nat.succ_lt_succ hj⟩) -
               X idx σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω₀ ⟨j, Nat.lt_succ_of_lt hj⟩)) =
              (1 / qDen idx (j + 1)) *
                (egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st' idx.1.1 idx.2.1.1 idx.2.2.1 σ -
                 egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ) -
              (1 / qDen idx (j + 1)) *
                (egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
                    (pathPrefix ω_ext ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) -
                 egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                    (pathPrefix ω₀ ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d))) := by
            dsimp only [X]; rw [hPfx1, hPfx0]; ring
          rw [hSplit]
          have hTri := abs_sub
            ((1 / qDen idx (j + 1)) * (egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st' idx.1.1 idx.2.1.1 idx.2.2.1 σ -
              egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ))
            ((1 / qDen idx (j + 1)) * (egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
                (pathPrefix ω_ext ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) -
              egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                (pathPrefix ω₀ ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d))))
          have hTSAffEq : (320000 / (n : ℝ)) * (2 * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n) =
              15360000 * (n : ℝ) * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n := by
            field_simp [hnPos.ne'] <;> ring
          dsimp only [B_norm_S, qDen, qSl, c_beta] at hTri hSOpenNorm hTS ⊢
          unfold egloRSBnormS
          linarith only [hTri, hSOpenNorm, hTS, hTSAffEq,
            show (320000 / (n : ℝ)) * (2 * (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n +
                (32 * egloRSDeltaMax p.C0 p.eta1 n + 8 * egloRSvarB p.R0 n) * (64 * egloRScale n m)) =
              (320000 / (n : ℝ)) * (2 * (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n) +
              (320000 / (n : ℝ)) * ((32 * egloRSDeltaMax p.C0 p.eta1 n + 8 * egloRSvarB p.R0 n) * (64 * egloRScale n m)) by ring])
        (hCellAffBad idx.2.1.1 idx.2.1.2 hLive.1 hEx2)
        (hCellAffBad idx.2.2.1.cell (liveMicroCellIdx_cell_mem idx.2.2) hLive.2 hEx3)
      dsimp only [p_bad_S]; linarith only [hBadBound])
    -- `hCondAbs`:
    (fun idx hLive σ j hj ω hjCut => by
      refine condExp_le_of_pos_fiber μ ℱ j _ A_step_S hAstepPos.le ω fun ω₀ hHist hProb => ?_
      have hjCut0 : j < prefixStop (ruleOrCut rStop (T_exit idx)) ω₀ :=
        lt_prefixStop_of_hist_eq hj.le (ruleOrCut rStop (T_exit idx)) hHist hjCut
      rcases (lt_prefixStop_ruleOrCut_iff rStop (T_exit idx) ω₀ hj.le).mp hjCut0 with ⟨hjI, hjEx⟩
      have hEx2 : j ≤ paperRefinedCellExitTick n p.R0 idx.2.1.1 := le_trans hjEx.le (min_le_left _ _)
      have hEx3 : j ≤ paperRefinedCellExitTick n p.R0 idx.2.2.1.cell := le_trans hjEx.le (min_le_right _ _)
      have hG := egloRS_state_good_of_lt_stop hn3 hM hDiv80k hMSize q hcCellPos hCstk A_stk
        rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk hRB2Pos hRB2GeR0 hRB2LeN hLogGe2 hnSize
        hQSlN hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN hδYLeLog hEps1Le1 hDel3 hPthinLe1
        hB1Sub hB2Sub hMvSub hInvLogQ hScaleSumN j hj ω₀ hjI hProb
      rcases hG with ⟨hNotAb, _, hNonempty, _, _, _, _, _, hSlackAll, hSlAll, _⟩
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hNotStop : ¬ rStop jF (pathPrefix ω₀ jF) := fun hF => by
        have hLe : prefixStop rStop ω₀ ≤ j := (firstFailure_le_iff _ jF).mpr ⟨jF, le_rfl, hF⟩; omega
      have hNotQ := hCovQ jF (pathPrefix ω₀ jF) hNotStop
      have hNotCore := hCovCore jF (pathPrefix ω₀ jF) hNotStop
      have hBdy := eglo_hBdySmall_of_bound q hn3 hj.le hLogGe2 hMLe2Pow hMLeN hRB2Lo hBdyCal
      set st := ω₀ ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hPtJ : pathPrefix ω₀ jF (Fin.last j) = st := by unfold pathPrefix; congr 1
      have hOpenLo : ∀ c ∈ spec.A_cur j, (1 / 2 : ℝ) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c ≤
          ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := fun c hc => by
        have h := eglo_openLo_of_not_core hn p.C0 p.uMax p.eta1 hj (pathPrefix ω₀ jF) hNotCore c hc
        rwa [hPtJ] at h
      have hStep2 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.2.1.1
      have hStep3 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.2.2.1.cell
      have hVar2 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.2.1.1).2 (fun d => σ (0, d))
      have hVar3 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.2.2.1.cell).2 (fun d => σ (1, d))
      have hcQ1 : egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT := hTolCalN j hj
        have hB : (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) ≤ 1 :=
          pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hB0 : 0 ≤ (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) := by
          unfold certEpsDir; positivity
        have hTol1 : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        have hTol0 : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_nonneg
        have hQNN : 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_nonneg (egloCQ_pos p q (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le _)
        nlinarith only [hT, hB, hB0, hTol1, hTol0, hQNN]
      have hOpenB3 : ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1).card : ℝ) ≤
          2 * egloScaleB n m * qSl j idx.2.2.1.cell := by
        have h := eglo_openB3_le_of_not_egloQ p hn M_dir RB2 jF (pathPrefix ω₀ jF) hNotQ hcQ1 idx.2.2 hEx3
        dsimp only at h; rwa [hPtJ] at h
      have hOpenWt3 : egloT3 hn p.R0 M_dir RB2 hm idx.1.1 idx.2.1.1 idx.2.2.1 *
          ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1).card : ℝ) ≤
          2 * (64 * egloRScale n m) * qSl j idx.2.2.1.cell := by
        have h := eglo_openWt3_le_of_not_egloQ p hn3 M_dir RB2 hRB2Pos jF (pathPrefix ω₀ jF) hNotQ hcQ1 idx.1.1 idx.2.1.1 idx.2.2 hEx3
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hOpenWt2 : (∑ ij : Fin m × Fin m,
          egloT2 hn p.R0 M_dir RB2 hm idx.1.1 ⟨idx.2.1.1, ij.1, ij.2⟩ idx.2.2.1 *
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨idx.2.1.1, ij.1, ij.2⟩).card : ℝ)) ≤
          2 * (64 * egloRScale n m) * qSl j idx.2.1.1 := by
        have h := eglo_openWt2_le_of_not_egloQ p hn3 hM hRB2Pos (egloCQ_pos p q (by omega)).le hScaleRatio
          jF (pathPrefix ω₀ jF) hNotQ hBdy idx.1.1 idx.2.1.1 idx.2.1.2 hLive.1 hEx2 idx.2.2.1
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hεSqJ : ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        refine le_trans ?_ hEpsSqLe1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
          (sq_nonneg _)
      have hε1J : (Fintype.card (Band1StateSig p.R0) : ℝ) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        refine le_trans ?_ hEps1Le1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
          (Nat.cast_nonneg _)
      have hWhB := eglo_whRho_cur_and_step_le hn3 hM q rStop hCovCore hCovQ hRB2Pos hRB2Lo hLogGe2
        hMLe2Pow hMLeN hScaleRatio hArea2 hBetaLo hBdyCal hj ω₀ hjI idx.1.1 idx.2.1.1 idx.2.2.1
      have hR1 : ∀ l : PaperBand1LineIdx n p.R0, spec.targetRate j l ≤ certBand1RateConst / (n : ℝ) := fun l =>
        band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le l.dirIdx _
      have hSOpenExp := egloSOpenWt_condExp_abs_diff_le hn p.R0_pos hRB2GeR0 hm hj p.C0 p.uMax p.eta1
        (fun _ => 1) (fun _ => by norm_num) idx.1.1 idx.2.1.1 idx.2.2.1 ω₀ hProb hNotAb hNonempty hSlackAll
        (R1_max := certBand1RateConst / (n : ℝ)) (H_sl_max := egloRSHslMax p.C0 p.eta1 n)
        (P_thin_max := egloRSPthinMax p.C0 p.eta1 n)
        hR1 (fun u hu _ => ⟨(hSlAll u hu).2.2.1, (hSlAll u hu).2.2.2⟩) σ
      have hTSExp := egloTSClean_norm_condExp_abs_diff_le hn3 p.R0_pos hRB2GeR0 hm hj hC00 huMax0 hEta0
        idx.1.1 idx.2.1.1 idx.2.2.1 ω₀ hProb hNotAb hNonempty hSlackAll
        (W_cap := 64 * egloRScale n m) (R1_max := certBand1RateConst / (n : ℝ))
        (H_sl_max := egloRSHslMax p.C0 p.eta1 n) (P_thin_max := egloRSPthinMax p.C0 p.eta1 n)
        (Δ_max := egloRSDeltaMax p.C0 p.eta1 n) (varB := egloRSvarB p.R0 n)
        (M_whTot := (704 * (160000 : ℝ) / c_beta) * egloSScale n m)
        (M_whStep := (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m)
        (ρ_next_max := 320000) (u_max := 160000)
        (div_nonneg certBand1RateConst_pos.le hnPos.le)
        (by unfold egloRSHslMax certAlphaDiscDerivMax; positivity)
        (by unfold egloRSPthinMax certAlphaDiscDerivMax; positivity) hDel2 (by norm_num) (by norm_num)
        hWhB.2 hWhB.1
        (unifiedStepCellDensity_le hn (Nat.succ_le_of_lt hj) idx.1.1)
        (stage_cell_velocity_le (certStageOfStep n j) idx.1.1)
        hR1 (fun u hu _ => ⟨(hSlAll u hu).2.2.1, (hSlAll u hu).2.2.2⟩)
        (egloBTrip_le_64_egloRScale M_dir hn3 hRB2Pos hm idx.1.1 idx.2.1.1 idx.2.2.1)
        hOpenWt3 hOpenWt2
        (fun c hc => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl
          · exact hStep2.1
          · exact hStep3.1)
        (fun d => σ (0, d)) (fun d => σ (1, d)) hVar2 hVar3
      have hqPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
      have hqDenPos : 0 < qDen idx (j + 1) := mul_pos (hqPos _ _) (hqPos _ _)
      have hQRat2 : qDen idx j / qDen idx (j + 1) ≤ 4 := by
        have hEq : qDen idx j / qDen idx (j + 1) =
            (qSl j idx.2.1.1 / qSl (j + 1) idx.2.1.1) *
            (qSl j idx.2.2.1.cell / qSl (j + 1) idx.2.2.1.cell) := by
          dsimp only [qDen]; field_simp [(hqPos _ _).ne'] <;> ring
        rw [hEq]
        calc _ ≤ 2 * 2 := mul_le_mul hStep2.2 hStep3.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (by norm_num)
          _ = 4 := by norm_num
      have hPickOpen := eglo_pickC1_mul_openTripCard_div_le hn3 hRB2Pos hj hcBetaPos A_stk rStop hStk ω₀ hjI
        idx.1.1 idx.2.1.1 idx.2.1.2 idx.2.2.1 hLive.1 hEx2 hArea2 hOpenLo (hBetaLo j hj idx.1.1) hεSqJ hOpenB3 hQRat2
      have hPlacedCard := eglo_placedTripCard_le_of_hStkS3 hn3 hRB2Pos hm hj.le st idx.1.1 idx.2.1.1 idx.2.2.1 hε1J hOpenB3
        (fun v hv => hStk.hStkS3 j hj ω₀ hjI idx.1.1 idx.2.1.1 idx.1.2 idx.2.1.2 hLive.1 hEx2 v (Finset.mem_inter.mp hv).1)
      have hPlacedNorm : (1 / qDen idx (j + 1)) *
          (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1,
            (band3CollinearPairs RB2 v
              (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1)
              (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.2.1.1) : ℝ)) ≤
          61440008 * egloSScale n m := by
        calc _ ≤ (1 / qDen idx (j + 1)) * (15360002 * egloSScale n m * qDen idx j) :=
              mul_le_mul_of_nonneg_left hPlacedCard (one_div_nonneg.mpr hqDenPos.le)
          _ = (qDen idx j / qDen idx (j + 1)) * (15360002 * egloSScale n m) := by field_simp [hqDenPos.ne'] <;> ring
          _ ≤ 4 * (15360002 * egloSScale n m) :=
              mul_le_mul_of_nonneg_right hQRat2 (by have := egloSScale_pos (by omega : 2 ≤ n) m; positivity)
          _ = 61440008 * egloSScale n m := by ring
      rw [condExp_congr_fiber μ ℱ j ω₀ (g := fun ω' =>
        |(1 / qDen idx (j + 1)) *
          ((egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
            egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
              (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1
              (fun d => σ (0, d)) (fun d => σ (1, d))) -
           (egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ -
            egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
              (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1
              (fun d => σ (0, d)) (fun d => σ (1, d))))|) (fun ω' hH' => by
        have hAg := agree_of_pathFiltration_eq hj.le hH' ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
        have hP1 : pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) = ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ := by unfold pathPrefix; congr 1
        have hP0 : pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j) = st := by unfold pathPrefix; simpa [st] using hAg
        dsimp only [X]; rw [hP1, hP0])]
      have hMono : μ.condExp ℱ j (fun ω' =>
          |(1 / qDen idx (j + 1)) *
            ((egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
              egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
                (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d))) -
             (egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ -
              egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d))))|) ω₀ ≤
          μ.condExp ℱ j (fun ω' =>
            (1 / qDen idx (j + 1)) *
              |egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
               egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ| +
            |(1 / qDen idx (j + 1)) *
              (egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
                (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)) -
               egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)))|) ω₀ :=
        μ.condExp_mono ℱ j (fun ω' => by
          have hSp : (1 / qDen idx (j + 1)) *
              ((egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
                egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
                  (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d))) -
               (egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ -
                egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                  (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)))) =
              (1 / qDen idx (j + 1)) *
                (egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
                 egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ) -
              (1 / qDen idx (j + 1)) *
                (egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
                  (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) -
                 egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                  (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d))) := by ring
          rw [hSp]
          refine le_trans (abs_sub _ _) ?_
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hqDenPos)]) ω₀
      rw [μ.condExp_add, μ.condExp_const_mul] at hMono
      have hRateNN : 0 ≤ D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n := by
        unfold egloRSHslMax egloRSPthinMax certAlphaDiscDerivMax; have := certBand1RateConst_pos.le; positivity
      have hPart1 : (1 / qDen idx (j + 1)) *
          μ.condExp ℱ j (fun ω' => |egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
            egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st idx.1.1 idx.2.1.1 idx.2.2.1 σ|) ω₀ ≤
          (1024 * (160000 : ℝ) / c_beta) * (egloSScale n m / (n : ℝ)) +
          122880016 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) * egloSScale n m := by
        have hM1 := mul_le_mul_of_nonneg_left hSOpenExp (one_div_nonneg.mpr hqDenPos.le)
        rw [mul_add] at hM1
        have hT1 : (1 / qDen idx (j + 1)) * ((if idx.1.1 ∈ spec.A_cur j then
            spec.pCell j idx.1.1 / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1).card : ℝ) else 0) *
            (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1,
              (band3CollinearPairs RB2 v
                (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1)
                (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.2.1.1) : ℝ))) ≤
            (1024 * (160000 : ℝ) / c_beta) * (egloSScale n m / (n : ℝ)) := by
          rw [one_div_mul_eq_div]; exact hPickOpen
        have hT2 : (1 / qDen idx (j + 1)) * (2 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) *
            (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1,
              (band3CollinearPairs RB2 v
                (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1)
                (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.2.1.1) : ℝ))) ≤
            122880016 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) * egloSScale n m := by
          calc _ = 2 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) *
                ((1 / qDen idx (j + 1)) * _) := by ring
            _ ≤ 2 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) *
                (61440008 * egloSScale n m) := mul_le_mul_of_nonneg_left hPlacedNorm (mul_nonneg (by norm_num) hRateNN)
            _ = _ := by ring
        linarith only [hM1, hT1, hT2]
      dsimp only [A_step_S]; unfold egloRSAstepS
      dsimp only [c_beta, D_r] at hPart1 hTSExp
      linarith only [hMono, hPart1, hTSExp])
    -- `hStepDrift`:
    (fun idx hLive j hj hjEx ω hjI hProb => by
      have hEx2 : j ≤ paperRefinedCellExitTick n p.R0 idx.2.1.1 := le_trans hjEx (min_le_left _ _)
      have hEx3 : j ≤ paperRefinedCellExitTick n p.R0 idx.2.2.1.cell := le_trans hjEx (min_le_right _ _)
      have hG := egloRS_state_good_of_lt_stop hn3 hM hDiv80k hMSize q hcCellPos hCstk A_stk
        rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk hRB2Pos hRB2GeR0 hRB2LeN hLogGe2 hnSize
        hQSlN hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN hδYLeLog hEps1Le1 hDel3 hPthinLe1
        hB1Sub hB2Sub hMvSub hInvLogQ hScaleSumN j hj ω hjI hProb
      rcases hG with ⟨hNotAb, _, hNonempty, hQGe, _, hColHit, hM4, hCone, hSlackAll, hSlAll, _⟩
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hNotStop : ¬ rStop jF (pathPrefix ω jF) := fun hF => by
        have hLe : prefixStop rStop ω ≤ j := (firstFailure_le_iff _ jF).mpr ⟨jF, le_rfl, hF⟩; omega
      have hNotCore := hCovCore jF (pathPrefix ω jF) hNotStop
      have hNotQ := hCovQ jF (pathPrefix ω jF) hNotStop
      have hNotOsc : ¬ ruleGloOscWeight p hn M_dir RB2 D₀ jF (pathPrefix ω jF) := fun hF =>
        hCovRS jF (pathPrefix ω jF) hNotStop (Or.inr (Or.inl hF))
      have hNotR : ¬ ruleGloEgloR p hn M_dir RB2 (egloCR n) jF (pathPrefix ω jF) := fun hF =>
        hCovRS jF (pathPrefix ω jF) hNotStop (Or.inr (Or.inr (Or.inl hF)))
      have hBdy := eglo_hBdySmall_of_bound q hn3 hj.le hLogGe2 hMLe2Pow hMLeN hRB2Lo hBdyCal
      set st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
      have hOpenLo : ∀ c ∈ spec.A_cur j, (1 / 2 : ℝ) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c ≤
          ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := fun c hc => by
        have h := eglo_openLo_of_not_core hn p.C0 p.uMax p.eta1 hj (pathPrefix ω jF) hNotCore c hc
        rwa [hPtJ] at h
      have hStep2 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.2.1.1
      have hStep3 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.2.2.1.cell
      have hΔBoth : ∀ c ∈ ({idx.2.1.1, idx.2.2.1.cell} : Finset (PaperRefinedCell p.R0)),
          (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
              (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c -
           concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
              (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c) * Real.log (n : ℝ) ≤
            egloRSDeltaMax p.C0 p.eta1 n := fun c hc => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact hStep2.1
        · exact hStep3.1
      have hQDenRatio3 : qDen idx j / qDen idx (j + 1) ≤ 3 := by
        have hRat := concreteQSlHatGen_prod2_ratio_le hn3 p.R0 M_dir RB2 hC00 huMax0 hEta0 j idx.2.1.1 idx.2.2.1.cell
          (by linarith only [hStep2.1, hStep3.1, hDel2])
        dsimp only at hRat; linarith only [hRat.2.2.2.2, hStep2.1, hStep3.1, hDel2]
      have hTolHalf : 3 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * c_beta := by
        have hT := hTolCalN j hj
        have hTol1 : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        dsimp only [c_beta] at hcBetaPos ⊢
        nlinarith only [hT, hTol1, hcBetaPos]
      have hcQ1 : egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT := hTolCalN j hj
        have hB : c_beta ≤ 1 := pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hTol1 : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        have hTol0 : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_nonneg
        have hQNN : 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_nonneg (egloCQ_pos p q (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le _)
        dsimp only [c_beta] at hB hcBetaPos
        nlinarith only [hT, hB, hcBetaPos, hTol1, hTol0, hQNN]
      have hcQ3 : 3 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT := hTolCalN j hj
        have hB : c_beta ≤ 1 := pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hTol1 : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        have hTol0 : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_nonneg
        dsimp only [c_beta] at hB hcBetaPos
        nlinarith only [hT, hB, hcBetaPos, hTol1, hTol0]
      have hOpenB3 : ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1).card : ℝ) ≤
          2 * egloScaleB n m * qSl j idx.2.2.1.cell := by
        have h := eglo_openB3_le_of_not_egloQ p hn M_dir RB2 jF (pathPrefix ω jF) hNotQ hcQ1 idx.2.2 hEx3
        dsimp only at h; rwa [hPtJ] at h
      have hOpenWt3 : egloT3 hn p.R0 M_dir RB2 hm idx.1.1 idx.2.1.1 idx.2.2.1 *
          ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1).card : ℝ) ≤
          128 * egloRScale n m * qSl j idx.2.2.1.cell := by
        have h := eglo_openWt3_le_of_not_egloQ p hn3 M_dir RB2 hRB2Pos jF (pathPrefix ω jF) hNotQ hcQ1 idx.1.1 idx.2.1.1 idx.2.2 hEx3
        dsimp only at h; rwa [hPtJ] at h
      have hOpenC2 : ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.2.1.1).card : ℝ) ≤
          ((n : ℝ) ^ 2) * qSl j idx.2.1.1 := by
        have h := eglo_openC_le_of_not_egloQ p hn3 M_dir RB2 (egloCQ_pos p q (by omega)).le hScaleSumN
          jF (pathPrefix ω jF) hNotQ hcQ3 idx.2.1.1 idx.2.1.2 hLive.1 hEx2
        dsimp only at h; rwa [hPtJ] at h
      have hOpenWt2 : (∑ ij : Fin m × Fin m,
          egloT2 hn p.R0 M_dir RB2 hm idx.1.1 ⟨idx.2.1.1, ij.1, ij.2⟩ idx.2.2.1 *
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨idx.2.1.1, ij.1, ij.2⟩).card : ℝ)) ≤
          128 * egloRScale n m * qSl j idx.2.1.1 := by
        have h := eglo_openWt2_le_of_not_egloQ p hn3 hM hRB2Pos (egloCQ_pos p q (by omega)).le hScaleRatio
          jF (pathPrefix ω jF) hNotQ hBdy idx.1.1 idx.2.1.1 idx.2.1.2 hLive.1 hEx2 idx.2.2.1
        dsimp only at h; rwa [hPtJ] at h
      have hWhB := eglo_whRho_cur_and_step_le hn3 hM q rStop hCovCore hCovQ hRB2Pos hRB2Lo hLogGe2
        hMLe2Pow hMLeN hScaleRatio hArea2 hBetaLo hBdyCal hj ω hjI idx.1.1 idx.2.1.1 idx.2.2.1
      have hOscW := eglo_osc_bounds_of_not_ruleGloOscWeight p hn M_dir RB2 D₀ jF (pathPrefix ω jF) hNotOsc
        idx.1.1 idx.2.1.1 idx.1.2 idx.2.1.2 idx.2.2.1 (liveMicroCellIdx_cell_mem idx.2.2)
      have hOsc2 := (hOscW.1 hLive.1 hEx2).1; dsimp only at hOsc2; rw [hPtJ] at hOsc2
      have hDQ3 : (∑ σ₃ : Band1StateSig p.R0, |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st idx.2.2.1 σ₃| /
          qSl j idx.2.2.1.cell) ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
        have hq3P : 0 < qSl j idx.2.2.1.cell := Real.exp_pos _
        rw [← Finset.sum_div, div_le_iff₀ hq3P]
        have h := eglo_not_egloQ_micro_le p hn M_dir RB2 jF (pathPrefix ω jF) hNotQ
          idx.2.2.1.cell (liveMicroCellIdx_cell_mem idx.2.2) hLive.2 hEx3 idx.2.2.1.ix idx.2.2.1.iy
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hDQ2 : ∀ ij : Fin m × Fin m,
          (∑ σ₂ : Band1StateSig p.R0, |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨idx.2.1.1, ij.1, ij.2⟩ σ₂| /
            qSl j idx.2.1.1) ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m := fun ij => by
        have hq2P : 0 < qSl j idx.2.1.1 := Real.exp_pos _
        rw [← Finset.sum_div, div_le_iff₀ hq2P]
        have h := eglo_not_egloQ_micro_le p hn M_dir RB2 jF (pathPrefix ω jF) hNotQ
          idx.2.1.1 idx.2.1.2 hLive.1 hEx2 ij.1 ij.2
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hRatioDiff := eglo_hRatioDiff_le hn3 hC00 huMax0 hEta0 hDel2 idx.2.1.1 idx.2.2.1.cell hΔBoth
        (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.2.1.1).1
        (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.2.2.1.cell).1
      have hCreateR := eglo_hCreateR_of_not_egloR p hn3 M_dir RB2 (egloCR_pos (by omega : 2 ≤ n)).le hcBetaPos (by norm_num : (0 : ℝ) ≤ 160000)
        jF hj (pathPrefix ω jF) hNotR idx.1.1 idx.2.1.1 idx.2.1.2 idx.2.2 hLive.1 hjEx hArea2
        (fun c hc => by have h := hOpenLo c hc; rwa [hPtJ])
        (hBetaLo j hj idx.1.1) (stage_cell_velocity_le (certStageOfStep n j) idx.1.1) hQDenRatio3
      dsimp only at hCreateR; rw [hPtJ] at hCreateR
      have hTol1 : 0 < 1 - certGloCoreRelTol := by linarith only [certGloCoreRelTol_le_quarter]
      have hDriftStep := egloS_stepDrift_le (M_dir := M_dir) (RB2 := RB2) hn3 hM hRB2Pos hRB2GeR0 hm hj hC00 huMax0 hEta0
        idx.1.1 idx.2.1.1 idx.2.2.1 ω hProb hNotAb hNonempty
        (fun v hvO hvIn => ⟨by
          rcases hvIn with h2 | h3
          · exact mem_livePts_of_live_le_exitTick hn p.C0 p.uMax p.eta1 hLive.1 hEx2 h2
          · exact mem_livePts_of_live_le_exitTick hn p.C0 p.uMax p.eta1 hLive.2 hEx3 h3,
          (hSlAll v hvO).1, (hSlAll v hvO).2.1⟩)
        hSlackAll
        (Q_min := ((1 - certGloCoreRelTol) * c_cell) * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))
        (p_col_max := ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) * ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
          ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / ((1 - certGloCoreRelTol) * c_cell)) *
            ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))))
        (M_4cyc := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0))
        (M_cone := (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))
        (R1_max := certBand1RateConst / (n : ℝ))
        (H_sl_max := egloRSHslMax p.C0 p.eta1 n)
        (P_thin_max := egloRSPthinMax p.C0 p.eta1 n)
        (c_cap := egloRScCap) (L := certMaxStageRate)
        (Δ_max := egloRSDeltaMax p.C0 p.eta1 n)
        (δ_Y := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j)
        (ε_Y := C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j)
        (ρ_max := 320000) (u_max := 160000)
        (osc_T3 := (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))
        (osc_W := 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)))
        (W_cur := (704 * (160000 : ℝ) / c_beta) * egloSScale n m)
        (M_wh := (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m)
        (M_F := egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m)
        (M_T2 := (48 + 64 * ((35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1) : ℕ) : ℝ)) * ((n : ℝ) ^ 2) * Real.log (n : ℝ))
        (Δ_pick := ((160000 : ℝ) / ((n : ℝ) ^ 2)) *
          (16 * egloRSDeltaMax p.C0 p.eta1 n + 2 * (C_area / (n : ℝ)) +
           (6 / c_beta) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5)))
        (ε_ratio := 4 * egloRSDeltaMax p.C0 p.eta1 n + 2 * egloRSvarB p.R0 n)
        (createR_err := (12 * (160000 : ℝ) / c_beta) * (egloCR n / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (div_nonneg certBand1RateConst_pos.le hnPos.le)
        (by unfold egloRSHslMax certAlphaDiscDerivMax; positivity)
        (by unfold egloRSPthinMax certAlphaDiscDerivMax; positivity)
        egloRScCap_pos certMaxStageRate_pos_rs hDel2
        (by have := egloEClock_pos p n j; positivity) (by have := egloEClock_pos p n j; positivity)
        (by norm_num) (by norm_num) (by positivity) (by positivity)
        (by have := egloSScale_pos (by omega : 2 ≤ n) m; positivity)
        (by have := egloSScale_pos (by omega : 2 ≤ n) m; positivity)
        (by have := egloCQ_pos p q (by omega : 2 ≤ n); have := egloEClock_pos p n j; have := egloScaleB_pos n m; positivity)
        (by positivity)
        (by unfold egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip; have := egloCQ_pos p q (by omega : 2 ≤ n); have := egloEClock_pos p n j; positivity)
        (by unfold egloRSDeltaMax egloRSvarB egloRSerrE egloRSstepB egloRSe1 certAlphaDiscDerivMax certAlphaDiscStepLip
            have := certBand1RateConst_pos.le; have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity)
        hWhB.2 hWhB.1
        (unifiedStepCellDensity_le hn hj.le idx.1.1)
        (stage_cell_velocity_le (certStageOfStep n j) idx.1.1)
        hRatioDiff
        (fun hC1NE => by
          have h := eglo_hPickMatch_of_not_egloQ p hn3 M_dir RB2 (egloCQ_pos p q (by omega)).le hcBetaPos
            (div_nonneg hCarea hnPos.le) (hAreaN idx.1.1 idx.1.2 hC1NE).2.2 hDel2 (by norm_num : (0 : ℝ) ≤ 160000)
            hC00 huMax0 hEta0 hScaleSumN jF hj (pathPrefix ω jF) hNotQ hTolHalf
            idx.1.1 idx.2.1.1 idx.1.2 idx.2.2.1
            (fun hNE => ⟨(hAreaN idx.1.1 idx.1.2 hNE).1, (hAreaN idx.1.1 idx.1.2 hNE).2.1⟩)
            (hBetaLo j hj idx.1.1) (stage_cell_velocity_le (certStageOfStep n j) idx.1.1) hΔBoth hC1NE
          dsimp only at h; rwa [hPtJ] at h)
        hDQ3 hDQ2
        (eglo_sum_T2_le_const_sq_log hn3 hM hRB2Pos hLogGe2 hMLe2Pow hMLeN hRB2Lo hScaleRatio idx.1.1 idx.2.1.1 idx.2.2.1)
        hCreateR
        hQGe hColHit hM4 hCone
        (fun l => band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le l.dirIdx _)
        (fun c _ d => band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le d _)
        (fun u hu => ⟨(hSlAll u hu).2.2.1, (hSlAll u hu).2.2.2⟩)
        (fun c _ d => le_trans (band1CumLoadStep_mono_step M_dir n d.1 (c.band1Band d) (Nat.succ_le_of_lt hj))
          (band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize d (c.band1Band d)))
        (fun c _ d => band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n j) d.1 (c.band1Band d))
        hΔBoth
        (fun u hu _ => hStk.hB3Pt j hj ω hjI u hu)
        hOpenB3 hOpenWt3 hOpenC2 hOpenWt2
        (egloBTrip_le_64_egloRScale M_dir hn3 hRB2Pos hm idx.1.1 idx.2.1.1 idx.2.2.1)
        (fun v hv => hStk.hStkS3 j hj ω hjI idx.1.1 idx.2.1.1 idx.1.2 idx.2.1.2 hLive.1 hEx2 v (Finset.mem_inter.mp hv).1)
        (fun w hw => hStk.hStkS2 j hj ω hjI idx.1.1 idx.2.2.1 idx.1.2 (liveMicroCellIdx_cell_mem idx.2.2) hLive.2 hEx3 w (Finset.mem_inter.mp hw).1)
        (fun v hv => by
          have hO := hOsc3N idx.1.1 idx.2.1.1 idx.2.2.1 v hv
          linarith only [hO, show (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) =
            (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) * (n : ℝ) ^ 2 * Real.log (n : ℝ) by ring])
        hOsc2
      have hεSqJ : ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        refine le_trans ?_ hEpsSqLe1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
          (sq_nonneg _)
      have hε1J : (Fintype.card (Band1StateSig p.R0) : ℝ) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        refine le_trans ?_ hEps1Le1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
          (Nat.cast_nonneg _)
      have hqPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
      have hqDenPos : 0 < qDen idx (j + 1) := mul_pos (hqPos _ _) (hqPos _ _)
      have hQRat4 : qDen idx j / qDen idx (j + 1) ≤ 4 := le_trans hQDenRatio3 (by norm_num)
      have hPlacedNorm : (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1,
            (band3CollinearPairs RB2 v
              (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1)
              (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.2.1.1) : ℝ)) / qDen idx (j + 1) ≤
          61440008 * egloSScale n m := by
        have hC := eglo_placedTripCard_le_of_hStkS3 hn3 hRB2Pos hm hj.le st idx.1.1 idx.2.1.1 idx.2.2.1 hε1J hOpenB3
          (fun v hv => hStk.hStkS3 j hj ω hjI idx.1.1 idx.2.1.1 idx.1.2 idx.2.1.2 hLive.1 hEx2 v (Finset.mem_inter.mp hv).1)
        calc _ ≤ (15360002 * egloSScale n m * qDen idx j) / qDen idx (j + 1) := div_le_div_of_nonneg_right hC hqDenPos.le
          _ = (qDen idx j / qDen idx (j + 1)) * (15360002 * egloSScale n m) := by field_simp [hqDenPos.ne'] <;> ring
          _ ≤ 4 * (15360002 * egloSScale n m) :=
              mul_le_mul_of_nonneg_right hQRat4 (by have := egloSScale_pos (by omega : 2 ≤ n) m; positivity)
          _ = 61440008 * egloSScale n m := by ring
      have hAllPlacedNorm : (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1,
            (band3CollinearPairs RB2 v st.placed
              (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.2.1.1) : ℝ)) / qDen idx (j + 1) ≤
          61440008 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * egloSScale n m := by
        have hC := eglo_allPlacedTripCard_le_of_hStkS3 hn3 hRB2Pos hm hj.le st idx.2.1.1 idx.2.2.1 hε1J hOpenB3
          (fun v hv c₁ hc₁ => hStk.hStkS3 j hj ω hjI c₁ idx.2.1.1 hc₁ idx.2.1.2 hLive.1 hEx2 v (Finset.mem_inter.mp hv).1)
        calc _ ≤ (15360002 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * egloSScale n m * qDen idx j) / qDen idx (j + 1) :=
              div_le_div_of_nonneg_right hC hqDenPos.le
          _ = (qDen idx j / qDen idx (j + 1)) * (15360002 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * egloSScale n m) := by
              field_simp [hqDenPos.ne'] <;> ring
          _ ≤ 4 * (15360002 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * egloSScale n m) :=
              mul_le_mul_of_nonneg_right hQRat4 (by have := egloSScale_pos (by omega : 2 ≤ n) m; positivity)
          _ = 61440008 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * egloSScale n m := by ring
      have hPickOpen := eglo_pickC1_mul_openTripCard_div_le hn3 hRB2Pos hj hcBetaPos A_stk rStop hStk ω hjI
        idx.1.1 idx.2.1.1 idx.2.1.2 idx.2.2.1 hLive.1 hEx2 hArea2 hOpenLo (hBetaLo j hj idx.1.1) hεSqJ hOpenB3 hQRat4
      have hLhsEq :
          (∑ σ : Fin 2 × PaperBand1DirIdx p.R0 → Bool,
            |((1 / qDen idx (j + 1)) *
                μ.condExp ℱ j (fun ω' =>
                  X idx σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
                  X idx σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩)) ω +
              (1 / qDen idx (j + 1) - 1 / qDen idx j) * X idx σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩)) -
              (metzlerOp (rRate idx j) (fun τ => if ht : j ≤ N then X idx τ ⟨j, Nat.lt_succ_of_le ht⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le ht⟩) / qDen idx j else 0) σ -
               (if ht : j ≤ N then X idx σ ⟨j, Nat.lt_succ_of_le ht⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le ht⟩) / qDen idx j else 0))|) =
          (∑ σ : Fin 2 × PaperBand1DirIdx p.R0 → Bool,
            |((1 / qDen idx (j + 1)) *
                μ.condExp ℱ j (fun ω' =>
                  (egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
                   egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
                     (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d))) -
                  (egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
                   egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                     (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)))) ω +
              (1 / qDen idx (j + 1) - 1 / qDen idx j) *
                (egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
                 egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                   (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)))) -
              (metzlerOp (rRate idx j) (fun τ =>
                (egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 τ -
                 egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                   (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 (fun d => τ (0, d)) (fun d => τ (1, d))) / qDen idx j) σ -
               (egloSOpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) (ω ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 σ -
                egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                  (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1 idx.2.1.1 idx.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d))) / qDen idx j)|) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hjN : j ≤ N := hj.le
        simp only [hjN, ↓reduceDIte]; dsimp only [X]; rfl
      dsimp only at hDriftStep ⊢
      rw [hLhsEq]
      refine le_trans hDriftStep (le_trans ?_ (hDriftS j hj.le))
      have hMono1 := mul_le_mul_of_nonneg_right hPlacedNorm
        (show 0 ≤ card2 * (2 * (egloRSHslMax p.C0 p.eta1 n * egloRSPthinMax p.C0 p.eta1 n) +
            2 * (((2 * Fintype.card (PaperBand1DirIdx p.R0) + 2 : ℕ) : ℝ) ^ 3) *
              ((((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) * ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
                ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / ((1 - certGloCoreRelTol) * c_cell)) *
                  ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) +
               (2 + (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) + (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) /
                 (((1 - certGloCoreRelTol) * c_cell) * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) +
               4 * (certBand1RateConst / (n : ℝ) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) ^ 2)) +
          certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (2 * egloRSDeltaMax p.C0 p.eta1 n) ^ 2 +
          8 * egloRSDeltaMax p.C0 p.eta1 n * (D_r * (certBand1RateConst / (n : ℝ))) by
            unfold egloRSHslMax egloRSPthinMax egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip
            have := certBand1RateConst_pos.le; positivity)
      have hMono2 : (card2 / qDen idx (j + 1)) *
            (((if idx.1.1 ∈ spec.A_cur j then
                spec.pCell j idx.1.1 / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1).card : ℝ) else 0) *
              (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1,
                (band3CollinearPairs RB2 v
                  (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1)
                  (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.2.1.1) : ℝ))) *
              (2 * D_r * (certBand1RateConst / (n : ℝ)) + 2 * egloRSPthinMax p.C0 p.eta1 n) +
             (((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) * ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
              ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / ((1 - certGloCoreRelTol) * c_cell)) *
                ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) *
              (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1,
                (band3CollinearPairs RB2 v st.placed
                  (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.2.1.1) : ℝ))) ≤
          card2 * (((1024 * (160000 : ℝ) / c_beta) * (egloSScale n m / (n : ℝ))) *
              (2 * D_r * (certBand1RateConst / (n : ℝ)) + 2 * egloRSPthinMax p.C0 p.eta1 n) +
            (((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) * ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
             ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / ((1 - certGloCoreRelTol) * c_cell)) *
               ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) *
              (61440008 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * egloSScale n m)) := by
        have hEq : (card2 / qDen idx (j + 1)) *
            (((if idx.1.1 ∈ spec.A_cur j then
                spec.pCell j idx.1.1 / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1).card : ℝ) else 0) *
              (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1,
                (band3CollinearPairs RB2 v
                  (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1)
                  (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.2.1.1) : ℝ))) *
              (2 * D_r * (certBand1RateConst / (n : ℝ)) + 2 * egloRSPthinMax p.C0 p.eta1 n) +
             (((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) * ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
              ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / ((1 - certGloCoreRelTol) * c_cell)) *
                ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) *
              (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1,
                (band3CollinearPairs RB2 v st.placed
                  (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.2.1.1) : ℝ))) =
            card2 *
              ((((if idx.1.1 ∈ spec.A_cur j then
                  spec.pCell j idx.1.1 / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1).card : ℝ) else 0) *
                (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1,
                  (band3CollinearPairs RB2 v
                    (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1)
                    (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.2.1.1) : ℝ))) / qDen idx (j + 1)) *
                (2 * D_r * (certBand1RateConst / (n : ℝ)) + 2 * egloRSPthinMax p.C0 p.eta1 n) +
               (((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) * ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
                ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / ((1 - certGloCoreRelTol) * c_cell)) *
                  ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) *
                ((∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.2.2.1,
                  (band3CollinearPairs RB2 v st.placed
                    (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.2.1.1) : ℝ)) / qDen idx (j + 1))) := by
          field_simp [hqDenPos.ne'] <;> ring
        rw [hEq]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by dsimp only [card2]; positivity)
        · exact mul_le_mul_of_nonneg_right hPickOpen
            (by unfold egloRSPthinMax certAlphaDiscDerivMax; have := certBand1RateConst_pos.le; positivity)
        · exact mul_le_mul_of_nonneg_left hAllPlacedNorm (by positivity)
      have hMono3 :
          3 * (C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j) *
            ((Fintype.card (Band1StateSig p.R0) : ℝ) *
                (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) *
                (131 + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) +
             (320000 : ℝ) * (2 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)))) *
            egloSScale n m ≤
          3 * (C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j) *
            ((Fintype.card (Band1StateSig p.R0) : ℝ) *
                (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) *
                (131 + max 1 ((D₀ : ℝ) ^ 2) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) +
             2 * (320000 : ℝ) * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)))) *
            egloSScale n m := by
        have hM1 : (0 : ℝ) ≤ max 1 ((D₀ : ℝ) ^ 2) := le_trans zero_le_one (le_max_left _ _)
        have hOsc0 : 0 ≤ (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) := Real.rpow_nonneg hnPos.le _
        have hIn : (Fintype.card (Band1StateSig p.R0) : ℝ) * (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) *
              (131 + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) +
            (320000 : ℝ) * (2 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) ≤
            (Fintype.card (Band1StateSig p.R0) : ℝ) * (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) *
              (131 + max 1 ((D₀ : ℝ) ^ 2) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) +
            2 * (320000 : ℝ) * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) := by
          have hA := mul_le_mul_of_nonneg_left
            (show 131 + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) ≤
              131 + max 1 ((D₀ : ℝ) ^ 2) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)) by linarith only [hM1])
            (show 0 ≤ (Fintype.card (Band1StateSig p.R0) : ℝ) * (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) by
              have := egloEClock_pos p n j; positivity)
          linarith only [hA, hOsc0]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hIn (by have := egloEClock_pos p n j; positivity))
          (egloSScale_pos (by omega : 2 ≤ n) m).le
      dsimp only [egloRSerrE, egloRSvarB, egloRSstepB, egloRSe1, egloRScCap, c_beta, D_r, card2] at hMono1 hMono2 ⊢
      linarith only [hMono1, hMono2, hMono3])
  -- Show `rS` is IDENTICALLY equal to `hMain`'s `rFail`!
  have hRuleEq : rS = (fun k pref => ∃ r : EgloTripIdx p.R0 M_dir m, isLive r ∧ k.1 ≤ T_exit r ∧
      qDen r k.1 * (egloCS p q n * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m) <
        ∑ σ : Fin 2 × PaperBand1DirIdx p.R0 → Bool, |X r σ k pref|) := by
    funext k pref; apply propext
    refine exists_congr fun idx => and_congr_right fun _ => and_congr_right fun _ => ?_
    have hSumEq : (∑ σ : Fin 2 × PaperBand1DirIdx p.R0 → Bool, |X idx σ k pref|) =
        ∑ σ₂ : Band1StateSig p.R0, ∑ σ₃ : Band1StateSig p.R0,
          |egloSOpen hn p.R0 M_dir RB2 hm (pref (Fin.last k.1)) idx.1.1 idx.2.1.1 idx.2.2.1 σ₂ σ₃ -
           egloTSClean (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k pref idx.1.1 idx.2.1.1 idx.2.2.1 σ₂ σ₃| := by
      rw [← (prod2SigEquiv p.R0).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ₂ _ => Finset.sum_congr rfl fun σ₃ _ => ?_
      dsimp only [X]; rw [egloSOpenWt_eq_egloSOpen]; rfl
    rw [hSumEq]
  rw [hRuleEq]
  refine le_trans hMain ?_
  have hCard := card_egloTripIdx_le p.R0 M_dir m
  have hmSq : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hMLeN) 2
  have hCardN : (Fintype.card (EgloTripIdx p.R0 M_dir m) : ℝ) ≤
      (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) * ((n : ℝ) ^ 2) :=
    le_trans hCard (mul_le_mul_of_nonneg_left hmSq (by positivity))
  unfold egloRSSTailBound
  refine add_le_add ?_ ?_
  · change 2 * (Fintype.card (EgloTripIdx p.R0 M_dir m) : ℝ) *
        (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ) * Real.exp (-R_F) ≤
      (2 * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) *
        (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) * ((n : ℝ) ^ 2) * Real.exp (-R_F)
    have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCardN (by norm_num : (0 : ℝ) ≤ 2))
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool))) (Real.exp_pos (-R_F)).le)
    linarith only [hM, show 2 * (Fintype.card (EgloTripIdx p.R0 M_dir m) : ℝ) *
        (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ) * Real.exp (-R_F) =
        (2 * (Fintype.card (EgloTripIdx p.R0 M_dir m) : ℝ)) *
          ((Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ) * Real.exp (-R_F)) by ring,
      show 2 * ((((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) * ((n : ℝ) ^ 2)) *
          ((Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ) * Real.exp (-R_F)) =
        (2 * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) *
          (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) * ((n : ℝ) ^ 2) * Real.exp (-R_F) by ring]
  · have hNp : (N : ℝ) * p_bad_S ≤ 8 * (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
      dsimp only [p_bad_S]
      have h1 := mul_le_mul_of_nonneg_right hNLe2n (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.exp_pos (-((Real.log (n : ℝ)) ^ 2))).le)
      linarith only [h1, show 2 * (n : ℝ) * (4 * Real.exp (-((Real.log (n : ℝ)) ^ 2))) =
        8 * (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) by ring]
    have hM := mul_le_mul (mul_le_mul_of_nonneg_right hCardN (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool))))
      hNp (by dsimp only [p_bad_S]; positivity) (by positivity)
    linarith only [hM, show ((((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) * ((n : ℝ) ^ 2) *
        (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) * (8 * (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) =
      (8 * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) *
        (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) * ((n : ℝ) ^ 3) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) by ring]


/-! ### 5. Sub-Tail 7 Discharged (`ruleGloEgloSHat`, `χ ≠ 1`) -/

set_option maxHeartbeats 4000000 in
/-- **SUB-TAIL 7 DISCHARGED (`ruleGloEgloSHat`, `χ ≠ 1`)**:
    Complete first-failure tail bound `≤ egloRSSHatTailBound p M_dir D₀ n → 0` on
    `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` at `certScheduleBaseActual`. -/
theorem concretePaperSpecFull_egloSHat_tail_discharged
    {n M_dir D₀ : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir) (hD₀ : 0 < D₀)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    {c_cell C_area C_stk : ℝ} (hcCellPos : 0 < c_cell) (hCarea : 0 ≤ C_area) (hCstk : 0 ≤ C_stk) (A_stk : ℕ)
    (rExtExtra : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))))
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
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
    (hCovQHat : ∀ k pref, ¬ rStop k pref →
      ¬ ruleGloEgloQHat certScheduleBaseActual (by omega : 0 < n) M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ (egloCQ certScheduleBaseActual q n) k pref)
    (hCovRS : ∀ k pref, ¬ rStop k pref →
      ¬ ruleGloEgloRSWithOsc certScheduleBaseActual (by omega : 0 < n) M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀
        (egloCR n) (egloCS certScheduleBaseActual q n) k pref)
    (hStk : EgloRSDepth1StkBound hn3 M_dir (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ C_stk A_stk rStop)
    -- Base calibration inputs (from `exists_N_egloRS_base_calibrations`):
    (hRB2Pos : 1 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
    (hRB2GeR0 : certScheduleBaseActual.R0 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
    (hRB2LeN : Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) ≤ n)
    (hRB2Lo : (n : ℝ) ^ certScheduleBaseActual.eta1 / 2 ≤ ((Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℕ) : ℝ))
    (hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ))
    (hMLe2Pow : (egloMicroGridM certScheduleBaseActual n : ℝ) ≤ 2 * (n : ℝ) ^ (certScheduleBaseActual.eta1 / 3))
    (hMLeN : egloMicroGridM certScheduleBaseActual n ≤ n)
    (hScaleLe4 : egloScaleB n (egloMicroGridM certScheduleBaseActual n) ≤ 4 * ((n : ℝ) ^ 2))
    (hScaleRatio : egloScaleB n (egloMicroGridM certScheduleBaseActual n) ≤
      2 * (((n / egloMicroGridM certScheduleBaseActual n) ^ 2 : ℕ) : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hQSlN : ∀ c : PaperRefinedCell certScheduleBaseActual.R0, paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
        Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
            (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
            certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k c)
    (hActN : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k,
        c_cell * ((n : ℝ) ^ 2) ≤ ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) *
          ∏ d : PaperBand1DirIdx certScheduleBaseActual.R0, band1BetaTotStepGen (gridTreeGet certStageGrid)
            (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d) ∧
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
    (hGeomN : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ {d : ℤ × ℤ}, IsPrimitiveVec d → d ≠ (0, 0) → ∀ v : Fin n × Fin n,
      let lamC : PaperRefinedCell certScheduleBaseActual.R0 → ℝ := fun c =>
        (165000 : ℝ) * lambdaLine (Set.indicator (paperRefinedPoly certScheduleBaseActual.R0 M_dir c) (fun _ => (1 : ℝ)))
          d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
      (∀ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir (certStageOfStep n k), 0 ≤ lamC c) ∧
      (∑ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir (certStageOfStep n k), lamC c ≤ (165000 : ℝ) / (rInfVec d : ℝ)) ∧
      (∀ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir (certStageOfStep n k),
        isBand2SubstCell (by omega : 0 < n) certScheduleBaseActual.R0 M_dir (lineThroughPt d v) c →
        unifiedStagePCell certScheduleBaseActual.R0 M_dir (certStageOfStep n k) c *
          (((lineThroughPt d v ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) /
            ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ)) ≤ lamC c / (n : ℝ)))
    (hAreaN : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0 →
      0 < polyArea certScheduleBaseActual.R0 M_dir c ∧
      |polyArea certScheduleBaseActual.R0 M_dir c * ((n : ℝ) ^ 2) /
          ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) - 1| ≤
        C_area / (n : ℝ) ∧ C_area / (n : ℝ) ≤ 1 / 2)
    (hBetaLo : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)) ≤
        ∏ d : PaperBand1DirIdx certScheduleBaseActual.R0, band1BetaTotStep M_dir n k d.1 (c.band1Band d))
    (hGrazN :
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
    (hEpsSqLe1 : ((Fintype.card (Band1StateSig certScheduleBaseActual.R0) : ℝ) ^ 2) *
      (C_stk * (Real.log (n : ℝ)) ^ A_stk * ((n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 8)))) ≤ 1)
    (hEps1Le1 : (Fintype.card (Band1StateSig certScheduleBaseActual.R0) : ℝ) *
      (C_stk * (Real.log (n : ℝ)) ^ A_stk * ((n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 8)))) ≤ 1)
    (hDel3 : 3 * egloRSDeltaMax certScheduleBaseActual.C0 certScheduleBaseActual.eta1 n ≤ 1)
    (hPthinLe1 : egloRSPthinMax certScheduleBaseActual.C0 certScheduleBaseActual.eta1 n ≤ 1)
    (hB1Sub : 16 * (extMomentOrder n : ℝ) /
      Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤ (n : ℝ))
    (hB2Sub : (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℝ) *
      (16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) +
        (extMomentOrder n : ℝ) / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))))) *
      (9 * certScheduleBaseActual.C0 * certScheduleBaseActual.eta1 * Real.log (n : ℝ)) ≤ (n : ℝ) * Real.log (n : ℝ))
    (hMvSub : ((Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) * (n / M_dir + 2) : ℕ) : ℝ) *
      (certBand1RateConst / (n : ℝ)) ≤ 2 * ((Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * certBand1RateConst))
    (hInvLogQ : 1 / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) +
      ((Real.log (n : ℝ)) ^ 2) / Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤ (n : ℝ))
    (hScaleSumN : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      0 < polyArea certScheduleBaseActual.R0 M_dir c →
      let m := egloMicroGridM certScheduleBaseActual n
      let hm : 0 < m := egloMicroGridM_pos certScheduleBaseActual n
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
      (nonEmptySq.card : ℝ) * egloScaleB n m ≤
        3 * ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (hOsc3N : ∀ (c₁ c₂ : PaperRefinedCell certScheduleBaseActual.R0)
      (B₃ : MicroSubCell certScheduleBaseActual.R0 (egloMicroGridM certScheduleBaseActual n)),
      ∀ v ∈ microSubCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (egloMicroGridM_pos certScheduleBaseActual n) B₃,
        |(band3CollinearPairs (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) v
            (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₁)
            (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₂) : ℝ) -
          egloT3 (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
            (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
            (egloMicroGridM_pos certScheduleBaseActual n) c₁ c₂ B₃| ≤
          (n : ℝ) ^ (-(0.065 : ℝ) * certScheduleBaseActual.eta1) * ((n : ℝ) ^ (2 : ℕ)) * Real.log (n : ℝ))
    -- `S`-specific calibration bounds (from `exists_N_egloRS_S_calibrations`):
    (hRate2 : 2 * (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    (hBdyCal :
      let p := certScheduleBaseActual
      let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
      egloCQ p q n * ((n : ℝ) ^ (-(15 / 100 : ℝ) * p.eta1)) * (48 + 64 * (K_bdy : ℝ)) ≤ 64)
    (hBiasS :
      let p := certScheduleBaseActual
      let N := Nat.floor (certMass * (n : ℝ))
      let m := egloMicroGridM p n
      let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
      let card2 : ℝ := (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
      let R_tot_2 : ℝ := 4 * D_r * certBand1RateConst
      let qDen_min : ℝ := (Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))) ^ 2
      (1 + 2 * R_tot_2) * (card2 * ((N : ℝ) * ((1280010 * ((n : ℝ) ^ 7)) / qDen_min) *
        (4 * Real.exp (-((Real.log (n : ℝ)) ^ 2))))) ≤
        (1 / 4 : ℝ) * egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m)
    (hRatioS :
      let p := certScheduleBaseActual
      let N := Nat.floor (certMass * (n : ℝ))
      let m := egloMicroGridM p n
      let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
      let card2 : ℝ := (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
      let R_tot_2 : ℝ := 4 * D_r * certBand1RateConst
      let B_norm_S : ℝ := egloRSBnormS M_dir n
      let A_step_S : ℝ := egloRSAstepS n
      let lam_S : ℝ := (1 / (4 * (1 + 2 * R_tot_2) * card2)) *
        egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m
      ((n : ℝ) ^ ((20 / 100 : ℝ) * p.eta1)) *
        (2 * (max 1 (N : ℝ) * (B_norm_S * A_step_S) + (2 * B_norm_S) * lam_S / 3)) ≤ lam_S ^ 2)
    (hDriftS : ∀ j ≤ Nat.floor (certMass * (n : ℝ)),
      let p := certScheduleBaseActual
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let m := egloMicroGridM p n
      let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
      let card1D : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
      let card2 : ℝ := (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
      let c_beta : ℝ := (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)
      let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
      let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
      let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
      let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
      let p_col_max : ℝ := ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) *
          ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
        ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / c_qRef_eff) *
          ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))
      let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
      let M_cone : ℝ := (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)
      let R1_max : ℝ := certBand1RateConst / (n : ℝ)
      let H_sl_max : ℝ := egloRSHslMax p.C0 p.eta1 n
      let P_thin_max : ℝ := egloRSPthinMax p.C0 p.eta1 n
      let Δ_max : ℝ := egloRSDeltaMax p.C0 p.eta1 n
      let δ_Y_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j
      let ε_Y_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j
      let osc_T3 : ℝ := (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)
      let osc_W : ℝ := 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))
      let D1 : ℕ := Fintype.card (PaperBand1DirIdx p.R0) + 1
      let D2 : ℕ := 2 * Fintype.card (PaperBand1DirIdx p.R0) + 2
      let pairCap1 : ℝ := 2 / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
      let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
      let errE : ℝ := egloRSerrE p.R0 n
      let varB : ℝ := egloRSvarB p.R0 n
      let e_single : ℝ := H_sl_max * P_thin_max + 2 * ((D1 : ℝ) ^ 3) * pairCap1 +
        (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + Δ_max ^ 2 + 2 * Δ_max * (D_r * R1_max)
      let B0 : ℝ := 64 * egloRScale n m
      let E_u : ℝ := (6 * card1D * e_single + card1D * errE) * B0
      let M_whStep : ℝ := (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m
      let M_whTot : ℝ := (704 * (160000 : ℝ) / c_beta) * egloSScale n m
      let M_F_j : ℝ := egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m
      let M_T2 : ℝ := (48 + 64 * (K_bdy : ℝ)) * ((n : ℝ) ^ 2) * Real.log (n : ℝ)
      let Δ_pick_j : ℝ := ((160000 : ℝ) / ((n : ℝ) ^ 2)) *
        (16 * Δ_max + 2 * (C_area / (n : ℝ)) + (6 / c_beta) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5))
      let ε_ratio : ℝ := 4 * Δ_max + 2 * varB
      let createR_err_j : ℝ := (12 * (160000 : ℝ) / c_beta) * (egloCR n / (n : ℝ)) *
        (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m
      (61440008 * egloSScale n m) *
        (card2 * (2 * (H_sl_max * P_thin_max) + (2 * ((D2 : ℝ) ^ 3)) * pairCap) +
         certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (2 * Δ_max) ^ 2 +
         8 * Δ_max * (D_r * R1_max)) +
      card2 * (((1024 * (160000 : ℝ) / c_beta) * (egloSScale n m / (n : ℝ))) * (2 * D_r * R1_max + 2 * P_thin_max) +
        p_col_max * (61440008 * K_ref * egloSScale n m)) +
      M_whTot * (2 * (card1D * errE) + varB ^ 2) +
      2 * (((320000 : ℝ) / (n : ℝ)) * (E_u + (card1D * errE) * (3 * B0) + varB * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0)) +
           ((160000 : ℝ) / ((n : ℝ) ^ 2)) * (varB * (3 * B0) + (1 + varB) * (E_u + (6 * (D_r * R1_max) + 6 * δ_Y_j) * B0))) +
      createR_err_j +
      (M_whStep * ε_ratio + Δ_pick_j * (12 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + M_T2) * M_F_j) +
      3 * δ_Y_j * (card1D * ε_Y_j * (131 + max 1 ((D₀ : ℝ) ^ 2) + osc_W) + 2 * (320000 : ℝ) * (osc_T3 + osc_W)) * egloSScale n m +
      24 * Δ_max * δ_Y_j * (320000 : ℝ) * (B0 / (n : ℝ)) ≤
        ((1 / 2 : ℝ) * p.c0) * egloCS p q n * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let rSHat := ruleGloEgloSHat p hn M_dir RB2 D₀ (egloCS p q n)
    μ.probOf (fun ω => prefixStop rSHat ω ≤ N ∧ prefixStop rSHat ω ≤ prefixStop rStop ω) ≤
      egloRSSHatTailBound p M_dir D₀ n := by
  intro p hn N RB2 spec μ rSHat
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hC00 : 0 ≤ p.C0 := p.C0_pos.le
  have huMax0 : 0 ≤ p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have hEta0 : 0 ≤ p.eta1 := p.eta1_pos.le
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  have hArea2 : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
      polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ≤ 2 := fun c hc hNE => by
    have h := hAreaN c hc hNE
    linarith only [(abs_le.mp h.2.1).2, h.2.2]
  let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
  let card2 : ℝ := (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)
  let c_beta : ℝ := (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)
  have hcBetaPos : 0 < c_beta := by dsimp only [c_beta]; unfold certEpsDir; positivity
  let R_tot_2 : ℝ := 4 * D_r * certBand1RateConst
  let qSl : ℕ → PaperRefinedCell p.R0 → ℝ := fun t c =>
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t c
  let isLive : EgloTripCharIdx p.R0 M_dir D₀ m → Prop := fun idx => egloSIsLive p.R0 idx.1.2.1.1 idx.1.2.2.1
  let T_exit : EgloTripCharIdx p.R0 M_dir D₀ m → ℕ := fun idx => egloExitS n p.R0 idx.1.2.1.1 idx.1.2.2.1
  let X : EgloTripCharIdx p.R0 M_dir D₀ m → (Fin 2 × PaperBand1DirIdx p.R0 → Bool) →
      (k : Fin (N + 1)) → (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ :=
    fun idx σ k pref =>
      egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (pref (Fin.last k.1))
        idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
      egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k pref
        idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2
  let qDen : EgloTripCharIdx p.R0 M_dir D₀ m → ℕ → ℝ := fun idx t =>
    qSl t idx.1.2.1.1 * qSl t idx.1.2.2.1.cell
  let rRate : EgloTripCharIdx p.R0 M_dir D₀ m → ℕ → (Fin 2 × PaperBand1DirIdx p.R0) → ℝ :=
    fun idx j => prod2Rates M_dir n j idx.1.2.1.1 idx.1.2.2.1.cell
  let qSl_min : ℝ := Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))
  let qDen_min : ℝ := qSl_min ^ 2
  let B_norm_S : ℝ := egloRSBnormS M_dir n
  let A_step_S : ℝ := egloRSAstepS n
  let M_abs_S : ℝ := 1280010 * ((n : ℝ) ^ 7)
  let lam_S : ℝ := (1 / (4 * (1 + 2 * R_tot_2) * card2)) *
    egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m
  let R_F : ℝ := (n : ℝ) ^ ((20 / 100 : ℝ) * p.eta1)
  let p_bad_S : ℝ := 4 * Real.exp (-((Real.log (n : ℝ)) ^ 2))
  have hBnormPos : 0 < B_norm_S := by
    dsimp only [B_norm_S]; unfold egloRSBnormS egloRSBaff egloRSDeltaMax egloRSvarB egloRSerrE egloRSstepB egloRSe1
    unfold certAlphaDiscDerivMax certAlphaDiscStepLip certEpsDir
    have := egloRSBaffConst_pos p.R0 M_dir hC00 hEta0; have := certBand1RateConst_pos
    have := egloRScCap_pos; have := certMaxStageRate_pos_rs
    have := egloRScale_pos (by omega : 2 ≤ n) m; have := egloSScale_pos (by omega : 2 ≤ n) m
    positivity
  have hAstepPos : 0 < A_step_S := by
    dsimp only [A_step_S]; unfold egloRSAstepS egloRSHslMax egloRSPthinMax egloRSDeltaMax egloRSvarB egloRSerrE egloRSstepB egloRSe1
    unfold certAlphaDiscDerivMax certAlphaDiscStepLip certEpsDir
    have := certBand1RateConst_pos; have := egloRScCap_pos; have := certMaxStageRate_pos_rs
    have := egloRScale_pos (by omega : 2 ≤ n) m; have := egloSScale_pos (by omega : 2 ≤ n) m
    positivity
  have hLamPos : 0 < lam_S := by
    dsimp only [lam_S, R_tot_2, card2]
    have := egloCS_pos p q (by omega : 2 ≤ n); have := egloEClock_pos p n 0
    have := egloSScale_pos (by omega : 2 ≤ n) m; have := certBand1RateConst_pos.le
    have : (0 : ℝ) < (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hDel2 : 2 * egloRSDeltaMax p.C0 p.eta1 n ≤ 1 := by
    have hD0 : 0 ≤ egloRSDeltaMax p.C0 p.eta1 n := by unfold egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
    linarith only [hDel3, hD0]
  have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have h2 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith only [h1, h2, hnPos]
  have hMain := concretePaperSpecFull_prodMetzler_truncated_firstFailure_tail_var (M_dir := M_dir) (RB2 := RB2)
    p hn3 rStop isLive T_exit X qDen rRate
    (c_bar := egloCS p q n) (Scale := egloSScale n m) (c_drift := (1 / 2 : ℝ) * p.c0) (R_tot := R_tot_2)
    (qDen_min := qDen_min) (B_norm := B_norm_S) (A_step := A_step_S) (M_abs := M_abs_S)
    (lam := lam_S) (R_F := R_F) (p_bad := p_bad_S)
    (egloCS_pos p q (by omega : 2 ≤ n)) (egloSScale_pos (by omega : 2 ≤ n) m)
    (by have := p.c0_pos; positivity) (by have := p.c0_pos; linarith only [this])
    (fun idx t => mul_pos (Real.exp_pos _) (Real.exp_pos _))
    (by dsimp only [qDen_min, qSl_min]; positivity) hBnormPos hAstepPos
    (by dsimp only [M_abs_S]; positivity) hLamPos (by dsimp only [p_bad_S]; positivity)
    hRatioS
    -- `hQDenLo`:
    (fun idx hLive j hj hjEx => by
      have h2 := hQSlN idx.1.2.1.1 hLive.1 (j + 1) (Nat.succ_le_of_lt hj) (le_trans hjEx (min_le_left _ _))
      have h3 := hQSlN idx.1.2.2.1.cell hLive.2 (j + 1) (Nat.succ_le_of_lt hj) (le_trans hjEx (min_le_right _ _))
      have hq0 : 0 ≤ qSl_min := (Real.exp_pos _).le
      calc qDen_min = qSl_min * qSl_min := by dsimp only [qDen_min]; ring
        _ ≤ qDen idx (j + 1) := mul_le_mul h2 h3 hq0 (Real.exp_pos _).le)
    -- `hRates`:
    (fun idx _ j hj => (prod2Rates_bounds hn hM hDiv80k hMSize hnSize hRate2 idx.1.2.1.1 idx.1.2.2.1.cell).1 j hj)
    -- `hRateSum`:
    (fun idx _ => (prod2Rates_bounds hn hM hDiv80k hMSize hnSize hRate2 idx.1.2.1.1 idx.1.2.2.1.cell).2)
    -- `hInitAndMart`:
    (fun idx _ ω hProb => by
      have hInit0 : ω 0 = initFullState n (PaperBand1LineIdx n p.R0) := by
        by_contra hNe
        have h0 : μ.prob ω = 0 := by
          change (if ω 0 = initFullState n (PaperBand1LineIdx n p.R0) then (1 : ℝ) else 0) * _ = 0
          simp only [hNe, ↓reduceIte, zero_mul]
        linarith only [hProb, h0]
      have hZero : (∑ σ : Fin 2 × PaperBand1DirIdx p.R0 → Bool, |X idx σ 0 (pathPrefix ω 0) / qDen idx 0|) = 0 := by
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hX0 : X idx σ 0 (pathPrefix ω 0) = 0 := by
          dsimp only [X]
          have hSt0 : pathPrefix ω 0 (Fin.last 0) = initFullState n (PaperBand1LineIdx n p.R0) := by
            unfold pathPrefix; simpa using hInit0
          have hSig : σ = prod2SigEquiv p.R0 (fun d => σ (0, d), fun d => σ (1, d)) := by
            funext ⟨i, d⟩; fin_cases i <;> rfl
          have hPref0 : pathPrefix ω 0 0 = initFullState n (PaperBand1LineIdx n p.R0) := by
            unfold pathPrefix; simpa using hInit0
          have hS0Eq : egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (pathPrefix ω 0 (Fin.last 0))
                idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ =
              egloSHat hn p.R0 M_dir RB2 D₀ hm (pathPrefix ω 0 0) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2 := by
            rw [hSt0, hPref0]
            conv_lhs => rw [hSig]
            exact egloSOpenWt_eq_egloSHat hn p.R0 M_dir RB2 D₀ hm _ idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 _ _ idx.2.1 idx.2.2
          change egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (pathPrefix ω 0 (Fin.last 0))
              idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
            egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 0 (pathPrefix ω 0)
              idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2 = 0
          rw [hS0Eq]
          exact egloSHat_sub_egloTSHat_init_eq_zero hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1
            (pathPrefix ω 0) hPref0 idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2
        rw [hX0, zero_div, abs_zero]
      rw [hZero, zero_add]
      have hRtot0 : 0 ≤ R_tot_2 := by dsimp only [R_tot_2]; have := certBand1RateConst_pos.le; positivity
      have hC2Pos : 0 < card2 := by dsimp only [card2]; exact Nat.cast_pos.mpr Fintype.card_pos
      have hLamTerm : (1 + 2 * R_tot_2) * (card2 * lam_S) =
          (1 / 4 : ℝ) * egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m := by
        dsimp only [lam_S]
        have hDen : (1 + 2 * R_tot_2) ≠ 0 := by linarith only [hRtot0]
        field_simp [hDen, hC2Pos.ne'] <;> ring
      have hSplit : (1 + 2 * R_tot_2) * (card2 * (lam_S + (N : ℝ) * (M_abs_S / qDen_min) * p_bad_S)) =
          (1 + 2 * R_tot_2) * (card2 * lam_S) +
          (1 + 2 * R_tot_2) * (card2 * ((N : ℝ) * (M_abs_S / qDen_min) * p_bad_S)) := by ring
      rw [hSplit, hLamTerm]
      have hBiasS' : (1 + 2 * R_tot_2) * (card2 * ((N : ℝ) * (M_abs_S / qDen_min) * p_bad_S)) ≤
          (1 / 4 : ℝ) * egloCS p q n * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloSScale n m := hBiasS
      linarith only [hBiasS'])
    -- `hRawAbs`:
    (fun idx _ σ j hj ω => by
      have hS1 := abs_egloSOpenWt_le hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2)
        (egloCharWeight_abs_le_one D₀ idx.2.1 idx.2.2)
        (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1))) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ
      have hS0 := abs_egloSOpenWt_le hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2)
        (egloCharWeight_abs_le_one D₀ idx.2.1 idx.2.2)
        (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j)) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ
      have hT1 := abs_egloTSHat_le hn3 p.R0 M_dir RB2 D₀ hm hC00 huMax0 hEta0 (by norm_num : (0 : ℝ) ≤ 320000)
        ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
        (unifiedStepCellDensity_le hn (Nat.succ_le_of_lt hj) idx.1.1.1) (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2
      have hT0 := abs_egloTSHat_le hn3 p.R0 M_dir RB2 D₀ hm hC00 huMax0 hEta0 (by norm_num : (0 : ℝ) ≤ 320000)
        ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
        (unifiedStepCellDensity_le hn hj.le idx.1.1.1) (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2
      have hN6 : 0 ≤ (n : ℝ) ^ 6 := by positivity
      have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h67 : (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 7 := by
        calc (n : ℝ) ^ 6 = (n : ℝ) ^ 6 * 1 := (mul_one _).symm
          _ ≤ (n : ℝ) ^ 6 * (n : ℝ) := mul_le_mul_of_nonneg_left hnGe1 hN6
          _ = (n : ℝ) ^ 7 := (pow_succ _ 6).symm
      have hN67 : (N : ℝ) * ((n : ℝ) ^ 6) ≤ 2 * ((n : ℝ) ^ 7) := by
        calc (N : ℝ) * ((n : ℝ) ^ 6) ≤ (2 * (n : ℝ)) * ((n : ℝ) ^ 6) := mul_le_mul_of_nonneg_right hNLe2n hN6
          _ = 2 * ((n : ℝ) ^ 7) := by ring
      have hA : |egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2)
            (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1))) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
          egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
            (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
            (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2| ≤
          (n : ℝ) ^ 6 + ((N : ℝ) + 2 * (320000 : ℝ)) * (n : ℝ) ^ 6 :=
        le_trans (abs_sub _ _) (add_le_add hS1 hT1)
      have hB : |egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2)
            (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j)) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
          egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
            (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
            (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2| ≤
          (n : ℝ) ^ 6 + ((N : ℝ) + 2 * (320000 : ℝ)) * (n : ℝ) ^ 6 :=
        le_trans (abs_sub _ _) (add_le_add hS0 hT0)
      have hTot : |X idx σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) -
          X idx σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩)| ≤
          ((n : ℝ) ^ 6 + ((N : ℝ) + 2 * (320000 : ℝ)) * (n : ℝ) ^ 6) +
          ((n : ℝ) ^ 6 + ((N : ℝ) + 2 * (320000 : ℝ)) * (n : ℝ) ^ 6) :=
        le_trans (abs_sub _ _) (add_le_add hA hB)
      refine le_trans hTot ?_
      dsimp only [M_abs_S]
      linarith only [hN6, h67, hN67,
        show ((N : ℝ) + 2 * (320000 : ℝ)) * (n : ℝ) ^ 6 = (N : ℝ) * (n : ℝ) ^ 6 + 640000 * (n : ℝ) ^ 6 by ring])
    -- `hCondBad`:
    (fun idx hLive σ j hj ω hjCut => by
      refine condExp_le_of_pos_fiber μ ℱ j _ p_bad_S (by dsimp only [p_bad_S]; positivity) ω fun ω₀ hHist hProb => ?_
      have hjCut0 : j < prefixStop (ruleOrCut rStop (T_exit idx)) ω₀ :=
        lt_prefixStop_of_hist_eq hj.le (ruleOrCut rStop (T_exit idx)) hHist hjCut
      rcases (lt_prefixStop_ruleOrCut_iff rStop (T_exit idx) ω₀ hj.le).mp hjCut0 with ⟨hjI, hjEx⟩
      have hEx2 : j ≤ paperRefinedCellExitTick n p.R0 idx.1.2.1.1 := le_trans hjEx.le (min_le_left _ _)
      have hEx3 : j ≤ paperRefinedCellExitTick n p.R0 idx.1.2.2.1.cell := le_trans hjEx.le (min_le_right _ _)
      have hG := egloRS_state_good_of_lt_stop hn3 hM hDiv80k hMSize q hcCellPos hCstk A_stk
        rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk hRB2Pos hRB2GeR0 hRB2LeN hLogGe2 hnSize
        hQSlN hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN hδYLeLog hEps1Le1 hDel3 hPthinLe1
        hB1Sub hB2Sub hMvSub hInvLogQ hScaleSumN j hj ω₀ hjI hProb
      rcases hG with ⟨hNotAb, _, hNonempty, _, _, _, _, _, _, _, hCellAffBad⟩
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hNotStop : ¬ rStop jF (pathPrefix ω₀ jF) := fun hF => by
        have hLe : prefixStop rStop ω₀ ≤ j := (firstFailure_le_iff _ jF).mpr ⟨jF, le_rfl, hF⟩; omega
      have hNotQ := hCovQ jF (pathPrefix ω₀ jF) hNotStop
      have hBdy := eglo_hBdySmall_of_bound q hn3 hj.le hLogGe2 hMLe2Pow hMLeN hRB2Lo hBdyCal
      set st := ω₀ ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hPtJ : pathPrefix ω₀ jF (Fin.last j) = st := by unfold pathPrefix; congr 1
      let P_bad : FullProcessState n (PaperBand1LineIdx n p.R0) → Prop := fun s' =>
        B_norm_S < |(1 / qDen idx (j + 1)) *
          (X idx σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix (stepExtPath ω₀ j s') ⟨j + 1, Nat.succ_lt_succ hj⟩) -
           X idx σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω₀ ⟨j, Nat.lt_succ_of_lt hj⟩))|
      rw [condExp_congr_fiber μ ℱ j ω₀ (g := badIndicator (fun ω' => P_bad (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)))
        (fun ω' hH' => by
          unfold badIndicator
          refine if_congr ?_ rfl rfl
          have hP1 := pathPrefix_stepExtPath_eq_of_hist_eq hj hH'
          have hP0 := pathPrefix_eq_of_hist_eq hj.le hH'
          dsimp only [P_bad]
          rw [hP1, hP0])]
      have hStep2 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.1.2.1.1
      have hStep3 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.1.2.2.1.cell
      have hVar2 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.1.2.1.1).2 (fun d => σ (0, d))
      have hVar3 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.1.2.2.1.cell).2 (fun d => σ (1, d))
      have hcQ1 : egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT := hTolCalN j hj
        have hB : (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) ≤ 1 :=
          pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hB0 : 0 ≤ (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) := by
          unfold certEpsDir; positivity
        have hTol1 : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        have hTol0 : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_nonneg
        have hQNN : 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_nonneg (egloCQ_pos p q (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le _)
        nlinarith only [hT, hB, hB0, hTol1, hTol0, hQNN]
      have hOpenWt3 : egloT3 hn p.R0 M_dir RB2 hm idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 *
          ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1).card : ℝ) ≤
          2 * (64 * egloRScale n m) * qSl j idx.1.2.2.1.cell := by
        have h := eglo_openWt3_le_of_not_egloQ p hn3 M_dir RB2 hRB2Pos jF (pathPrefix ω₀ jF) hNotQ hcQ1 idx.1.1.1 idx.1.2.1.1 idx.1.2.2 hEx3
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hOpenWt2 : (∑ ij : Fin m × Fin m,
          egloT2 hn p.R0 M_dir RB2 hm idx.1.1.1 ⟨idx.1.2.1.1, ij.1, ij.2⟩ idx.1.2.2.1 *
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨idx.1.2.1.1, ij.1, ij.2⟩).card : ℝ)) ≤
          2 * (64 * egloRScale n m) * qSl j idx.1.2.1.1 := by
        have h := eglo_openWt2_le_of_not_egloQ p hn3 hM hRB2Pos (egloCQ_pos p q (by omega)).le hScaleRatio
          jF (pathPrefix ω₀ jF) hNotQ hBdy idx.1.1.1 idx.1.2.1.1 idx.1.2.1.2 hLive.1 hEx2 idx.1.2.2.1
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hεSqJ : ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        refine le_trans ?_ hEpsSqLe1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
          (sq_nonneg _)
      have hε1J : (Fintype.card (Band1StateSig p.R0) : ℝ) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        refine le_trans ?_ hEps1Le1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
          (Nat.cast_nonneg _)
      have hWhB := eglo_whRhoHat_cur_and_step_le hn3 hM q rStop hCovCore hCovQHat hRB2Pos hRB2Lo hLogGe2
        hMLe2Pow hMLeN hScaleRatio hArea2 hBetaLo hBdyCal hj ω₀ hjI idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 idx.2.1 idx.2.2
      have hBadBound := condExp_badIndicator_of_cellAff_le2 (M_dir := M_dir) (RB2 := RB2) hn hj p.C0 p.uMax p.eta1
        ω₀ hProb hNotAb hNonempty idx.1.2.1.1 idx.1.2.2.1.cell
        (B_aff := egloRSBaff p.R0 M_dir p.C0 p.eta1 n) (p_cell := 2 * Real.exp (-((Real.log (n : ℝ)) ^ 2)))
        P_bad
        (fun s hPickO hAff2 hAff3 => by
          dsimp only [P_bad]; push Not
          set st' := stepFromCoins spec.linePts st s.1 s.2.1 s.2.2
          set ω_ext := stepExtPath ω₀ j st'
          have hExtJ1 : ω_ext ⟨j + 1, Nat.succ_lt_succ hj⟩ = st' := by
            dsimp only [ω_ext]; unfold stepExtPath; simp
          have hExtJ : ω_ext ⟨j, Nat.lt_succ_of_le hj.le⟩ = st := by
            dsimp only [ω_ext]; unfold stepExtPath
            have hNe : ¬ (j = j + 1) := by omega
            simp only [hNe, ↓reduceIte]; rfl
          have hSubO : st'.openSet ⊆ st.openSet := stepFromCoins_openSet_subset _ _ _ _ _
          have hPfxLe := pathPrefix_stepExtPath_at_j hj ω₀ st'
          have hWhExt := egloWhRhoHat_stepExtPath_eq hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 hj ω₀ st'
            idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 idx.2.1 idx.2.2
          have hTS := egloTSHat_norm_step_diff_le hn3 hm hj hC00 huMax0 hEta0 idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
            ω_ext (by rw [hExtJ1, hExtJ]; exact hSubO)
            (W_cap := 64 * egloRScale n m) (B_aff := egloRSBaff p.R0 M_dir p.C0 p.eta1 n)
            (T_max := 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) (Δ_max := egloRSDeltaMax p.C0 p.eta1 n)
            (varB := egloRSvarB p.R0 n)
            (M_whTot := (704 * (160000 : ℝ) / c_beta) * egloSScale n m)
            (M_whStep := (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m)
            (ρ_next_max := 320000) (u_max := 160000)
            (by positivity) hDel2 (by norm_num) (by norm_num) idx.2.1 idx.2.2
            (by rw [hPfxLe]; exact hWhB.2)
            (by rw [hWhExt, hPfxLe]; exact hWhB.1)
            (unifiedStepCellDensity_le hn (Nat.succ_le_of_lt hj) idx.1.1.1)
            (stage_cell_velocity_le (certStageOfStep n j) idx.1.1.1)
            (by rw [hExtJ1, hExtJ]; exact hAff2)
            (by rw [hExtJ1, hExtJ]; exact hAff3)
            (egloBTrip_le_64_egloRScale M_dir hn3 hRB2Pos hm idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1)
            (by rw [hExtJ]; exact hOpenWt3)
            (by rw [hExtJ]; exact hOpenWt2)
            (egloT3_le_24_sq_log hn3 hRB2Pos hm idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1)
            (fun ij => egloT2_le_24_sq_log hn3 hRB2Pos hm idx.1.1.1 ⟨idx.1.2.1.1, ij.1, ij.2⟩ idx.1.2.2.1)
            (fun c hc => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc
              rcases hc with rfl | rfl
              · exact hStep2.1
              · exact hStep3.1)
            (fun d => σ (0, d)) (fun d => σ (1, d)) hVar2 hVar3
          rw [hPfxLe] at hTS
          have hqPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
          have hSOpen := egloSOpenWt_step_diff_le_of_affected hn hm (egloCharWeight D₀ idx.2.1 idx.2.2)
            (egloCharWeight_abs_le_one D₀ idx.2.1 idx.2.2)
            st st' s.1 hSubO rfl hPickO idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
            (M_create := 52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.1.2.1.1 * qSl j idx.1.2.2.1.cell)
            (M_v := 7680001 * ((n : ℝ) * Real.log (n : ℝ)) * qSl j idx.1.2.1.1)
            (M_w := 7680028 * ((n : ℝ) * Real.log (n : ℝ)) * qSl j idx.1.2.2.1.cell)
            (by have := (hqPos j idx.1.2.1.1).le; have := (hqPos j idx.1.2.2.1.cell).le; positivity)
            (by have := (hqPos j idx.1.2.1.1).le; positivity)
            (by have := (hqPos j idx.1.2.2.1.cell).le; positivity)
            (fun _ => by
              rw [band3CollinearPairs_symm]
              exact eglo_Mw_R_le_of_hStk2 hn3 hRB2Pos hm st idx.1.2.1.1 idx.1.2.2.1 s.1 hScaleLe4 (le_trans hεSqJ (by norm_num))
                (hStk.hStk2 j hj ω₀ hjI idx.1.2.1.1 idx.1.2.2.1 idx.1.2.1.2 (liveMicroCellIdx_cell_mem idx.1.2.2) hLive.1 hLive.2 hEx2 hEx3 s.1 hPickO))
            (fun v hv => eglo_Mv_S_le_of_hStkS3 hn3 hRB2Pos hj.le st idx.1.1.1 idx.1.2.1.1 v hε1J
              (hStk.hStkS3 j hj ω₀ hjI idx.1.1.1 idx.1.2.1.1 idx.1.1.2 idx.1.2.1.2 hLive.1 hEx2 v (Finset.mem_inter.mp hv).1))
            (fun w hw => eglo_Mw_S_le_of_hStkS2 hn3 hRB2Pos hm hj.le st idx.1.1.1 idx.1.2.2.1 w hScaleLe4 hε1J
              (hStk.hStkS2 j hj ω₀ hjI idx.1.1.1 idx.1.2.2.1 idx.1.1.2 (liveMicroCellIdx_cell_mem idx.1.2.2) hLive.2 hEx3 w (Finset.mem_inter.mp hw).1))
            σ
          have hqDenPos : 0 < qDen idx (j + 1) := mul_pos (hqPos _ _) (hqPos _ _)
          have hSOpenNorm : |(1 / qDen idx (j + 1)) *
              (egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st' idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
               egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ)| ≤
              208 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) +
              30720058 * (n : ℝ) * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n := by
            rw [abs_mul, abs_of_pos (one_div_pos.mpr hqDenPos)]
            refine le_trans (mul_le_mul_of_nonneg_left hSOpen (one_div_nonneg.mpr hqDenPos.le)) ?_
            have hAC : (1 / qDen idx (j + 1)) * (52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.1.2.1.1 * qSl j idx.1.2.2.1.cell) ≤
                208 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
              have hEq : (1 / qDen idx (j + 1)) * (52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl j idx.1.2.1.1 * qSl j idx.1.2.2.1.cell) =
                  52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) *
                    ((qSl j idx.1.2.1.1 / qSl (j + 1) idx.1.2.1.1) * (qSl j idx.1.2.2.1.cell / qSl (j + 1) idx.1.2.2.1.cell)) := by
                dsimp only [qDen]; field_simp [(hqPos _ _).ne'] <;> ring
              rw [hEq]
              have hR23 : (qSl j idx.1.2.1.1 / qSl (j + 1) idx.1.2.1.1) * (qSl j idx.1.2.2.1.cell / qSl (j + 1) idx.1.2.2.1.cell) ≤ 4 := by
                calc _ ≤ 2 * 2 := mul_le_mul hStep2.2 hStep3.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (by norm_num)
                  _ = 4 := by norm_num
              have hM := mul_le_mul_of_nonneg_left hR23 (by positivity : (0 : ℝ) ≤ 52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))
              linarith only [hM]
            have hAV : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.2.2.1.cell)).card : ℝ) *
                (7680001 * ((n : ℝ) * Real.log (n : ℝ)) * qSl j idx.1.2.1.1)) ≤
                15360002 * (n : ℝ) * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n := by
              have hEq : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.2.2.1.cell)).card : ℝ) *
                  (7680001 * ((n : ℝ) * Real.log (n : ℝ)) * qSl j idx.1.2.1.1)) =
                  7680001 * ((n : ℝ) * Real.log (n : ℝ)) *
                    ((((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.2.2.1.cell)).card : ℝ) / qSl (j + 1) idx.1.2.2.1.cell) *
                     (qSl j idx.1.2.1.1 / qSl (j + 1) idx.1.2.1.1)) := by
                dsimp only [qDen]; field_simp [(hqPos _ _).ne'] <;> ring
              rw [hEq]
              have hM := mul_le_mul_of_nonneg_left
                (mul_le_mul hAff3 hStep2.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (egloRSBaff_pos p.R0 M_dir hC00 hEta0 hn3).le)
                (by positivity : (0 : ℝ) ≤ 7680001 * ((n : ℝ) * Real.log (n : ℝ)))
              linarith only [hM]
            have hAW : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1)).card : ℝ) *
                (7680028 * ((n : ℝ) * Real.log (n : ℝ)) * qSl j idx.1.2.2.1.cell)) ≤
                15360056 * (n : ℝ) * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n := by
              have hEq : (1 / qDen idx (j + 1)) * (((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1)).card : ℝ) *
                  (7680028 * ((n : ℝ) * Real.log (n : ℝ)) * qSl j idx.1.2.2.1.cell)) =
                  7680028 * ((n : ℝ) * Real.log (n : ℝ)) *
                    ((((cellAffectedSet st st' (paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1)).card : ℝ) / qSl (j + 1) idx.1.2.1.1) *
                     (qSl j idx.1.2.2.1.cell / qSl (j + 1) idx.1.2.2.1.cell)) := by
                dsimp only [qDen]; field_simp [(hqPos _ _).ne'] <;> ring
              rw [hEq]
              have hM := mul_le_mul_of_nonneg_left
                (mul_le_mul hAff2 hStep3.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (egloRSBaff_pos p.R0 M_dir hC00 hEta0 hn3).le)
                (by positivity : (0 : ℝ) ≤ 7680028 * ((n : ℝ) * Real.log (n : ℝ)))
              linarith only [hM]
            rw [mul_add, mul_add]; linarith only [hAC, hAV, hAW]
          have hPfx1 : pathPrefix ω_ext ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) = st' := by
            unfold pathPrefix; exact hExtJ1
          have hPfx0 : pathPrefix ω₀ ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j) = st := by
            unfold pathPrefix; rfl
          have hSplit : (1 / qDen idx (j + 1)) *
              (X idx σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω_ext ⟨j + 1, Nat.succ_lt_succ hj⟩) -
               X idx σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω₀ ⟨j, Nat.lt_succ_of_lt hj⟩)) =
              (1 / qDen idx (j + 1)) *
                (egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st' idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
                 egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ) -
              (1 / qDen idx (j + 1)) *
                (egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
                    (pathPrefix ω_ext ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2 -
                 egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                    (pathPrefix ω₀ ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2) := by
            dsimp only [X]; rw [hPfx1, hPfx0]; ring
          rw [hSplit]
          have hTri := abs_sub
            ((1 / qDen idx (j + 1)) * (egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st' idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
              egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ))
            ((1 / qDen idx (j + 1)) * (egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
                (pathPrefix ω_ext ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2 -
              egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                (pathPrefix ω₀ ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2))
          have hTSAffEq : (320000 / (n : ℝ)) * (2 * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n) =
              15360000 * (n : ℝ) * Real.log (n : ℝ) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n := by
            field_simp [hnPos.ne'] <;> ring
          dsimp only [B_norm_S, qDen, qSl, c_beta] at hTri hSOpenNorm hTS ⊢
          unfold egloRSBnormS
          linarith only [hTri, hSOpenNorm, hTS, hTSAffEq,
            show (320000 / (n : ℝ)) * (2 * (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n +
                (32 * egloRSDeltaMax p.C0 p.eta1 n + 8 * egloRSvarB p.R0 n) * (64 * egloRScale n m)) =
              (320000 / (n : ℝ)) * (2 * (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) * egloRSBaff p.R0 M_dir p.C0 p.eta1 n) +
              (320000 / (n : ℝ)) * ((32 * egloRSDeltaMax p.C0 p.eta1 n + 8 * egloRSvarB p.R0 n) * (64 * egloRScale n m)) by ring])
        (hCellAffBad idx.1.2.1.1 idx.1.2.1.2 hLive.1 hEx2)
        (hCellAffBad idx.1.2.2.1.cell (liveMicroCellIdx_cell_mem idx.1.2.2) hLive.2 hEx3)
      dsimp only [p_bad_S]; linarith only [hBadBound])
    -- `hCondAbs`:
    (fun idx hLive σ j hj ω hjCut => by
      refine condExp_le_of_pos_fiber μ ℱ j _ A_step_S hAstepPos.le ω fun ω₀ hHist hProb => ?_
      have hjCut0 : j < prefixStop (ruleOrCut rStop (T_exit idx)) ω₀ :=
        lt_prefixStop_of_hist_eq hj.le (ruleOrCut rStop (T_exit idx)) hHist hjCut
      rcases (lt_prefixStop_ruleOrCut_iff rStop (T_exit idx) ω₀ hj.le).mp hjCut0 with ⟨hjI, hjEx⟩
      have hEx2 : j ≤ paperRefinedCellExitTick n p.R0 idx.1.2.1.1 := le_trans hjEx.le (min_le_left _ _)
      have hEx3 : j ≤ paperRefinedCellExitTick n p.R0 idx.1.2.2.1.cell := le_trans hjEx.le (min_le_right _ _)
      have hG := egloRS_state_good_of_lt_stop hn3 hM hDiv80k hMSize q hcCellPos hCstk A_stk
        rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk hRB2Pos hRB2GeR0 hRB2LeN hLogGe2 hnSize
        hQSlN hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN hδYLeLog hEps1Le1 hDel3 hPthinLe1
        hB1Sub hB2Sub hMvSub hInvLogQ hScaleSumN j hj ω₀ hjI hProb
      rcases hG with ⟨hNotAb, _, hNonempty, _, _, _, _, _, hSlackAll, hSlAll, _⟩
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hNotStop : ¬ rStop jF (pathPrefix ω₀ jF) := fun hF => by
        have hLe : prefixStop rStop ω₀ ≤ j := (firstFailure_le_iff _ jF).mpr ⟨jF, le_rfl, hF⟩; omega
      have hNotQ := hCovQ jF (pathPrefix ω₀ jF) hNotStop
      have hNotCore := hCovCore jF (pathPrefix ω₀ jF) hNotStop
      have hBdy := eglo_hBdySmall_of_bound q hn3 hj.le hLogGe2 hMLe2Pow hMLeN hRB2Lo hBdyCal
      set st := ω₀ ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hPtJ : pathPrefix ω₀ jF (Fin.last j) = st := by unfold pathPrefix; congr 1
      have hOpenLo : ∀ c ∈ spec.A_cur j, (1 / 2 : ℝ) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c ≤
          ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := fun c hc => by
        have h := eglo_openLo_of_not_core hn p.C0 p.uMax p.eta1 hj (pathPrefix ω₀ jF) hNotCore c hc
        rwa [hPtJ] at h
      have hStep2 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.1.2.1.1
      have hStep3 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.1.2.2.1.cell
      have hVar2 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.1.2.1.1).2 (fun d => σ (0, d))
      have hVar3 := (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.1.2.2.1.cell).2 (fun d => σ (1, d))
      have hcQ1 : egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT := hTolCalN j hj
        have hB : (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) ≤ 1 :=
          pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hB0 : 0 ≤ (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0) := by
          unfold certEpsDir; positivity
        have hTol1 : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        have hTol0 : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_nonneg
        have hQNN : 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_nonneg (egloCQ_pos p q (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le _)
        nlinarith only [hT, hB, hB0, hTol1, hTol0, hQNN]
      have hOpenB3 : ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1).card : ℝ) ≤
          2 * egloScaleB n m * qSl j idx.1.2.2.1.cell := by
        have h := eglo_openB3_le_of_not_egloQ p hn M_dir RB2 jF (pathPrefix ω₀ jF) hNotQ hcQ1 idx.1.2.2 hEx3
        dsimp only at h; rwa [hPtJ] at h
      have hOpenWt3 : egloT3 hn p.R0 M_dir RB2 hm idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 *
          ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1).card : ℝ) ≤
          2 * (64 * egloRScale n m) * qSl j idx.1.2.2.1.cell := by
        have h := eglo_openWt3_le_of_not_egloQ p hn3 M_dir RB2 hRB2Pos jF (pathPrefix ω₀ jF) hNotQ hcQ1 idx.1.1.1 idx.1.2.1.1 idx.1.2.2 hEx3
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hOpenWt2 : (∑ ij : Fin m × Fin m,
          egloT2 hn p.R0 M_dir RB2 hm idx.1.1.1 ⟨idx.1.2.1.1, ij.1, ij.2⟩ idx.1.2.2.1 *
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨idx.1.2.1.1, ij.1, ij.2⟩).card : ℝ)) ≤
          2 * (64 * egloRScale n m) * qSl j idx.1.2.1.1 := by
        have h := eglo_openWt2_le_of_not_egloQ p hn3 hM hRB2Pos (egloCQ_pos p q (by omega)).le hScaleRatio
          jF (pathPrefix ω₀ jF) hNotQ hBdy idx.1.1.1 idx.1.2.1.1 idx.1.2.1.2 hLive.1 hEx2 idx.1.2.2.1
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hεSqJ : ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        refine le_trans ?_ hEpsSqLe1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
          (sq_nonneg _)
      have hε1J : (Fintype.card (Band1StateSig p.R0) : ℝ) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        refine le_trans ?_ hEps1Le1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
          (Nat.cast_nonneg _)
      have hWhB := eglo_whRhoHat_cur_and_step_le hn3 hM q rStop hCovCore hCovQHat hRB2Pos hRB2Lo hLogGe2
        hMLe2Pow hMLeN hScaleRatio hArea2 hBetaLo hBdyCal hj ω₀ hjI idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 idx.2.1 idx.2.2
      have hR1 : ∀ l : PaperBand1LineIdx n p.R0, spec.targetRate j l ≤ certBand1RateConst / (n : ℝ) := fun l =>
        band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le l.dirIdx _
      have hSOpenExp := egloSOpenWt_condExp_abs_diff_le hn p.R0_pos hRB2GeR0 hm hj p.C0 p.uMax p.eta1
        (egloCharWeight D₀ idx.2.1 idx.2.2) (egloCharWeight_abs_le_one D₀ idx.2.1 idx.2.2)
        idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 ω₀ hProb hNotAb hNonempty hSlackAll
        (R1_max := certBand1RateConst / (n : ℝ)) (H_sl_max := egloRSHslMax p.C0 p.eta1 n)
        (P_thin_max := egloRSPthinMax p.C0 p.eta1 n)
        hR1 (fun u hu _ => ⟨(hSlAll u hu).2.2.1, (hSlAll u hu).2.2.2⟩) σ
      have hTSExp := egloTSHat_norm_condExp_abs_diff_le hn3 p.R0_pos hRB2GeR0 hm hj hC00 huMax0 hEta0
        idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 ω₀ hProb hNotAb hNonempty hSlackAll
        (W_cap := 64 * egloRScale n m) (R1_max := certBand1RateConst / (n : ℝ))
        (H_sl_max := egloRSHslMax p.C0 p.eta1 n) (P_thin_max := egloRSPthinMax p.C0 p.eta1 n)
        (Δ_max := egloRSDeltaMax p.C0 p.eta1 n) (varB := egloRSvarB p.R0 n)
        (M_whTot := (704 * (160000 : ℝ) / c_beta) * egloSScale n m)
        (M_whStep := (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m)
        (ρ_next_max := 320000) (u_max := 160000)
        (div_nonneg certBand1RateConst_pos.le hnPos.le)
        (by unfold egloRSHslMax certAlphaDiscDerivMax; positivity)
        (by unfold egloRSPthinMax certAlphaDiscDerivMax; positivity) hDel2 (by norm_num) (by norm_num)
        idx.2.1 idx.2.2 hWhB.2 hWhB.1
        (unifiedStepCellDensity_le hn (Nat.succ_le_of_lt hj) idx.1.1.1)
        (stage_cell_velocity_le (certStageOfStep n j) idx.1.1.1)
        hR1 (fun u hu _ => ⟨(hSlAll u hu).2.2.1, (hSlAll u hu).2.2.2⟩)
        (egloBTrip_le_64_egloRScale M_dir hn3 hRB2Pos hm idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1)
        hOpenWt3 hOpenWt2
        (fun c hc => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl
          · exact hStep2.1
          · exact hStep3.1)
        (fun d => σ (0, d)) (fun d => σ (1, d)) hVar2 hVar3
      have hqPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
      have hqDenPos : 0 < qDen idx (j + 1) := mul_pos (hqPos _ _) (hqPos _ _)
      have hQRat2 : qDen idx j / qDen idx (j + 1) ≤ 4 := by
        have hEq : qDen idx j / qDen idx (j + 1) =
            (qSl j idx.1.2.1.1 / qSl (j + 1) idx.1.2.1.1) *
            (qSl j idx.1.2.2.1.cell / qSl (j + 1) idx.1.2.2.1.cell) := by
          dsimp only [qDen]; field_simp [(hqPos _ _).ne'] <;> ring
        rw [hEq]
        calc _ ≤ 2 * 2 := mul_le_mul hStep2.2 hStep3.2 (div_nonneg (hqPos _ _).le (hqPos _ _).le) (by norm_num)
          _ = 4 := by norm_num
      have hPickOpen := eglo_pickC1_mul_openTripCard_div_le hn3 hRB2Pos hj hcBetaPos A_stk rStop hStk ω₀ hjI
        idx.1.1.1 idx.1.2.1.1 idx.1.2.1.2 idx.1.2.2.1 hLive.1 hEx2 hArea2 hOpenLo (hBetaLo j hj idx.1.1.1) hεSqJ hOpenB3 hQRat2
      have hPlacedCard := eglo_placedTripCard_le_of_hStkS3 hn3 hRB2Pos hm hj.le st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 hε1J hOpenB3
        (fun v hv => hStk.hStkS3 j hj ω₀ hjI idx.1.1.1 idx.1.2.1.1 idx.1.1.2 idx.1.2.1.2 hLive.1 hEx2 v (Finset.mem_inter.mp hv).1)
      have hPlacedNorm : (1 / qDen idx (j + 1)) *
          (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1,
            (band3CollinearPairs RB2 v
              (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1.1)
              (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1) : ℝ)) ≤
          61440008 * egloSScale n m := by
        calc _ ≤ (1 / qDen idx (j + 1)) * (15360002 * egloSScale n m * qDen idx j) :=
              mul_le_mul_of_nonneg_left hPlacedCard (one_div_nonneg.mpr hqDenPos.le)
          _ = (qDen idx j / qDen idx (j + 1)) * (15360002 * egloSScale n m) := by field_simp [hqDenPos.ne'] <;> ring
          _ ≤ 4 * (15360002 * egloSScale n m) :=
              mul_le_mul_of_nonneg_right hQRat2 (by have := egloSScale_pos (by omega : 2 ≤ n) m; positivity)
          _ = 61440008 * egloSScale n m := by ring
      rw [condExp_congr_fiber μ ℱ j ω₀ (g := fun ω' =>
        |(1 / qDen idx (j + 1)) *
          ((egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
            egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
              (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
              (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2) -
           (egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
            egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
              (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
              (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2))|) (fun ω' hH' => by
        have hAg := agree_of_pathFiltration_eq hj.le hH' ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
        have hP1 : pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) = ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ := by unfold pathPrefix; congr 1
        have hP0 : pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩ (Fin.last j) = st := by unfold pathPrefix; simpa [st] using hAg
        dsimp only [X]; rw [hP1, hP0])]
      have hMono : μ.condExp ℱ j (fun ω' =>
          |(1 / qDen idx (j + 1)) *
            ((egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
              egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
                (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2) -
             (egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
              egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2))|) ω₀ ≤
          μ.condExp ℱ j (fun ω' =>
            (1 / qDen idx (j + 1)) *
              |egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
               egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ| +
            |(1 / qDen idx (j + 1)) *
              (egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
                (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2 -
               egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2)|) ω₀ :=
        μ.condExp_mono ℱ j (fun ω' => by
          have hSp : (1 / qDen idx (j + 1)) *
              ((egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
                egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
                  (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2) -
               (egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
                egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                  (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2)) =
              (1 / qDen idx (j + 1)) *
                (egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
                 egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ) -
              (1 / qDen idx (j + 1)) *
                (egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
                  (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2 -
                 egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                  (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1
                  (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2) := by ring
          rw [hSp]
          refine le_trans (abs_sub _ _) ?_
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hqDenPos)]) ω₀
      rw [μ.condExp_add, μ.condExp_const_mul] at hMono
      have hRateNN : 0 ≤ D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n := by
        unfold egloRSHslMax egloRSPthinMax certAlphaDiscDerivMax; have := certBand1RateConst_pos.le; positivity
      have hPart1 : (1 / qDen idx (j + 1)) *
          μ.condExp ℱ j (fun ω' => |egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
            egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ|) ω₀ ≤
          (1024 * (160000 : ℝ) / c_beta) * (egloSScale n m / (n : ℝ)) +
          122880016 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) * egloSScale n m := by
        have hM1 := mul_le_mul_of_nonneg_left hSOpenExp (one_div_nonneg.mpr hqDenPos.le)
        rw [mul_add] at hM1
        have hT1 : (1 / qDen idx (j + 1)) * ((if idx.1.1.1 ∈ spec.A_cur j then
            spec.pCell j idx.1.1.1 / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1.1).card : ℝ) else 0) *
            (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1,
              (band3CollinearPairs RB2 v
                (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1.1)
                (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1) : ℝ))) ≤
            (1024 * (160000 : ℝ) / c_beta) * (egloSScale n m / (n : ℝ)) := by
          rw [one_div_mul_eq_div]; exact hPickOpen
        have hT2 : (1 / qDen idx (j + 1)) * (2 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) *
            (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1,
              (band3CollinearPairs RB2 v
                (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1.1)
                (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1) : ℝ))) ≤
            122880016 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) * egloSScale n m := by
          calc _ = 2 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) *
                ((1 / qDen idx (j + 1)) * _) := by ring
            _ ≤ 2 * (D_r * (certBand1RateConst / (n : ℝ)) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) *
                (61440008 * egloSScale n m) := mul_le_mul_of_nonneg_left hPlacedNorm (mul_nonneg (by norm_num) hRateNN)
            _ = _ := by ring
        linarith only [hM1, hT1, hT2]
      dsimp only [A_step_S]; unfold egloRSAstepS
      dsimp only [c_beta, D_r] at hPart1 hTSExp
      linarith only [hMono, hPart1, hTSExp])
    -- `hStepDrift`:
    (fun idx hLive j hj hjEx ω hjI hProb => by
      have hEx2 : j ≤ paperRefinedCellExitTick n p.R0 idx.1.2.1.1 := le_trans hjEx (min_le_left _ _)
      have hEx3 : j ≤ paperRefinedCellExitTick n p.R0 idx.1.2.2.1.cell := le_trans hjEx (min_le_right _ _)
      have hG := egloRS_state_good_of_lt_stop hn3 hM hDiv80k hMSize q hcCellPos hCstk A_stk
        rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk hRB2Pos hRB2GeR0 hRB2LeN hLogGe2 hnSize
        hQSlN hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN hδYLeLog hEps1Le1 hDel3 hPthinLe1
        hB1Sub hB2Sub hMvSub hInvLogQ hScaleSumN j hj ω hjI hProb
      rcases hG with ⟨hNotAb, _, hNonempty, hQGe, _, hColHit, hM4, hCone, hSlackAll, hSlAll, _⟩
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hNotStop : ¬ rStop jF (pathPrefix ω jF) := fun hF => by
        have hLe : prefixStop rStop ω ≤ j := (firstFailure_le_iff _ jF).mpr ⟨jF, le_rfl, hF⟩; omega
      have hNotCore := hCovCore jF (pathPrefix ω jF) hNotStop
      have hNotQ := hCovQ jF (pathPrefix ω jF) hNotStop
      have hNotQHat := hCovQHat jF (pathPrefix ω jF) hNotStop
      have hNotOsc : ¬ ruleGloOscWeight p hn M_dir RB2 D₀ jF (pathPrefix ω jF) := fun hF =>
        hCovRS jF (pathPrefix ω jF) hNotStop (Or.inr (Or.inl hF))
      have hNotRHat : ¬ ruleGloEgloRHat p hn M_dir RB2 D₀ (egloCR n) jF (pathPrefix ω jF) := fun hF =>
        hCovRS jF (pathPrefix ω jF) hNotStop (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hF)))))
      have hBdy := eglo_hBdySmall_of_bound q hn3 hj.le hLogGe2 hMLe2Pow hMLeN hRB2Lo hBdyCal
      set st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
      have hOpenLo : ∀ c ∈ spec.A_cur j, (1 / 2 : ℝ) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c ≤
          ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := fun c hc => by
        have h := eglo_openLo_of_not_core hn p.C0 p.uMax p.eta1 hj (pathPrefix ω jF) hNotCore c hc
        rwa [hPtJ] at h
      have hStep2 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.1.2.1.1
      have hStep3 := eglo_qSl_step_le_and_ratio_le_two (M_dir := M_dir) (RB2 := RB2) hn3 hDel3 j hj.le idx.1.2.2.1.cell
      have hΔBoth : ∀ c ∈ ({idx.1.2.1.1, idx.1.2.2.1.cell} : Finset (PaperRefinedCell p.R0)),
          (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
              (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c -
           concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
              (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c) * Real.log (n : ℝ) ≤
            egloRSDeltaMax p.C0 p.eta1 n := fun c hc => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact hStep2.1
        · exact hStep3.1
      have hQDenRatio3 : qDen idx j / qDen idx (j + 1) ≤ 3 := by
        have hRat := concreteQSlHatGen_prod2_ratio_le hn3 p.R0 M_dir RB2 hC00 huMax0 hEta0 j idx.1.2.1.1 idx.1.2.2.1.cell
          (by linarith only [hStep2.1, hStep3.1, hDel2])
        dsimp only at hRat; linarith only [hRat.2.2.2.2, hStep2.1, hStep3.1, hDel2]
      have hTolHalf : 3 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * c_beta := by
        have hT := hTolCalN j hj
        have hTol1 : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        dsimp only [c_beta] at hcBetaPos ⊢
        nlinarith only [hT, hTol1, hcBetaPos]
      have hcQ1 : egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT := hTolCalN j hj
        have hB : c_beta ≤ 1 := pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hTol1 : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        have hTol0 : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_nonneg
        have hQNN : 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_nonneg (egloCQ_pos p q (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le _)
        dsimp only [c_beta] at hB hcBetaPos
        nlinarith only [hT, hB, hcBetaPos, hTol1, hTol0, hQNN]
      have hcQ3 : 3 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
        have hT := hTolCalN j hj
        have hB : c_beta ≤ 1 := pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
        have hTol1 : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        have hTol0 : 0 ≤ certGloCoreRelTol := certGloCoreRelTol_nonneg
        dsimp only [c_beta] at hB hcBetaPos
        nlinarith only [hT, hB, hcBetaPos, hTol1, hTol0]
      have hOpenB3 : ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1).card : ℝ) ≤
          2 * egloScaleB n m * qSl j idx.1.2.2.1.cell := by
        have h := eglo_openB3_le_of_not_egloQ p hn M_dir RB2 jF (pathPrefix ω jF) hNotQ hcQ1 idx.1.2.2 hEx3
        dsimp only at h; rwa [hPtJ] at h
      have hOpenWt3 : egloT3 hn p.R0 M_dir RB2 hm idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 *
          ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1).card : ℝ) ≤
          128 * egloRScale n m * qSl j idx.1.2.2.1.cell := by
        have h := eglo_openWt3_le_of_not_egloQ p hn3 M_dir RB2 hRB2Pos jF (pathPrefix ω jF) hNotQ hcQ1 idx.1.1.1 idx.1.2.1.1 idx.1.2.2 hEx3
        dsimp only at h; rwa [hPtJ] at h
      have hOpenC2 : ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1).card : ℝ) ≤
          ((n : ℝ) ^ 2) * qSl j idx.1.2.1.1 := by
        have h := eglo_openC_le_of_not_egloQ p hn3 M_dir RB2 (egloCQ_pos p q (by omega)).le hScaleSumN
          jF (pathPrefix ω jF) hNotQ hcQ3 idx.1.2.1.1 idx.1.2.1.2 hLive.1 hEx2
        dsimp only at h; rwa [hPtJ] at h
      have hOpenWt2 : (∑ ij : Fin m × Fin m,
          egloT2 hn p.R0 M_dir RB2 hm idx.1.1.1 ⟨idx.1.2.1.1, ij.1, ij.2⟩ idx.1.2.2.1 *
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨idx.1.2.1.1, ij.1, ij.2⟩).card : ℝ)) ≤
          128 * egloRScale n m * qSl j idx.1.2.1.1 := by
        have h := eglo_openWt2_le_of_not_egloQ p hn3 hM hRB2Pos (egloCQ_pos p q (by omega)).le hScaleRatio
          jF (pathPrefix ω jF) hNotQ hBdy idx.1.1.1 idx.1.2.1.1 idx.1.2.1.2 hLive.1 hEx2 idx.1.2.2.1
        dsimp only at h; rwa [hPtJ] at h
      have hWhB := eglo_whRhoHat_cur_and_step_le hn3 hM q rStop hCovCore hCovQHat hRB2Pos hRB2Lo hLogGe2
        hMLe2Pow hMLeN hScaleRatio hArea2 hBetaLo hBdyCal hj ω hjI idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 idx.2.1 idx.2.2
      have hOscW := eglo_osc_bounds_of_not_ruleGloOscWeight p hn M_dir RB2 D₀ jF (pathPrefix ω jF) hNotOsc
        idx.1.1.1 idx.1.2.1.1 idx.1.1.2 idx.1.2.1.2 idx.1.2.2.1 (liveMicroCellIdx_cell_mem idx.1.2.2)
      have hOsc2 := (hOscW.1 hLive.1 hEx2).1; dsimp only at hOsc2; rw [hPtJ] at hOsc2
      have hOsc2Hat := ((hOscW.1 hLive.1 hEx2).2 idx.2.1 idx.2.2).1; dsimp only at hOsc2Hat; rw [hPtJ] at hOsc2Hat
      have hOscSin2 := ((hOscW.1 hLive.1 hEx2).2 idx.2.1 idx.2.2).2; dsimp only at hOscSin2; rw [hPtJ] at hOscSin2
      have hQHat3 : (∑ σ₃ : Band1StateSig p.R0, |egloQHat hn p.R0 M_dir hm D₀ st idx.1.2.2.1 σ₃ idx.2.1 idx.2.2| /
          qSl j idx.1.2.2.1.cell) ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
        have hq3P : 0 < qSl j idx.1.2.2.1.cell := Real.exp_pos _
        rw [← Finset.sum_div, div_le_iff₀ hq3P]
        have h := eglo_not_egloQHat_micro_le p hn M_dir RB2 D₀ jF (pathPrefix ω jF) hNotQHat
          idx.1.2.2.1.cell (liveMicroCellIdx_cell_mem idx.1.2.2) hLive.2 hEx3 idx.1.2.2.1.ix idx.1.2.2.1.iy idx.2.1 idx.2.2
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hQHat2 : ∀ ij : Fin m × Fin m,
          (∑ σ₂ : Band1StateSig p.R0, |egloQHat hn p.R0 M_dir hm D₀ st ⟨idx.1.2.1.1, ij.1, ij.2⟩ σ₂ idx.2.1 idx.2.2| /
            qSl j idx.1.2.1.1) ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m := fun ij => by
        have hq2P : 0 < qSl j idx.1.2.1.1 := Real.exp_pos _
        rw [← Finset.sum_div, div_le_iff₀ hq2P]
        have h := eglo_not_egloQHat_micro_le p hn M_dir RB2 D₀ jF (pathPrefix ω jF) hNotQHat
          idx.1.2.1.1 idx.1.2.1.2 hLive.1 hEx2 ij.1 ij.2 idx.2.1 idx.2.2
        dsimp only at h; rw [hPtJ] at h; linarith only [h]
      have hRatioDiff := eglo_hRatioDiff_le hn3 hC00 huMax0 hEta0 hDel2 idx.1.2.1.1 idx.1.2.2.1.cell hΔBoth
        (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.1.2.1.1).1
        (egloRS_band1SigProbStep_var_le hn hM hDiv80k hMSize hnSize hj idx.1.2.2.1.cell).1
      have hCreateRHat := eglo_hCreateRHat_of_not_egloRHat p hn3 M_dir RB2 D₀
        (egloCR_pos (by omega : 2 ≤ n)).le hcBetaPos (by norm_num : (0 : ℝ) ≤ 160000)
        jF hj (pathPrefix ω jF) hNotRHat idx.1.1.1 idx.1.2.1.1 idx.1.2.1.2 idx.1.2.2 idx.2.1 idx.2.2
        hLive.1 hjEx hArea2
        (fun c hc => by have h := hOpenLo c hc; rwa [hPtJ])
        (hBetaLo j hj idx.1.1.1) (stage_cell_velocity_le (certStageOfStep n j) idx.1.1.1) hQDenRatio3
      dsimp only at hCreateRHat; rw [hPtJ] at hCreateRHat
      have hTol1 : 0 < 1 - certGloCoreRelTol := by linarith only [certGloCoreRelTol_le_quarter]
      have hDriftStep := egloSHat_stepDrift_le (M_dir := M_dir) (RB2 := RB2) (D₀ := D₀) hn3 hM hRB2Pos hRB2GeR0 hm hD₀ hj
        hC00 huMax0 hEta0 idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 idx.2.1 idx.2.2 ω hProb hNotAb hNonempty
        (fun v hvO hvIn => ⟨by
          rcases hvIn with h2 | h3
          · exact mem_livePts_of_live_le_exitTick hn p.C0 p.uMax p.eta1 hLive.1 hEx2 h2
          · exact mem_livePts_of_live_le_exitTick hn p.C0 p.uMax p.eta1 hLive.2 hEx3 h3,
          (hSlAll v hvO).1, (hSlAll v hvO).2.1⟩)
        hSlackAll
        (Q_min := ((1 - certGloCoreRelTol) * c_cell) * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))
        (p_col_max := ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) * ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
          ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / ((1 - certGloCoreRelTol) * c_cell)) *
            ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))))
        (M_4cyc := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0))
        (M_cone := (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))
        (R1_max := certBand1RateConst / (n : ℝ))
        (H_sl_max := egloRSHslMax p.C0 p.eta1 n)
        (P_thin_max := egloRSPthinMax p.C0 p.eta1 n)
        (c_cap := egloRScCap) (L := certMaxStageRate)
        (Δ_max := egloRSDeltaMax p.C0 p.eta1 n)
        (δ_Y := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j)
        (ε_Y := C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j)
        (ρ_max := 320000) (u_max := 160000)
        (osc_T3 := (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))
        (osc_W := 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)))
        (W_cur := (704 * (160000 : ℝ) / c_beta) * egloSScale n m)
        (M_wh := (4 * (160000 : ℝ) / c_beta) * (88 / (n : ℝ)) * egloSScale n m)
        (M_F := egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m)
        (M_T2 := (48 + 64 * ((35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1) : ℕ) : ℝ)) * ((n : ℝ) ^ 2) * Real.log (n : ℝ))
        (Δ_pick := ((160000 : ℝ) / ((n : ℝ) ^ 2)) *
          (16 * egloRSDeltaMax p.C0 p.eta1 n + 2 * (C_area / (n : ℝ)) +
           (6 / c_beta) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5)))
        (ε_ratio := 4 * egloRSDeltaMax p.C0 p.eta1 n + 2 * egloRSvarB p.R0 n)
        (createR_err := (12 * (160000 : ℝ) / c_beta) * (egloCR n / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloSScale n m)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (div_nonneg certBand1RateConst_pos.le hnPos.le)
        (by unfold egloRSHslMax certAlphaDiscDerivMax; positivity)
        (by unfold egloRSPthinMax certAlphaDiscDerivMax; positivity)
        egloRScCap_pos certMaxStageRate_pos_rs hDel2
        (by have := egloEClock_pos p n j; positivity) (by have := egloEClock_pos p n j; positivity)
        (by norm_num) (by norm_num) (by positivity) (by positivity)
        (by have := egloSScale_pos (by omega : 2 ≤ n) m; positivity)
        (by have := egloSScale_pos (by omega : 2 ≤ n) m; positivity)
        (by have := egloCQ_pos p q (by omega : 2 ≤ n); have := egloEClock_pos p n j; have := egloScaleB_pos n m; positivity)
        (by positivity)
        (by unfold egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip; have := egloCQ_pos p q (by omega : 2 ≤ n); have := egloEClock_pos p n j; positivity)
        (by unfold egloRSDeltaMax egloRSvarB egloRSerrE egloRSstepB egloRSe1 certAlphaDiscDerivMax certAlphaDiscStepLip
            have := certBand1RateConst_pos.le; have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity)
        hWhB.2 hWhB.1
        (unifiedStepCellDensity_le hn hj.le idx.1.1.1)
        (stage_cell_velocity_le (certStageOfStep n j) idx.1.1.1)
        hRatioDiff
        (fun hC1NE => by
          have h := eglo_hPickMatch_of_not_egloQ p hn3 M_dir RB2 (egloCQ_pos p q (by omega)).le hcBetaPos
            (div_nonneg hCarea hnPos.le) (hAreaN idx.1.1.1 idx.1.1.2 hC1NE).2.2 hDel2 (by norm_num : (0 : ℝ) ≤ 160000)
            hC00 huMax0 hEta0 hScaleSumN jF hj (pathPrefix ω jF) hNotQ hTolHalf
            idx.1.1.1 idx.1.2.1.1 idx.1.1.2 idx.1.2.2.1
            (fun hNE => ⟨(hAreaN idx.1.1.1 idx.1.1.2 hNE).1, (hAreaN idx.1.1.1 idx.1.1.2 hNE).2.1⟩)
            (hBetaLo j hj idx.1.1.1) (stage_cell_velocity_le (certStageOfStep n j) idx.1.1.1) hΔBoth hC1NE
          dsimp only at h; rwa [hPtJ] at h)
        hQHat3 hQHat2
        (eglo_sum_T2_le_const_sq_log hn3 hM hRB2Pos hLogGe2 hMLe2Pow hMLeN hRB2Lo hScaleRatio idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1)
        hCreateRHat
        hQGe hColHit hM4 hCone
        (fun l => band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le l.dirIdx _)
        (fun c _ d => band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le d _)
        (fun u hu => ⟨(hSlAll u hu).2.2.1, (hSlAll u hu).2.2.2⟩)
        (fun c _ d => le_trans (band1CumLoadStep_mono_step M_dir n d.1 (c.band1Band d) (Nat.succ_le_of_lt hj))
          (band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize d (c.band1Band d)))
        (fun c _ d => band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n j) d.1 (c.band1Band d))
        hΔBoth
        (fun u hu _ => hStk.hB3Pt j hj ω hjI u hu)
        hOpenB3 hOpenWt3 hOpenC2 hOpenWt2
        (egloBTrip_le_64_egloRScale M_dir hn3 hRB2Pos hm idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1)
        (fun v hv => hStk.hStkS3 j hj ω hjI idx.1.1.1 idx.1.2.1.1 idx.1.1.2 idx.1.2.1.2 hLive.1 hEx2 v (Finset.mem_inter.mp hv).1)
        (fun w hw => hStk.hStkS2Res j hj ω hjI idx.1.1.1 idx.1.2.2.1 idx.1.1.2 (liveMicroCellIdx_cell_mem idx.1.2.2) hLive.2 hEx3 w (Finset.mem_inter.mp hw).1)
        (fun v hv => by
          have hO := hOsc3N idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 v hv
          linarith only [hO, show (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) =
            (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) * (n : ℝ) ^ 2 * Real.log (n : ℝ) by ring])
        hOsc2 hOsc2Hat hOscSin2
      have hεSqJ : ((Fintype.card (Band1StateSig p.R0) : ℝ) ^ 2) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        refine le_trans ?_ hEpsSqLe1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
          (sq_nonneg _)
      have hε1J : (Fintype.card (Band1StateSig p.R0) : ℝ) *
          (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) ≤ 1 := by
        refine le_trans ?_ hEps1Le1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by positivity))
          (Nat.cast_nonneg _)
      have hqPos : ∀ t c, 0 < qSl t c := fun _ _ => Real.exp_pos _
      have hqDenPos : 0 < qDen idx (j + 1) := mul_pos (hqPos _ _) (hqPos _ _)
      have hQRat4 : qDen idx j / qDen idx (j + 1) ≤ 4 := le_trans hQDenRatio3 (by norm_num)
      have hPlacedNorm : (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1,
            (band3CollinearPairs RB2 v
              (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1.1)
              (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1) : ℝ)) / qDen idx (j + 1) ≤
          61440008 * egloSScale n m := by
        have hC := eglo_placedTripCard_le_of_hStkS3 hn3 hRB2Pos hm hj.le st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 hε1J hOpenB3
          (fun v hv => hStk.hStkS3 j hj ω hjI idx.1.1.1 idx.1.2.1.1 idx.1.1.2 idx.1.2.1.2 hLive.1 hEx2 v (Finset.mem_inter.mp hv).1)
        calc _ ≤ (15360002 * egloSScale n m * qDen idx j) / qDen idx (j + 1) := div_le_div_of_nonneg_right hC hqDenPos.le
          _ = (qDen idx j / qDen idx (j + 1)) * (15360002 * egloSScale n m) := by field_simp [hqDenPos.ne'] <;> ring
          _ ≤ 4 * (15360002 * egloSScale n m) :=
              mul_le_mul_of_nonneg_right hQRat4 (by have := egloSScale_pos (by omega : 2 ≤ n) m; positivity)
          _ = 61440008 * egloSScale n m := by ring
      have hAllPlacedNorm : (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1,
            (band3CollinearPairs RB2 v st.placed
              (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1) : ℝ)) / qDen idx (j + 1) ≤
          61440008 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * egloSScale n m := by
        have hC := eglo_allPlacedTripCard_le_of_hStkS3 hn3 hRB2Pos hm hj.le st idx.1.2.1.1 idx.1.2.2.1 hε1J hOpenB3
          (fun v hv c₁ hc₁ => hStk.hStkS3 j hj ω hjI c₁ idx.1.2.1.1 hc₁ idx.1.2.1.2 hLive.1 hEx2 v (Finset.mem_inter.mp hv).1)
        calc _ ≤ (15360002 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * egloSScale n m * qDen idx j) / qDen idx (j + 1) :=
              div_le_div_of_nonneg_right hC hqDenPos.le
          _ = (qDen idx j / qDen idx (j + 1)) * (15360002 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * egloSScale n m) := by
              field_simp [hqDenPos.ne'] <;> ring
          _ ≤ 4 * (15360002 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * egloSScale n m) :=
              mul_le_mul_of_nonneg_right hQRat4 (by have := egloSScale_pos (by omega : 2 ≤ n) m; positivity)
          _ = 61440008 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * egloSScale n m := by ring
      have hPickOpen := eglo_pickC1_mul_openTripCard_div_le hn3 hRB2Pos hj hcBetaPos A_stk rStop hStk ω hjI
        idx.1.1.1 idx.1.2.1.1 idx.1.2.1.2 idx.1.2.2.1 hLive.1 hEx2 hArea2 hOpenLo (hBetaLo j hj idx.1.1.1) hεSqJ hOpenB3 hQRat4
      have hLhsEq :
          (∑ σ : Fin 2 × PaperBand1DirIdx p.R0 → Bool,
            |((1 / qDen idx (j + 1)) *
                μ.condExp ℱ j (fun ω' =>
                  X idx σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
                  X idx σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩)) ω +
              (1 / qDen idx (j + 1) - 1 / qDen idx j) * X idx σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩)) -
              (metzlerOp (rRate idx j) (fun τ => if ht : j ≤ N then X idx τ ⟨j, Nat.lt_succ_of_le ht⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le ht⟩) / qDen idx j else 0) σ -
               (if ht : j ≤ N then X idx σ ⟨j, Nat.lt_succ_of_le ht⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le ht⟩) / qDen idx j else 0))|) =
          (∑ σ : Fin 2 × PaperBand1DirIdx p.R0 → Bool,
            |((1 / qDen idx (j + 1)) *
                μ.condExp ℱ j (fun ω' =>
                  (egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
                   egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
                     (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2) -
                  (egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
                   egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                     (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2)) ω +
              (1 / qDen idx (j + 1) - 1 / qDen idx j) *
                (egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
                 egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                   (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2)) -
              (metzlerOp (rRate idx j) (fun τ =>
                (egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 τ -
                 egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                   (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 (fun d => τ (0, d)) (fun d => τ (1, d)) idx.2.1 idx.2.2) / qDen idx j) σ -
               (egloSOpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ idx.2.1 idx.2.2) (ω ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ -
                egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
                  (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 (fun d => σ (0, d)) (fun d => σ (1, d)) idx.2.1 idx.2.2) / qDen idx j)|) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hjN : j ≤ N := hj.le
        simp only [hjN, ↓reduceDIte]; dsimp only [X]; rfl
      dsimp only at hDriftStep ⊢
      rw [hLhsEq]
      refine le_trans hDriftStep (le_trans ?_ (hDriftS j hj.le))
      have hMono1 := mul_le_mul_of_nonneg_right hPlacedNorm
        (show 0 ≤ card2 * (2 * (egloRSHslMax p.C0 p.eta1 n * egloRSPthinMax p.C0 p.eta1 n) +
            2 * (((2 * Fintype.card (PaperBand1DirIdx p.R0) + 2 : ℕ) : ℝ) ^ 3) *
              ((((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) * ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
                ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / ((1 - certGloCoreRelTol) * c_cell)) *
                  ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) +
               (2 + (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) + (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) /
                 (((1 - certGloCoreRelTol) * c_cell) * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) +
               4 * (certBand1RateConst / (n : ℝ) + egloRSHslMax p.C0 p.eta1 n + egloRSPthinMax p.C0 p.eta1 n) ^ 2)) +
          certAlphaDiscStepLip * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) + (2 * egloRSDeltaMax p.C0 p.eta1 n) ^ 2 +
          8 * egloRSDeltaMax p.C0 p.eta1 n * (D_r * (certBand1RateConst / (n : ℝ))) by
            unfold egloRSHslMax egloRSPthinMax egloRSDeltaMax certAlphaDiscDerivMax certAlphaDiscStepLip
            have := certBand1RateConst_pos.le; positivity)
      have hMono2 : (card2 / qDen idx (j + 1)) *
            (((if idx.1.1.1 ∈ spec.A_cur j then
                spec.pCell j idx.1.1.1 / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1.1).card : ℝ) else 0) *
              (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1,
                (band3CollinearPairs RB2 v
                  (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1.1)
                  (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1) : ℝ))) *
              (2 * D_r * (certBand1RateConst / (n : ℝ)) + 2 * egloRSPthinMax p.C0 p.eta1 n) +
             (((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) * ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
              ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / ((1 - certGloCoreRelTol) * c_cell)) *
                ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) *
              (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1,
                (band3CollinearPairs RB2 v st.placed
                  (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1) : ℝ))) ≤
          card2 * (((1024 * (160000 : ℝ) / c_beta) * (egloSScale n m / (n : ℝ))) *
              (2 * D_r * (certBand1RateConst / (n : ℝ)) + 2 * egloRSPthinMax p.C0 p.eta1 n) +
            (((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) * ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
             ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / ((1 - certGloCoreRelTol) * c_cell)) *
               ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) *
              (61440008 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * egloSScale n m)) := by
        have hEq : (card2 / qDen idx (j + 1)) *
            (((if idx.1.1.1 ∈ spec.A_cur j then
                spec.pCell j idx.1.1.1 / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1.1).card : ℝ) else 0) *
              (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1,
                (band3CollinearPairs RB2 v
                  (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1.1)
                  (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1) : ℝ))) *
              (2 * D_r * (certBand1RateConst / (n : ℝ)) + 2 * egloRSPthinMax p.C0 p.eta1 n) +
             (((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) * ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
              ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / ((1 - certGloCoreRelTol) * c_cell)) *
                ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) *
              (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1,
                (band3CollinearPairs RB2 v st.placed
                  (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1) : ℝ))) =
            card2 *
              ((((if idx.1.1.1 ∈ spec.A_cur j then
                  spec.pCell j idx.1.1.1 / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1.1).card : ℝ) else 0) *
                (∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1,
                  (band3CollinearPairs RB2 v
                    (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.1.1)
                    (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1) : ℝ))) / qDen idx (j + 1)) *
                (2 * D_r * (certBand1RateConst / (n : ℝ)) + 2 * egloRSPthinMax p.C0 p.eta1 n) +
               (((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) * ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
                ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / ((1 - certGloCoreRelTol) * c_cell)) *
                  ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) *
                ((∑ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm idx.1.2.2.1,
                  (band3CollinearPairs RB2 v st.placed
                    (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir idx.1.2.1.1) : ℝ)) / qDen idx (j + 1))) := by
          field_simp [hqDenPos.ne'] <;> ring
        rw [hEq]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by dsimp only [card2]; positivity)
        · exact mul_le_mul_of_nonneg_right hPickOpen
            (by unfold egloRSPthinMax certAlphaDiscDerivMax; have := certBand1RateConst_pos.le; positivity)
        · exact mul_le_mul_of_nonneg_left hAllPlacedNorm (by positivity)
      have hMonoEu :
          (0 : ℝ) ≤ (Fintype.card (Band1StateSig p.R0) : ℝ) * egloRSerrE p.R0 n * (64 * egloRScale n m) := by
        unfold egloRSerrE egloRSstepB egloRSe1
        have := egloRScCap_pos; have := certMaxStageRate_pos_rs; have := egloRScale_pos (by omega : 2 ≤ n) m; positivity
      have hVarNN : (0 : ℝ) ≤ egloRSvarB p.R0 n := by
        unfold egloRSvarB egloRSerrE egloRSstepB egloRSe1
        have := certBand1RateConst_pos.le; have := egloRScCap_pos; have := certMaxStageRate_pos_rs; positivity
      have hMonoEuMul : (0 : ℝ) ≤ ((320000 : ℝ) / (n : ℝ)) * (1 + egloRSvarB p.R0 n) *
          ((Fintype.card (Band1StateSig p.R0) : ℝ) * egloRSerrE p.R0 n * (64 * egloRScale n m)) +
          ((160000 : ℝ) / ((n : ℝ) ^ 2)) * (1 + egloRSvarB p.R0 n) *
          ((Fintype.card (Band1StateSig p.R0) : ℝ) * egloRSerrE p.R0 n * (64 * egloRScale n m)) := by
        have h1 : 0 ≤ 1 + egloRSvarB p.R0 n := by linarith only [hVarNN]
        positivity
      have hMono3 :
          3 * (C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j) *
            ((Fintype.card (Band1StateSig p.R0) : ℝ) *
                (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) *
                (130 + ((D₀ : ℝ) ^ 2) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) +
             2 * (320000 : ℝ) * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)))) *
            egloSScale n m ≤
          3 * (C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j) *
            ((Fintype.card (Band1StateSig p.R0) : ℝ) *
                (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) *
                (131 + max 1 ((D₀ : ℝ) ^ 2) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) +
             2 * (320000 : ℝ) * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1)))) *
            egloSScale n m := by
        have hDLe : (D₀ : ℝ) ^ 2 ≤ max 1 ((D₀ : ℝ) ^ 2) := le_max_right _ _
        have hIn : (Fintype.card (Band1StateSig p.R0) : ℝ) * (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) *
              (130 + ((D₀ : ℝ) ^ 2) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) ≤
            (Fintype.card (Band1StateSig p.R0) : ℝ) * (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j) *
              (131 + max 1 ((D₀ : ℝ) ^ 2) + 3 * ((n : ℝ) ^ (-(0.065 : ℝ) * p.eta1))) :=
          mul_le_mul_of_nonneg_left (by linarith only [hDLe])
            (by have := egloEClock_pos p n j; positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hIn]) (by have := egloEClock_pos p n j; positivity))
          (egloSScale_pos (by omega : 2 ≤ n) m).le
      dsimp only [egloRSerrE, egloRSvarB, egloRSstepB, egloRSe1, egloRScCap, c_beta, D_r, card2] at hMono1 hMono2 hMonoEuMul ⊢
      linarith only [hMono1, hMono2, hMonoEuMul, hMono3])
  -- Show `rSHat` is IDENTICALLY equal to `hMain`'s `rFail`!
  have hRuleEq : rSHat = (fun k pref => ∃ r : EgloTripCharIdx p.R0 M_dir D₀ m, isLive r ∧ k.1 ≤ T_exit r ∧
      qDen r k.1 * (egloCS p q n * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m) <
        ∑ σ : Fin 2 × PaperBand1DirIdx p.R0 → Bool, |X r σ k pref|) := by
    funext k pref; apply propext
    refine exists_congr fun idx => and_congr_right fun _ => and_congr_right fun _ => ?_
    have hSumEq : (∑ σ : Fin 2 × PaperBand1DirIdx p.R0 → Bool, |X idx σ k pref|) =
        ∑ σ₂ : Band1StateSig p.R0, ∑ σ₃ : Band1StateSig p.R0,
          |egloSHat hn p.R0 M_dir RB2 D₀ hm (pref (Fin.last k.1)) idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ₂ σ₃ idx.2.1 idx.2.2 -
           egloTSHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k pref idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ₂ σ₃ idx.2.1 idx.2.2| := by
      rw [← (prod2SigEquiv p.R0).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ₂ _ => Finset.sum_congr rfl fun σ₃ _ => ?_
      dsimp only [X]; rw [egloSOpenWt_eq_egloSHat]; rfl
    rw [hSumEq]
  rw [hRuleEq]
  refine le_trans hMain ?_
  have hCard := card_egloTripCharIdx_le p.R0 M_dir D₀ m
  have hmSq : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hMLeN) 2
  have hCardN : (Fintype.card (EgloTripCharIdx p.R0 M_dir D₀ m) : ℝ) ≤
      (2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)) * ((n : ℝ) ^ 2) :=
    le_trans hCard (by
      have h1 := mul_le_mul_of_nonneg_left hmSq
        (show 0 ≤ 2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3) by positivity)
      linarith only [h1, show 2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3 * (m : ℝ) ^ 2) =
        2 * (D₀ : ℝ) ^ 2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3 * (m : ℝ) ^ 2 by ring])
  unfold egloRSSHatTailBound
  refine add_le_add ?_ ?_
  · change 2 * (Fintype.card (EgloTripCharIdx p.R0 M_dir D₀ m) : ℝ) *
        (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ) * Real.exp (-R_F) ≤
      (2 * (2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)) *
        (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) * ((n : ℝ) ^ 2) * Real.exp (-R_F)
    have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCardN (by norm_num : (0 : ℝ) ≤ 2))
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool))) (Real.exp_pos (-R_F)).le)
    linarith only [hM, show 2 * (Fintype.card (EgloTripCharIdx p.R0 M_dir D₀ m) : ℝ) *
        (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ) * Real.exp (-R_F) =
        (2 * (Fintype.card (EgloTripCharIdx p.R0 M_dir D₀ m) : ℝ)) *
          ((Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ) * Real.exp (-R_F)) by ring,
      show 2 * ((2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)) * ((n : ℝ) ^ 2)) *
          ((Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ) * Real.exp (-R_F)) =
        (2 * (2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)) *
          (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) * ((n : ℝ) ^ 2) * Real.exp (-R_F) by ring]
  · have hNp : (N : ℝ) * p_bad_S ≤ 8 * (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
      dsimp only [p_bad_S]
      have h1 := mul_le_mul_of_nonneg_right hNLe2n (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.exp_pos (-((Real.log (n : ℝ)) ^ 2))).le)
      linarith only [h1, show 2 * (n : ℝ) * (4 * Real.exp (-((Real.log (n : ℝ)) ^ 2))) =
        8 * (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) by ring]
    have hM := mul_le_mul (mul_le_mul_of_nonneg_right hCardN (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool))))
      hNp (by dsimp only [p_bad_S]; positivity) (by positivity)
    linarith only [hM, show ((2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)) * ((n : ℝ) ^ 2) *
        (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) * (8 * (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) =
      (8 * (2 * ((D₀ : ℝ) ^ 2) * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) ^ 3)) *
        (Fintype.card (Fin 2 × PaperBand1DirIdx p.R0 → Bool) : ℝ)) * ((n : ℝ) ^ 3) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) by ring]

/-! ### 6. Master 7-Component Assembly (`concretePaperSpecFull_egloRSWithOsc_tail_discharged`) -/

set_option maxHeartbeats 1200000 in
/-- **MASTER DISCHARGED `ruleGloEgloRSWithOsc` FIRST-FAILURE TAIL**:
    Combines ALL 7 discharged sub-tails (`ruleExtBand1LiveOpen`, `ruleExtBand2CornerGrazingLive`,
    `ruleGloOscWeight`, `ruleGloEgloR`, `ruleGloEgloS`, `ruleGloEgloRHat`, `ruleGloEgloSHat`)
    into a single vanishing bound `egloRSWithOscTailBound certScheduleBaseActual M_dir D₀ n → 0`
    directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`! -/
theorem concretePaperSpecFull_egloRSWithOsc_tail_discharged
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
    ∃ N_RS : ℕ, 3 ≤ N_RS ∧ ∀ n ≥ N_RS, ∀ (hn3 : 3 ≤ n),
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
        let rRS := ruleGloEgloRSWithOsc p hn M_dir RB2 D₀ (egloCR n) (egloCS p q n)
        μ.probOf (fun ω => prefixStop rRS ω ≤ N ∧ prefixStop rRS ω ≤ prefixStop rStop ω) ≤
          egloRSWithOscTailBound p M_dir D₀ n := by
  intro p
  obtain ⟨c_cell, C_area, hcCellPos, hCarea, N_cal, hNcal3, hCal⟩ :=
    exists_N_egloRS_base_calibrations hM hDiv80k hD₀ hMSize q hNqSl3 hQSlLive C_stk hCstk A_stk
  obtain ⟨N_oscW, _, hOscW⟩ :=
    concretePaperSpecFull_oscWeight_tail_discharged hM hDiv80k hD₀ hMSize q hNqSl3 hQSlLive C_stk hCstk A_stk
  obtain ⟨N_R, _, hRcal⟩ := exists_N_egloRS_R_calibrations hM hD₀ q hcCellPos hCstk A_stk
  obtain ⟨N_S, _, hScal⟩ := exists_N_egloRS_S_calibrations hM hD₀ q hcCellPos hCarea hCstk A_stk
  let N_RS : ℕ := max N_cal (max N_oscW (max N_R N_S))
  refine ⟨N_RS, le_trans hNcal3 (le_max_left _ _), fun n hnGe hn3 => ?_⟩
  have hn : 0 < n := by omega
  have hnCal : N_cal ≤ n := le_trans (le_max_left _ _) hnGe
  have hnOscW : N_oscW ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)
  have hnR : N_R ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hnS : N_S ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  rcases hCal n hnCal hn with ⟨hBase1, hBase2, hBase3, hOscN⟩
  rcases hBase1 with ⟨hRB2Pos, hRB2GeR0, hRB2LeN, hRB2Lo, hRB2Hi, hLogGe2, hmPos, hMLeN,
    hMGePow, hMLe2Pow, hScaleLe4, hScaleRatio, hnSize, hLipHalf⟩
  rcases hBase2 with ⟨hQSlN, hActN, hTgtLt1, hLineSum, hGeomN, hAreaN, hScaleSumN, hBetaLo, hTolCalN⟩
  rcases hBase3 with ⟨hGrazN, hPairCap, ⟨hδYHalf, hδYLeLog, hEpsSqLe1, hEps1Le1⟩,
    ⟨hDel3, hPthinLe1, hB1Sub, hB2Sub, hMvSub, hInvLogQ⟩⟩
  have hPre : 1 ≤ Nat.floor ((n : ℝ) ^ p.eta1) ∧
      (n : ℝ) ^ p.eta1 / 2 ≤ ((Nat.floor ((n : ℝ) ^ p.eta1) : ℕ) : ℝ) ∧
      ((Nat.floor ((n : ℝ) ^ p.eta1) : ℕ) : ℝ) ≤ (n : ℝ) ^ p.eta1 ∧
      (2 : ℝ) ≤ Real.log (n : ℝ) ∧
      (n : ℝ) ^ (p.eta1 / 3) ≤ (egloMicroGridM p n : ℝ) ∧
      (egloMicroGridM p n : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) ∧
      egloMicroGridM p n ≤ n ∧
      egloScaleB n (egloMicroGridM p n) ≤ 4 * ((n : ℝ) ^ 2) ∧
      egloScaleB n (egloMicroGridM p n) ≤ 2 * (((n / egloMicroGridM p n) ^ 2 : ℕ) : ℝ) :=
    ⟨hRB2Pos, hRB2Lo, hRB2Hi, hLogGe2, hMGePow, hMLe2Pow, hMLeN, hScaleLe4, hScaleRatio⟩
  rcases hRcal n hnR hPre with ⟨hRate1, hBdyCalR, hInitRHat, hBiasR, hRatioR, hDriftR⟩
  rcases hScal n hnS hPre with ⟨hRate2, hBdyCalS, hBiasS, hRatioS, hDriftS⟩
  intro hn' N RB2 spec μ rExtExtra rStop hCovCore hCovExt hCovQ hCovQHat hCovRS hStk rRS
  have hTol1 : 0 < 1 - certGloCoreRelTol := by linarith only [certGloCoreRelTol_le_quarter]
  have hPairCapB1 :
      let c_qRef_eff : ℝ := (1 - certGloCoreRelTol) * c_cell
      let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
      let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
      (N : ℝ) * (((extMomentOrder n : ℝ) ^ 2) * ((2 + M_4cyc) / Q_min)) ≤ 1 := by
    have hPcolNN : (0 : ℝ) ≤ ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 32) / c_cell) *
        ((n : ℝ) / ((RB2 : ℝ) * ((n : ℝ) ^ 2))) +
      ((2 * (2 / (1 - certGloCoreRelTol)) * 165000 * 16) / ((1 - certGloCoreRelTol) * c_cell)) *
        ((extMomentOrder n : ℝ) / ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) := by positivity
    refine le_trans ?_ hPairCap
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith only [hPcolNN]) (sq_nonneg _)) (Nat.cast_nonneg _)
  have hT1 := concretePaperSpecFull_band1LiveOpen_tail_discharged hn3 hcCellPos hCstk A_stk
    rExtExtra rStop hCovCore hCovExt hStk hRB2GeR0 hLipHalf
    (fun k hk c hc => ⟨(hActN k hk c hc).2.1, (hActN k hk c hc).2.2⟩)
    hPairCapB1 hδYHalf hPthinLe1
  have hT2 := concretePaperSpecFull_band2CornerGrazingLive_tail_discharged hn3 hcCellPos hCstk A_stk
    rExtExtra rStop hCovCore hCovExt hStk hRB2Pos hRB2GeR0 hRB2LeN hLipHalf hActN hPairCap hδYHalf hPthinLe1
  have hT3 := hOscW n hnOscW hn3 rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk
  have hOsc3N : ∀ (c₁ c₂ : PaperRefinedCell p.R0) (B₃ : MicroSubCell p.R0 (egloMicroGridM p n)),
      ∀ v ∈ microSubCellPts hn p.R0 M_dir (egloMicroGridM_pos p n) B₃,
        |(band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) -
          egloT3 hn p.R0 M_dir RB2 (egloMicroGridM_pos p n) c₁ c₂ B₃| ≤
          (n : ℝ) ^ (-(0.065 : ℝ) * p.eta1) * ((n : ℝ) ^ (2 : ℕ)) * Real.log (n : ℝ) :=
    fun c₁ c₂ B₃ => (hOscN c₁ c₂ B₃).2.2.2
  have hT4 := concretePaperSpecFull_egloR_tail_discharged hn3 hM hDiv80k hD₀ hMSize q hcCellPos hCstk A_stk
    rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk
    hRB2Pos hRB2GeR0 hRB2LeN hRB2Lo hLogGe2 hMLe2Pow hMLeN hScaleLe4 hScaleRatio hnSize
    hQSlN hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN hδYLeLog hEpsSqLe1 hEps1Le1 hDel3 hPthinLe1
    hB1Sub hB2Sub hMvSub hInvLogQ hScaleSumN hOsc3N hRate1 hBdyCalR hBiasR hRatioR hDriftR
  have hT5 := concretePaperSpecFull_egloS_tail_discharged hn3 hM hDiv80k hD₀ hMSize q hcCellPos hCarea hCstk A_stk
    rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk
    hRB2Pos hRB2GeR0 hRB2LeN hRB2Lo hLogGe2 hMLe2Pow hMLeN hScaleLe4 hScaleRatio hnSize
    hQSlN hActN hTgtLt1 hLineSum hGeomN hAreaN hBetaLo hGrazN hTolCalN hδYLeLog hEpsSqLe1 hEps1Le1 hDel3 hPthinLe1
    hB1Sub hB2Sub hMvSub hInvLogQ hScaleSumN hOsc3N hRate2 hBdyCalS hBiasS hRatioS hDriftS
  have hT6 := concretePaperSpecFull_egloRHat_tail_discharged hn3 hM hDiv80k hD₀ hMSize q hcCellPos hCstk A_stk
    rExtExtra rStop hCovCore hCovExt hCovQ hCovRS hStk
    hRB2Pos hRB2GeR0 hRB2LeN hRB2Lo hLogGe2 hMLe2Pow hMLeN hScaleLe4 hScaleRatio hnSize
    hQSlN hActN hTgtLt1 hLineSum hGeomN hGrazN hTolCalN hδYLeLog hEpsSqLe1 hEps1Le1 hDel3 hPthinLe1
    hB1Sub hB2Sub hMvSub hInvLogQ hScaleSumN hOsc3N hRate1 hBdyCalR hInitRHat hBiasR hRatioR hDriftR
  have hT7 := concretePaperSpecFull_egloSHat_tail_discharged hn3 hM hDiv80k hD₀ hMSize q hcCellPos hCarea hCstk A_stk
    rExtExtra rStop hCovCore hCovExt hCovQ hCovQHat hCovRS hStk
    hRB2Pos hRB2GeR0 hRB2LeN hRB2Lo hLogGe2 hMLe2Pow hMLeN hScaleLe4 hScaleRatio hnSize
    hQSlN hActN hTgtLt1 hLineSum hGeomN hAreaN hBetaLo hGrazN hTolCalN hδYLeLog hEpsSqLe1 hEps1Le1 hDel3 hPthinLe1
    hB1Sub hB2Sub hMvSub hInvLogQ hScaleSumN hOsc3N hRate2 hBdyCalS hBiasS hRatioS hDriftS
  -- Combine all 7 sub-tails via 6 applications of `probOf_prefixStop_or_firstFailure_le`!
  let rB1 := ruleExtBand1LiveOpen hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let rGrz := ruleExtBand2CornerGrazingLive hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let rOsc := ruleGloOscWeight p hn M_dir RB2 D₀
  let rR := ruleGloEgloR p hn M_dir RB2 (egloCR n)
  let rS := ruleGloEgloS p hn M_dir RB2 (egloCS p q n)
  let rRHat := ruleGloEgloRHat p hn M_dir RB2 D₀ (egloCR n)
  let rSHat := ruleGloEgloSHat p hn M_dir RB2 D₀ (egloCS p q n)
  have hU1 := probOf_prefixStop_or_firstFailure_le μ (orFailureRule rB1 rGrz)
    (orFailureRule rOsc (orFailureRule rR (orFailureRule rS (orFailureRule rRHat rSHat)))) rStop
  have hU2 := probOf_prefixStop_or_firstFailure_le μ rB1 rGrz rStop
  have hU3 := probOf_prefixStop_or_firstFailure_le μ rOsc
    (orFailureRule rR (orFailureRule rS (orFailureRule rRHat rSHat))) rStop
  have hU4 := probOf_prefixStop_or_firstFailure_le μ rR
    (orFailureRule rS (orFailureRule rRHat rSHat)) rStop
  have hU5 := probOf_prefixStop_or_firstFailure_le μ rS (orFailureRule rRHat rSHat) rStop
  have hU6 := probOf_prefixStop_or_firstFailure_le μ rRHat rSHat rStop
  change μ.probOf (fun ω =>
      prefixStop (orFailureRule (orFailureRule rB1 rGrz)
        (orFailureRule rOsc (orFailureRule rR (orFailureRule rS (orFailureRule rRHat rSHat))))) ω ≤ N ∧
      prefixStop (orFailureRule (orFailureRule rB1 rGrz)
        (orFailureRule rOsc (orFailureRule rR (orFailureRule rS (orFailureRule rRHat rSHat))))) ω ≤ prefixStop rStop ω) ≤ _
  unfold egloRSWithOscTailBound
  linarith only [hU1, hU2, hU3, hU4, hU5, hU6, hT1, hT2, hT3, hT4, hT5, hT6, hT7]

end NoThreeInLine.Closure
