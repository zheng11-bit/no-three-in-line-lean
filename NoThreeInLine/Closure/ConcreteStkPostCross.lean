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
import NoThreeInLine.Closure.ConcreteStkDrift
import NoThreeInLine.Closure.ConcreteConFinalDischarge
import NoThreeInLine.Closure.ConcreteStkCharEnergyDischarge
import NoThreeInLine.Closure.ConcreteStkFinalTrack
import NoThreeInLine.Closure.ConcreteStkPostCalibration
namespace NoThreeInLine.Closure

set_option maxRecDepth 131072
attribute [local implicit_reducible] StkResIdx.pathLen

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM


set_option maxHeartbeats 2600000

/-! ### 4. Unified Single-Index Post-Activation Freedman Engine (`probOf_stkResPost_single_cross_le`) -/

private lemma stkResBoundAt_apply_good {n : ℕ} {hn : 0 < n} {M_dir RB2 m_micro D₀ M_stk : ℕ}
    {hm : 0 < m_micro} {C_stk : ℝ} {k : ℕ}
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hB : StkResBoundAt hn M_dir RB2 m_micro D₀ M_stk hm C_stk k st)
    (r' : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hG' : IsGoodStkIdx r') (hNR' : ¬ stkResRetired r' k st) :
    stkResRawCount hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r' st ≤
      C_stk * stkResVScale hn M_dir RB2 hm D₀ M_stk r' k :=
  hB r' hG'.2 (fun hIn => hNR' (Or.inl hIn)) fun i hi =>
    ⟨by_contra fun hDead => hNR' (Or.inr ⟨i, hi, Or.inl hDead⟩),
      not_lt.mp fun hLt => hNR' (Or.inr ⟨i, hi, Or.inr hLt⟩)⟩

private lemma stkFinal_freedman_exp {W B ν J Q l : ℝ} (hW : 0 < W) (hB : 0 < B)
    (hν : 0 < ν) (hb : B ≤ J * W) (hhalf : B ≤ (1 / 2 : ℝ) * W)
    (hv : ν ≤ Q * W ^ 2) (hc : 8 * l ^ 2 * (Q + J / 3) ≤ 1) :
    Real.exp (-((W-B)^2 / (2 * (ν + (W-B)*B / 3)))) ≤ Real.exp (-(l^2)) := by
  have hs : W / 2 ≤ W - B := by linarith
  have hs0 : 0 ≤ W - B := (div_nonneg hW.le (by norm_num : (0 : ℝ) ≤ 2)).trans hs
  have hd : 0 < 2 * (ν + (W-B)*B / 3) :=
    mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hν (div_nonneg (mul_nonneg hs0 hB.le) (by norm_num)))
  apply Real.exp_le_exp.mpr
  rw [neg_le_neg_iff, le_div_iff₀ hd]
  have hwb : (W-B)*B ≤ J * W^2 := calc
    (W-B)*B ≤ W*B := mul_le_mul_of_nonneg_right (sub_le_self _ hB.le) hB.le
    _ ≤ W * (J * W) := mul_le_mul_of_nonneg_left hb hW.le
    _ = _ := by ring
  have hd' : 2 * (ν + (W-B)*B / 3) ≤ 2 * (Q + J / 3) * W ^ 2 := by
    linarith only [hwb, hv]
  linarith only [mul_le_mul_of_nonneg_left hd' (sq_nonneg l),
    mul_le_mul_of_nonneg_right hc (sq_nonneg W),
    pow_le_pow_left₀ (div_nonneg hW.le (by norm_num : (0 : ℝ) ≤ 2)) hs 2]

set_option maxHeartbeats 42000000 in
/-- **UNIFIED SINGLE-INDEX POST-ACTIVATION FREEDMAN DISCHARGE FOR `E_stk` (`probOf_stkResPost_single_cross_le`)**:
    For EVERY good macro-tail `r : StkResIdx` (`1 ≤ r.pathLen ≤ p.Mstk`) with live non-root placed slots
    and BOTH signs `sgn ∈ {true, false}`, dispatches:
    - `r.len.1 + 1 < p.Mstk` via `stkResDev_simple_leaf_b3Res_le`, and
    - `r.len.1 + 1 = p.Mstk` via `stkResDev_outer_leaf_b3Res_le` (using `hP18All` and two-sided `ConTrackAt`
      at `M = p.Mstk - 1`),
    into `stopped_criticalWindow_trunc_freedman_single`, yielding crossing probability
    `≤ 4 * N * exp(-(ln n)^2)`! -/
theorem probOf_stkResPost_single_cross_le
    {M_dir D₀ N_arith : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir) (hD₀ : 0 < D₀)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (hCgeo : stkCgeoMin q.D q.hD_pos ≤ q.Cgeo)
    (hNumCells : (paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card ≤ q.numCells)
    {ε_arith : ℝ} (hε0 : 0 ≤ ε_arith) (hεLe : ε_arith ≤ stkOuterEpsArithMax q M_dir)
    (hP18All : ∀ n ≥ N_arith,
      ∀ (c_v : Fin 17 → PaperRefinedCell certScheduleBaseActual.R0)
        (c_m : Fin 18 → PaperRefinedCell certScheduleBaseActual.R0),
        (∀ j, c_v j ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir) →
        (∀ j, c_m j ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir) →
      ∀ (x z z' : Fin n × Fin n), x ≠ z → x ≠ z' →
        (D₀ : ℤ) ∣ (z.1.1 : ℤ) - (z'.1.1 : ℤ) → (D₀ : ℤ) ∣ (z.2.1 : ℤ) - (z'.2.1 : ℤ) →
        |(((z.1.1 : ℤ) - (z'.1.1 : ℤ) : ℤ) : ℝ)| ≤ 4 * (n : ℝ) ^ (1 - certScheduleBaseActual.eta1 / 3) →
        |(((z.2.1 : ℤ) - (z'.2.1 : ℤ) : ℤ) : ℝ)| ≤ 4 * (n : ℝ) ^ (1 - certScheduleBaseActual.eta1 / 3) →
      |stripPolyPathCount certScheduleBaseActual.R0 ((n : ℝ) ^ certScheduleBaseActual.eta1)
          (fun j => paperRefinedStripPoly certScheduleBaseActual.R0 M_dir hM (c_v j))
          (fun j => paperRefinedStripPoly certScheduleBaseActual.R0 M_dir hM (c_m j)) x z -
        stripPolyPathCount certScheduleBaseActual.R0 ((n : ℝ) ^ certScheduleBaseActual.eta1)
          (fun j => paperRefinedStripPoly certScheduleBaseActual.R0 M_dir hM (c_v j))
          (fun j => paperRefinedStripPoly certScheduleBaseActual.R0 M_dir hM (c_m j)) x z'| ≤
        ε_arith * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 18 / ((n : ℝ) ^ 2))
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
    ∃ N_post : ℕ, 100 ≤ N_post ∧ ∀ n ≥ N_post, ∀ (hn3 : 3 ≤ n),
      let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let R_bdy := Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      ∀ (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloFullActual hn M_dir RB2 D₀ q k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtActual hn p.R0 M_dir RB2 p.C0 p.eta1 rExtExtra k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleConFullActual hn M_dir RB2 R_bdy m_micro D₀ hm q k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleStkFullActual hn M_dir RB2 D₀ q k pref) →
        (∀ k pref, ¬ rStop k pref →
          HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k.1 (pref (Fin.last k.1)) ∧
          PreExtBoundAt hn M_dir RB2 k.1 (pref (Fin.last k.1))) →
        ∀ (r : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk) (sgn : Bool),
          IsGoodStkIdx r →
          (∀ i ∈ r.template.nonRootPlacedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i))) →
          let Z := fun (_ : Unit) => stkResPostZProc q hn M_dir RB2 hm D₀ p.Mstk r sgn
          μ.probOf (fun ω =>
              ∃ k ≤ N, stkResKAct (N := N) q r < k ∧ k ≤ prefixStop rStop ω ∧ 0 ≤ liftPrefixProc Z () k ω) ≤
            4 * (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ (2 : ℕ))) := by
  intro p
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let C_con : ℝ := (330000 : ℝ) ^ p.Mstk + 2
  let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * D) * C_con
  let C_stk_all : ℝ := (9000000 : ℝ) ^ p.Mstk
  let C_stk : ℝ := stkDepth1EgloConst M_dir q
  have hCstk0 : 0 ≤ C_stk := stkDepth1EgloConst_nonneg M_dir q
  have hCstk1_0 : 0 ≤ C_stk1 := by dsimp [C_stk1, C_con]; positivity
  have hCstkAll_1 : 1 ≤ C_stk_all := by dsimp only [C_stk_all]; exact one_le_pow₀ (by norm_num)
  have hCstkAll_0 : 0 ≤ C_stk_all := zero_le_one.trans hCstkAll_1
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hEtaTiny : p.eta1 ≤ (1 / 100 : ℝ) * certEps0 := by
    have h1 := (le_mul_of_one_le_left p.eta1_pos.le
      (le_trans (by norm_num : (1 : ℝ) ≤ 400) p.C3_ge_400)).trans p.C3_mul_eta1_le
    change p.eta1 ≤ (0.01 : ℝ) * certEps0 at h1
    exact h1.trans_eq (by norm_num)
  obtain ⟨N_det, _, hDet⟩ := exists_N_gloFull_deterministic (D₀ := D₀) hM hDiv80k hMSize q hNqSl3 hQSlLive
  obtain ⟨N_core, _, hCoreCal⟩ := exists_N_gloCore_calibration_gen p certScheduleBaseActual_T le_rfl hM hDiv80k hMSize q
  obtain ⟨c_cell, hcCellPos, N_base, _, hBase⟩ := exists_N_band2_base_invariants p.R0 M_dir p.R0_pos hM hDiv80k hMSize
    p.C0_pos.le p.eta1_pos.le hNqSl3 (fun n hnGe hn c hcLive k hkN hkEx => by
      simpa only [certScheduleBaseActual_uMax] using hQSlLive n hnGe hn c hcLive k hkN hkEx)
  obtain ⟨_, _, N_cal4, _, _, _, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨N_area, _, hAreaCert⟩ := exists_N_certAreaErrConst hM
  obtain ⟨N_ext, _, hExt⟩ := stkTrackAt_and_depth1_of_not_stkFullActual hM hDiv80k hMSize q hQD
  obtain ⟨N_eglo, _, hEglo⟩ := egloRSDepth1StkBound_of_not_stkFullActual hM hDiv80k hMSize q hQD hNqSl3 hQSlLive
  obtain ⟨C_step, N_step, hCstep0, _, hStepAll⟩ := stkResBarrierExact_and_vRef_step_bounds q hQD M_dir hM hDiv80k hMSize
  obtain ⟨N_outer, _, hOuter⟩ := stkResDev_outer_leaf_b3Res_le q hQD hM hDiv80k hMSize hD₀ hε0 hεLe hCstk1_0 hCstkAll_0 hP18All
  obtain ⟨N_cal, _, hCJPos0, hCQPos0, hCal⟩ := exists_N_stkPost_calibrations hM hDiv80k hMSize q hCstk0 hcCellPos hCstep0 8
  -- Grazing calibration thresholds (`hCalGraz`):
  have hOneSubTolPos : 0 < (1 - certGloCoreRelTol) * c_cell := by
    exact mul_pos (sub_pos.mpr (lt_of_le_of_lt certGloCoreRelTol_le_quarter (by norm_num))) hcCellPos
  obtain ⟨N_g1, _, hNg1⟩ := exists_N_const_le_rpow (C := 48 / ((1 - certGloCoreRelTol) * c_cell))
    (δ := (9 / 100000 : ℝ) * certEps0) (mul_pos (by norm_num) hEpsPos)
  obtain ⟨N_g2, _, hNg2⟩ := exists_N_const_mul_log_pow_le_rpow (C := 48 / ((1 - certGloCoreRelTol) * c_cell))
    (δ := (8601 / 10000 : ℝ) * certEps0) (mul_pos (by norm_num) hEpsPos) 2
  obtain ⟨N_g3, _, hNg3⟩ := exists_N_const_le_rpow
    (C := (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) / 0.40)
    (δ := (999 / 10000 : ℝ) * certEps0 - p.eta1) (by linarith only [hEtaTiny,hEpsPos])
  let N_post : ℕ :=
    max (max (max (max 100 N_qSl) (max N_det (max N_core N_base)))
             (max (max N_cal4 N_area) (max N_ext N_eglo)))
        (max (max (max N_step N_outer) N_cal) (max N_g1 (max N_g2 N_g3)))
  have h100_le : 100 ≤ N_post := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨N_post, h100_le, ?_⟩
  intro n hnGe hn3 hn N m_micro hm RB2 R_bdy spec μ
      rExtExtra rStop hCovGlo hCovExt hCovCon hCovStk hCovAux r sgn hGood hPlLive Z
  have hn100 : 100 ≤ n := le_trans h100_le hnGe
  have hn8 : 8 ≤ n := le_trans (by decide : 8 ≤ 100) hn100
  have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 3) hn3
  have hnQSl : N_qSl ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hnGe
  have hnDet : N_det ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hnGe
  have hnCore : N_core ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))) hnGe
  have hnBase : N_base ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))) hnGe
  have hnCal4 : N_cal4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hnGe
  have hnArea : N_area ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hnGe
  have hnExt : N_ext ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hnGe
  have hnEglo : N_eglo ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hnGe
  have hnStep : N_step ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hnGe
  have hnOuter : N_outer ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hnGe
  have hnCal : N_cal ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hnGe
  have hnG1 : N_g1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hnGe
  have hnG2 : N_g2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hnGe
  have hnG3 : N_g3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hnGe
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hLogGe1
  have hLogDivN0 := div_nonneg hLogPos.le hnPos.le
  have hUMaxPos : 0 < p.uMax := zero_lt_one.trans_le p.huMax_ge1
  -- Unpack deterministic calibrations:
  rcases hCoreCal n hnCore hn with ⟨hScaleSum, _, _⟩
  rcases hBase n hnBase hn with ⟨_, hActBase, hTgtLt1, _, hGeomAll⟩
  rcases hCal4 n hnCal4 hn with
    ⟨hR0RB2, hRB2_1, hRB2LeR, hRLeN, hmRB2LeN, _, hRB2Bound, _, _, hMomMicro, hMomBdy, _,
     hnSize, _⟩
  rcases hCal n hnCal with
    ⟨hRB2Half, hmLeRB2, hRB2Ge4, hMicro2RB2CubeEps, hEpsHalf, hCdeltaQ, hK1Sm, hK2Sm,
     hThinRB2, hLogNRB2, hThinLe1, hCstk1Le, hDetRate, hDetQV, hCalJ, hMarginCal, hFreedCal⟩
  have hRB2Pos : 0 < RB2 := hRB2_1
  have hRB2RealPos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2Pos
  have hMicroGe1 : (1 : ℝ) ≤ (m_micro : ℝ) := by exact_mod_cast hm
  have hRB2Ge1R : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2_1
  have hMicro2RB2SqEps : ((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) ^ 2) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) := by
    calc ((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) ^ 2)
        ≤ ((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) ^ 2) * (RB2 : ℝ) := le_mul_of_one_le_right (by positivity) hRB2Ge1R
      _ = ((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) ^ 3) := by ring
      _ ≤ _ := hMicro2RB2CubeEps
  have hMicro2RB2Eps : ((m_micro : ℝ) ^ 2) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) := by
    calc ((m_micro : ℝ) ^ 2) * (RB2 : ℝ)
        ≤ ((m_micro : ℝ) ^ 2) * (RB2 : ℝ) * (RB2 : ℝ) := le_mul_of_one_le_right (by positivity) hRB2Ge1R
      _ = ((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) ^ 2) := by ring
      _ ≤ _ := hMicro2RB2SqEps
  have hMicroRB2Eps : (m_micro : ℝ) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) := by
    calc (m_micro : ℝ) * (RB2 : ℝ)
        ≤ (m_micro : ℝ) * (RB2 : ℝ) * (m_micro : ℝ) := le_mul_of_one_le_right (by positivity) hMicroGe1
      _ = ((m_micro : ℝ) ^ 2) * (RB2 : ℝ) := by ring
      _ ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) := hMicro2RB2Eps
      _ ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith only [hEpsPos])
  have hRB2Eps : (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) :=
    le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hMicroGe1) hMicroRB2Eps
  have hmLeN : m_micro ≤ n := le_trans (Nat.le_mul_of_pos_right m_micro hRB2Pos) hmRB2LeN
  have hRB2Ratio : (n : ℝ) / (RB2 : ℝ) ≤ ((n / m_micro + 1 : ℕ) : ℝ) := by
    have h1 : (n : ℝ) / (RB2 : ℝ) ≤ (n : ℝ) / (m_micro : ℝ) :=
      div_le_div_of_nonneg_left hnPos.le (Nat.cast_pos.mpr hm) (by exact_mod_cast hmLeRB2)
    have h2 : (n : ℝ) / (m_micro : ℝ) ≤ ((n / m_micro + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
      have hNat : n ≤ (n / m_micro + 1) * m_micro := by
        have hEq := Nat.div_add_mod n m_micro
        have hLt := Nat.mod_lt n hm
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / m_micro)]
        exact Nat.le_trans hEq.ge (Nat.add_le_add_left hLt.le _)
      exact_mod_cast hNat
    exact le_trans h1 h2
  have hScaleRatio : egloScaleB n m_micro ≤ 2 * (((n / m_micro) ^ 2 : ℕ) : ℝ) := by
    unfold egloScaleB
    have hDiv4 : 4 ≤ n / m_micro := by
      have h4m : 4 * m_micro ≤ n := le_trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left m_micro hRB2Ge4) hmRB2LeN
      exact (Nat.le_div_iff_mul_le hm).mpr h4m
    have hNat : (n / m_micro + 1) ^ 2 ≤ 2 * (n / m_micro) ^ 2 := by
      nlinarith only [hDiv4]
    exact_mod_cast hNat
  have hCover : ∀ u : Fin n × Fin n, paperRefinedCellOfPt hn p.R0 M_dir u ∈ paperRefinedCellFinset p.R0 M_dir :=
    fun u => paperRefinedCellOfPt_mem_finset hn p.R0 M_dir u
  have hAreaFinset := hAreaCert n hnArea hn
  have hAreaAll : ∀ c : PaperRefinedCell p.R0,
      (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
      0 < polyArea p.R0 M_dir c ∧
      |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) - 1| ≤
        certAreaErrConst M_dir / (n : ℝ) := fun c hcNE => by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcNE)
    have hcMem : c ∈ paperRefinedCellFinset p.R0 M_dir := by
      have hEq : paperRefinedCellOfPt hn p.R0 M_dir v = c := (Finset.mem_filter.mp hv).2
      rw [← hEq]; exact hCover v
    exact hAreaFinset c hcMem hcNE
  have hQSlLo : ∀ t ≤ N, ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
      t ≤ paperRefinedCellExitTick n p.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 t c := fun t htN c hcL htEx => by
    have h1 := hQSlLive n hnQSl hn c hcL t htN htEx
    have hEq : (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) =
        Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) := by
      rw [Real.rpow_def_of_pos hnPos]; congr 1; ring
    rw [hEq]; exact h1
  have hCalGraz :
      48 / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((9 / 100000 : ℝ) * certEps0) ∧
      16 * (extMomentOrder n : ℝ) / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) ∧
      (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) * (RB2 : ℝ) *
        ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) ≤ 0.40 := by
    refine ⟨hNg1 n hnG1, ?_, ?_⟩
    · have hMom3 : (extMomentOrder n : ℝ) ≤ 3 * (Real.log (n : ℝ)) ^ 2 := by
        have h1 := extMomentOrder_le_sq_log_add_two hn3
        have hSq1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ hLogGe1
        linarith only [h1, hSq1]
      calc 16 * (extMomentOrder n : ℝ) / ((1 - certGloCoreRelTol) * c_cell)
          ≤ 16 * (3 * (Real.log (n : ℝ)) ^ 2) / ((1 - certGloCoreRelTol) * c_cell) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMom3 (by norm_num)) hOneSubTolPos.le
        _ = (48 / ((1 - certGloCoreRelTol) * c_cell)) * (Real.log (n : ℝ)) ^ 2 := by ring
        _ ≤ (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) := hNg2 n hnG2
    · have hRB2Le : (RB2 : ℝ) ≤ (n : ℝ) ^ p.eta1 := Nat.floor_le (Real.rpow_nonneg hnPos.le _)
      have hG3 := hNg3 n hnG3
      have hProd : (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) * (n : ℝ) ^ p.eta1 *
            (n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0) ≤ 0.40 := by
        have hExp : (n : ℝ) ^ p.eta1 * (n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0) =
            ((n : ℝ) ^ ((999 / 10000 : ℝ) * certEps0 - p.eta1))⁻¹ := by
          rw [← Real.rpow_add hnPos, ← Real.rpow_neg hnPos.le]; congr 1; ring
        rw [mul_assoc, hExp, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
        exact ((div_le_iff₀ (by norm_num : (0 : ℝ) < 0.40)).mp hG3).trans_eq (mul_comm _ _)
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRB2Le (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
        (Real.rpow_nonneg hnPos.le _)) hProd
  -- Build `EgloRSDepth1StkBound` directly from `hCovStk`, `hCovGlo`, `hCovAux`!
  have hStkEglo : EgloRSDepth1StkBound hn3 M_dir RB2 D₀ C_stk 8 rStop :=
    hEglo n hnEglo hn3 D₀ rStop hCovStk
      (fun k pref hNS hQ => hCovGlo k pref hNS (Or.inl (Or.inr (Or.inr (Or.inl hQ)))))
      (fun k pref hNS => (hCovAux k pref hNS).2)
  -- Constants matching `ConcreteStkDrift`:
  set D_R : ℝ := (D : ℝ)
  set K_ref := (paperRefinedCellFinset p.R0 M_dir).card
  set K_op : ℕ := 2 * p.Mstk + 1
  set c_beta : ℝ := (0.225 * certEpsDir) ^ D
  set C_w : ℝ := max 64 C_stk1
  set C_gbT : ℝ := 64 * D_R + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
  set C_gb_stk : ℝ := (4160 + C_gbT) * (C_stk_all + 1) * C_w ^ p.Mstk
  set C_pt_stk : ℝ := 64 * (C_stk_all + 1) * C_w ^ p.Mstk
  set C_rawJ : ℝ :=
    (p.Mstk : ℝ) * (64 * (2 : ℝ) ^ (3 * D) * C_stk_all * C_w ^ p.Mstk) +
    (D_R + 2 * (D_R * (4 * (p.R0 : ℝ) + 1) * p.Cdir) + 1) * ((K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_w ^ p.Mstk)) +
    (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_gb_stk) +
    (2 * (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) + ((K_op : ℝ) + 1) * ((2 : ℝ) ^ (D * K_op) * C_pt_stk))
  set C_ex : ℝ := (320000 : ℝ) ^ p.Mstk
  set C_cv : ℝ := (q.Bstk : ℝ) ^ p.Mstk
  set C_deltaQ : ℝ := conPsiEff + certAlphaDiscStepLip + 1
  set C_lip_ref : ℝ := ((p.Mstk + K_op * D + K_op : ℕ) : ℝ) * (320001 : ℝ) ^ (p.Mstk + K_op * D + K_op) * (p.uMax + 1 + C_deltaQ)
  set C_lip_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) *
    ((3 + p.Mstk + 2 * K_op * D + K_op : ℕ) : ℝ) *
    ((320002 : ℝ) * Real.exp (conK1Post q)) ^ (3 + p.Mstk + 2 * K_op * D + K_op) *
    (2 * p.c0 + 2 * conK2Post q + (2 * conK1Post q + 1) * (p.uMax + 1) * 320002 * Real.exp (conK1Post q) + C_deltaQ)
  set C_det : ℝ := (1 + 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)) * C_lip_ref +
    C_cv * ((1 + 2 * p.c0) * C_lip_ref + 2 * C_lip_W)
  set C_J : ℝ := (1 + 25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) * C_rawJ + C_det
  set C_rate : ℝ := max 1 (max p.Cdir (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + 1))
  set C_Fpl : ℝ := (2 : ℝ) ^ (D * K_op) * C_stk_all
  set C_cre_pin : ℝ := 64 * (2 : ℝ) ^ (3 * D) * C_stk_all * C_w ^ p.Mstk
  set C_b1 : ℝ := (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_w ^ p.Mstk)
  set C_gb : ℝ := (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * ((4160 + C_gbT) * (C_stk_all + 1) * C_w ^ p.Mstk))
  set C_pt : ℝ := (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * (64 * (C_stk_all + 1) * C_w ^ p.Mstk))
  set C_rawQ : ℝ := 5 * (
    ((p.Mstk : ℝ) * C_cre_pin) * ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) +
    (D_R * C_b1) * ((K_op : ℝ) * D_R * C_rate * C_Fpl) +
    (C_b1 * ((K_op : ℝ) * D_R * C_rate * C_Fpl) + ((K_op : ℝ) * D_R * C_rate * C_Fpl) ^ 2) +
    C_gb * ((K_op : ℝ) * (D_R + 1) * C_rate * C_Fpl) +
    (C_pt * ((K_op : ℝ) * C_rate * C_Fpl) + ((K_op : ℝ) * C_rate * C_Fpl) ^ 2))
  set C_Q : ℝ := 3 * ((1 + (25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) ^ 2) * C_rawQ + C_det ^ 2)
  set Q_min : ℝ := (1 / 2 : ℝ) * c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
  set p_col_max : ℝ := (64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) +
    (64 / 3) * (extMomentOrder n : ℝ) / Q_min
  set M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
  set M_cone : ℝ := (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)
  set R1_max : ℝ := p.Cdir / (n : ℝ)
  set H_sl_max : ℝ := (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))
  set P_thin_max : ℝ := (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))
  set ε_area : ℝ := certAreaErrConst M_dir / (n : ℝ)
  set c_Q : ℝ := egloCQ p q n
  set L_mult : ℝ := (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)
  have hCcellPow0 : 0 ≤ c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) :=
    mul_nonneg hcCellPos.le (Real.rpow_nonneg hnPos.le _)
  have hQPos : 0 < Q_min :=
    mul_pos (mul_pos (by norm_num) hcCellPos) (Real.rpow_pos_of_pos hnPos _)
  have hCJPos : 0 < C_J := hCJPos0
  have hCQPos : 0 < C_Q := hCQPos0
  -- Effective stopping rule adding `ruleStateAborted` and `ruleZeroProbPrefix μ` (a.s. identical to `rStop`!):
  let rStopEff := orFailureRule (orFailureRule rStop ruleStateAborted) (ruleZeroProbPrefix μ)
  have hCovEmpty : ∀ k pref, ¬ rStop k pref → ¬ ruleGloOpenLower spec concreteEmptyThresh k pref :=
    fun k pref hNS => (hDet n hnDet hn k pref (hCovGlo k pref hNS)).2.1
  have hStopEqAS : ∀ ω, 0 < μ.prob ω → prefixStop rStopEff ω = prefixStop rStop ω := fun ω hProb => by
    dsimp only [rStopEff]
    rw [prefixStop_or_zeroProbPrefix_eq_of_prob_pos μ _ hProb,
        prefixStop_or_ruleStateAborted_eq_of_prob_pos spec rStop hCovEmpty ω hProb]
  have hProbTransfer : μ.probOf (fun ω => ∃ k ≤ N, stkResKAct (N := N) q r < k ∧ k ≤ prefixStop rStop ω ∧ 0 ≤ liftPrefixProc Z () k ω) =
      μ.probOf (fun ω => ∃ k ≤ N, stkResKAct (N := N) q r < k ∧ k ≤ prefixStop rStopEff ω ∧ 0 ≤ liftPrefixProc Z () k ω) :=
    probOf_congr_of_prob_pos μ fun ω hProb => by simp only [hStopEqAS ω hProb]
  rw [hProbTransfer]
  -- Per-`r` observable bad step predicate:
  let bad_r : ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → Prop := fun j ω =>
    if hj : j < N then
      fullThreeBandTrans spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) = 0 ∨
      conBadBand1Lines j hj ω ∨
      (¬ stkResRetired r j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) ∧ stkBadThinStep (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r j hj ω)
    else False
  -- State-level invariant extraction on any `j < N` and `ω` with `j < prefixStop rStopEff ω`:
  have hGoodAtJ : ∀ (j : ℕ) (hj : j < N) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
      j < prefixStop rStopEff ω →
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      let st := ω jF
      0 < prefixFiberProb μ jF (pathPrefix ω jF) ∧
      (∃ ω', pathPrefix ω' jF = pathPrefix ω jF ∧ 0 < μ.prob ω') ∧
      st.aborted = false ∧
      FullBand1Invariant spec st ∧
      StateInvariant j st.toProcessState ∧
      Disjoint st.openSet st.placed ∧
      (∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0) ∧
      (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
      (∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet → u ≠ v →
        RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
      (∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet → u ≠ v →
        ((allFourCycleMidpoints p.R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc) ∧
      (∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet → u ≠ v →
        RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
        ∀ d : PaperBand1DirIdx p.R0,
          let l := band1LineOfPtDir d u
          (((st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept) ∩ geometricBlocked st.placed v).card : ℝ) ≤ 1 + M_cone) ∧
      (∀ l : PaperBand1LineIdx n p.R0, (st.lineState l).1 < 2 →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate j l ∧
        spec.targetRate j l ≤ 1 ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1) ∧
      (∀ l : PaperBand1LineIdx n p.R0, spec.targetRate j l ≤ R1_max) ∧
      (∀ u ∈ st.openSet,
        band2DelProb spec j st u ≤ spec.hLowMax j ∧
        (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
        band2DelProb spec j st u + band3DelProb spec j st u ≤ H_sl_max ∧
        pThinOfState spec j st u ≤ P_thin_max) ∧
      (∀ u ∈ st.openSet,
        |band3DelProb spec j st u -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ))| ≤
          C_stk * (Real.log (n : ℝ)) ^ 8 * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j) ∧
      HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm j st ∧
      StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 j st ∧
      StkResBoundAt hn M_dir RB2 m_micro D₀ p.Mstk hm C_stk_all j st ∧
      StkTrackAt q hn M_dir RB2 m_micro D₀ hm j st ∧
      PreExtBoundAt hn M_dir RB2 j st ∧
      ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 jF (pathPrefix ω jF) ∧
      (∀ t : Fin (j + 1), ¬ ruleGloEgloQ p hn M_dir RB2 c_Q ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩
        (restrictPref (pathPrefix ω jF) (Nat.le_of_lt_succ t.2))) ∧
      (∀ t : Fin (j + 1), ¬ ruleGloEgloQHat p hn M_dir RB2 D₀ c_Q ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩
        (restrictPref (pathPrefix ω jF) (Nat.le_of_lt_succ t.2))) ∧
      ¬ ruleGloEgloS p hn M_dir RB2 (egloCS p q n) jF (pathPrefix ω jF) ∧
      ¬ ruleGloEgloSHat p hn M_dir RB2 D₀ (egloCS p q n) jF (pathPrefix ω jF) ∧
      ConTrackAt q hn M_dir RB2 R_bdy m_micro D₀ (p.Mstk - 1) hm true j st := by
    intro j hj ω hjLtEff jF st
    have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
    rcases exists_prob_pos_prefix_eq_of_lt_stop μ (orFailureRule rStop ruleStateAborted) hj.le hjLtEff with ⟨hFibJ, ω', hPrefEq, hProb'⟩
    have hStEq' : ω' jF = st := by have h := congrFun hPrefEq (Fin.last j); simpa [pathPrefix] using h
    have hNSAll : ∀ t : Fin (N + 1), (ht : t ≤ jF) →
        ¬ rStop t (fun i => pathPrefix ω jF ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp ht))⟩) :=
      fun t ht hR => by
        have hEq : (fun i : Fin (t.1 + 1) => pathPrefix ω jF ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp ht))⟩) =
            pathPrefix ω t := by funext i; rfl
        rw [hEq] at hR
        exact not_rule_of_lt_prefixStop rStopEff ω hjLtEff t (Fin.le_iff_val_le_val.mp ht) (Or.inl (Or.inl hR))
    have hNotEff : ¬ rStopEff jF (pathPrefix ω jF) := not_rule_of_lt_prefixStop rStopEff ω hjLtEff jF le_rfl
    have hNotStop : ¬ rStop jF (pathPrefix ω jF) := fun h => hNotEff (Or.inl (Or.inl h))
    have hNotAb : st.aborted = false := by
      have h1 : ¬ ruleStateAborted jF (pathPrefix ω jF) := fun h => hNotEff (Or.inl (Or.inr h))
      unfold ruleStateAborted at h1; rw [hPtJ] at h1; exact Bool.eq_false_iff.mpr h1
    have hLtStop' : j < prefixStop rStop ω' := by
      have hLtEff' : j < prefixStop rStopEff ω' :=
        (decide_eq_decide.mp (prefixStop_gt_isMeasurable hj.le rStopEff ω ω'
          (pathFiltration_hist_eq_of_pathPrefix_eq hj.le hPrefEq.symm))).mp hjLtEff
      rwa [hStopEqAS ω' hProb'] at hLtEff'
    rcases prefixFiberProb_pos_invariants hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 le_rfl hFibJ with
      ⟨_, hInvSt, hDisj, hInv1, _⟩
    rw [hPtJ] at hInvSt hDisj hInv1
    have hNotGlo := hCovGlo jF (pathPrefix ω jF) hNotStop
    have hNotExt := hCovExt jF (pathPrefix ω jF) hNotStop
    have hNotCon := hCovCon jF (pathPrefix ω jF) hNotStop
    have hAux := hCovAux jF (pathPrefix ω jF) hNotStop
    rcases hDet n hnDet hn jF (pathPrefix ω jF) hNotGlo with ⟨hNotCore, hNotEmpty, hNotSlack, _⟩
    have hNotMacro : ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) := fun h => hNotCore (Or.inl h)
    have hNotHS : ¬ ruleExtHighSlopeLineOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) := fun h => hNotExt (Or.inl h)
    have hNot4C : ¬ ruleExtFourCycle p.R0 jF (pathPrefix ω jF) := fun h => hNotExt (Or.inr (Or.inl (Or.inl h)))
    have hNotHaz : ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 jF (pathPrefix ω jF) := fun h => hNotExt (Or.inr (Or.inr (Or.inl h)))
    have hNotCone : ¬ ruleExtConeJump p.R0 jF (pathPrefix ω jF) := fun h => hNotExt (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hNotGrz : ¬ ruleExtBand2CornerGrazing hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
      fun h => hNotExt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hNotSub : ¬ ruleExtBand2SubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
      fun h => hNotExt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have hNotQAll : ∀ t : Fin (j + 1), ¬ ruleGloEgloQ p hn M_dir RB2 c_Q
        ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩
        (restrictPref (pathPrefix ω jF) (Nat.le_of_lt_succ t.2)) := fun t hQ => by
      let tF : Fin (N + 1) := ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩
      have hEq : restrictPref (pathPrefix ω jF) (Nat.le_of_lt_succ t.2) = pathPrefix ω tF := by funext i; rfl
      rw [hEq] at hQ
      exact hCovGlo tF (pathPrefix ω tF) (hNSAll tF (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ t.2))) (Or.inl (Or.inr (Or.inr (Or.inl hQ))))
    have hNotQHatAll : ∀ t : Fin (j + 1), ¬ ruleGloEgloQHat p hn M_dir RB2 D₀ c_Q
        ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩
        (restrictPref (pathPrefix ω jF) (Nat.le_of_lt_succ t.2)) := fun t hQH => by
      let tF : Fin (N + 1) := ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩
      have hEq : restrictPref (pathPrefix ω jF) (Nat.le_of_lt_succ t.2) = pathPrefix ω tF := by funext i; rfl
      rw [hEq] at hQH
      exact hCovGlo tF (pathPrefix ω tF) (hNSAll tF (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ t.2))) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hQH)))))
    have hNotS : ¬ ruleGloEgloS p hn M_dir RB2 (egloCS p q n) jF (pathPrefix ω jF) :=
      fun h => hNotGlo (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    have hNotSHat : ¬ ruleGloEgloSHat p hn M_dir RB2 D₀ (egloCS p q n) jF (pathPrefix ω jF) :=
      fun h => hNotGlo (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))
    have hNonempty : ∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0 := by
      intro c hc h0; apply hNotEmpty
      refine ⟨hj, c, hc, ?_⟩; rw [hPtJ, h0, Nat.cast_zero]; unfold concreteEmptyThresh; norm_num
    have hQGe : ∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ) := by
      intro c hc
      have hAbs : |((st.openSet ∩ spec.cellPts c).card : ℝ) -
          concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c| ≤
          certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c := by
        by_contra hGt; push Not at hGt; exact hNotMacro ⟨hj, c, hc, by rw [hPtJ]; exact hGt⟩
      have hQRefGe : c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c := by
        simpa only [p, certScheduleBaseActual_uMax] using (hActBase j hj c hc).2.1
      have hTolQ : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
      have hLo := (abs_le.mp hAbs).1
      dsimp only [Q_min]; nlinarith only [hLo, hQRefGe, hTolQ, hCcellPow0]
    have hColHit : ∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet → u ≠ v →
        RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (st.openSet ∩ primLinePts u v) ≤ p_col_max := by
      intro u v _ _ huv hHS
      have hC := not_ruleExtHighSlopeLineOpen_implies_colHit_le hn p.R0 M_dir RB2 hRB2Pos p.C0 165000 p.eta1
        hcCellPos hQPos jF hj (pathPrefix ω jF)
        (by simpa only [p, certScheduleBaseActual_uMax] using hNotCore) hNotHS
        (fun c hc => (hActBase j hj c hc).1)
        (fun c hc => by
          have h1 := (hActBase j hj c hc).2.1
          dsimp only [Q_min]; nlinarith only [h1, hCcellPow0])
        huv hHS
      dsimp only at hC; rw [hPtJ] at hC
      simpa only [p, spec, jF, p_col_max, certScheduleBaseActual_uMax] using hC
    have hM4 : ∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet → u ≠ v →
        ((allFourCycleMidpoints p.R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc := by
      intro u v _ _ huv; by_contra hGt; push Not at hGt; exact hNot4C ⟨u, v, huv, by rw [hPtJ]; exact hGt⟩
    have hCone : ∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet → u ≠ v →
        RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
        ∀ d : PaperBand1DirIdx p.R0,
          let l := band1LineOfPtDir d u
          (((st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept) ∩ geometricBlocked st.placed v).card : ℝ) ≤ 1 + M_cone := by
      intro u v _ hvO huv hHS d
      have hC := card_band1Line_geomBlocked_le_of_not_coneJump hR0RB2 hNotCone (by rw [hPtJ]; exact hvO) huv hHS d
      dsimp only at hC ⊢; rwa [hPtJ] at hC
    have hSlackAll : ∀ l : PaperBand1LineIdx n p.R0, (st.lineState l).1 < 2 →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate j l ∧
        spec.targetRate j l ≤ 1 ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1 := by
      intro l hlLt2
      have hHitLe : realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate j l := by
        by_contra hGt; push Not at hGt
        exact hNotSlack ⟨hj, l, by rw [hPtJ]; exact hlLt2, Or.inl (by rw [hPtJ]; exact hGt)⟩
      have hTgt : spec.targetRate j l < 1 := by simpa only [p, spec, RB2, certScheduleBaseActual_uMax] using hTgtLt1 j hj l
      exact ⟨hHitLe, hTgt.le, lt_of_le_of_lt hHitLe hTgt⟩
    have hR1Le : ∀ l : PaperBand1LineIdx n p.R0, spec.targetRate j l ≤ R1_max := fun l =>
      band1BlockTargetRate_le_Cdir_div_n hn hM hDiv80k hMSize hnSize hj.le l.dirIdx _
    have hB3Pt : ∀ u ∈ st.openSet,
        |band3DelProb spec j st u -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ))| ≤
          C_stk * (Real.log (n : ℝ)) ^ 8 * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j := fun u hu => by
      have h1 := hStkEglo.hB3Pt j hj ω' hLtStop' u (by rwa [hStEq'])
      rwa [hStEq'] at h1
    have hNotB2Line : ¬ ruleExtBand2LineBound (concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1)
        p.R0 RB2 ((21 / 10 : ℝ) * 165000) jF (pathPrefix ω jF) :=
      not_ruleExtBand2Parts_implies_not_ruleExtBand2LineBound hn3 p.R0 M_dir RB2 p.R0_pos hcCellPos hcCellPos
        hCalGraz hGeomAll
        (fun t ht c' hc' =>
          ⟨by unfold concreteQRef concreteQRefGen concreteQHatGen; rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (hActBase t ht c' hc').1 (Real.exp_pos _).le,
           (hActBase t ht c' hc').2.1⟩)
        (by simpa only [p, certScheduleBaseActual_uMax] using hNotMacro) hNotGrz hNotSub
    have hSlAll : ∀ u ∈ st.openSet,
        band2DelProb spec j st u ≤ spec.hLowMax j ∧
        (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
        band2DelProb spec j st u + band3DelProb spec j st u ≤ H_sl_max ∧
        pThinOfState spec j st u ≤ P_thin_max := by
      intro u hu
      have hB2Lt := not_ruleExtBand2_implies_band2DelProb_lt_hLowMax hn2 p.R0 M_dir RB2
        p.C0_pos (by norm_num : (0 : ℝ) < 165000) p.eta1_pos jF hj (pathPrefix ω jF) hNotB2Line hNotHaz u
      dsimp only at hB2Lt; rw [hPtJ] at hB2Lt
      have hB2Le : band2DelProb spec j st u ≤ spec.hLowMax j := by
        change band2DelProb (concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1) j st u ≤
          concreteHLowMax p.C0 p.uMax p.eta1 n j
        simpa only [p, jF, certScheduleBaseActual_uMax] using hB2Lt.le
      have hB2NN : 0 ≤ band2DelProb spec j st u := (realHitProb_bounds (spec.A_cur j) (spec.pCell j) _ _ (spec.hp0 j) (spec.hpSum j).le).1
      have hPSubLe : spec.pSub j u ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) := concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le u
      have hLowEq : spec.hLowMax j = 20 * p.C0 * p.uMax * p.eta1 * (Real.log (n : ℝ) / (n : ℝ)) := by
        change concreteHLowMax p.C0 p.uMax p.eta1 n j = _; unfold concreteHLowMax; ring
      have hLowPlusSub : spec.hLowMax j + spec.pSub j u ≤ P_thin_max := by
        dsimp only [P_thin_max]; rw [hLowEq,add_mul]; exact add_le_add le_rfl hPSubLe
      have hEHi : egloEClock p n j ≤ (n : ℝ) ^ (-(p.eta1 / 8)) :=
        (egloEClock_bounds p hn2 le_rfl hj.le).2.1
      have hB3ErrLe : C_stk * (Real.log (n : ℝ)) ^ 8 * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j ≤ Real.log (n : ℝ) / (n : ℝ) := by
        calc _ ≤ C_stk * (Real.log (n : ℝ)) ^ 8 * (Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (-(p.eta1 / 8)) :=
              mul_le_mul_of_nonneg_left hEHi (mul_nonneg (mul_nonneg hCstk0 (pow_nonneg hLogPos.le _)) hLogDivN0)
          _ = (C_stk * (Real.log (n : ℝ)) ^ 8 * (n : ℝ) ^ (-(p.eta1 / 8))) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
          _ ≤ 1 * (Real.log (n : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right hCstk1Le hLogDivN0
          _ = _ := one_mul _
      have hDerivLe := concreteAlphaDiscDerivGen_le_const hn3 p.R0 M_dir RB2 hj.le u
      have hB3Le : band3DelProb spec j st u ≤ (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by
        have h1 := (abs_le.mp (hB3Pt u hu)).2
        have h2 := mul_le_mul_of_nonneg_right hDerivLe (div_nonneg hLogPos.le hnPos.le)
        linarith only [h1,h2,hB3ErrLe]
      have hThinLe : pThinOfState spec j st u ≤ P_thin_max := by
        unfold pThinOfState
        have hSub0 : 0 ≤ spec.pSub j u := concretePSubGen_nonneg _ _ _ _ hn p.R0 M_dir RB2 j u
        have hLow0 : 0 ≤ spec.hLowMax j := by
          rw [hLowEq]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) hUMaxPos.le) p.eta1_pos.le) hLogDivN0
        have hPthin0 := (add_nonneg hLow0 hSub0).trans hLowPlusSub
        split_ifs
        · have hMaxLe : max 0 (spec.hLowMax j - band2DelProb spec j st u) ≤ spec.hLowMax j :=
            max_le hLow0 (sub_le_self _ hB2NN)
          exact le_trans (min_le_right _ _) (max_le hPthin0 (by linarith only [hMaxLe,hLowPlusSub]))
        · exact hPthin0
      refine ⟨hB2Le, by linarith only [hB2NN,hLowPlusSub,hThinLe1], ?_, hThinLe⟩
      dsimp [H_sl_max]; rw [hLowEq] at hB2Le; linarith only [hB2Le,hB3Le]
    have hPre0 : PreExtBoundAt hn M_dir RB2 0 (pathPrefix ω jF 0) :=
      (hCovAux ⟨0, Nat.zero_lt_succ N⟩ (pathPrefix ω ⟨0, Nat.zero_lt_succ N⟩) (hNSAll ⟨0, Nat.zero_lt_succ N⟩ (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))).2
    rcases hExt n hnExt hn D₀ jF (pathPrefix ω jF) hPre0 (fun c hcL hEx => hQSlLo 0 (Nat.zero_le N) c hcL hEx)
        (fun t ht => hCovStk t (pathPrefix ω t) (hNSAll t ht)) with ⟨_, hTrackAll, hStk1, hStkAll, _⟩
    rw [hPtJ] at hStk1 hStkAll
    have hStkTrack : StkTrackAt q hn M_dir RB2 m_micro D₀ hm j st := by
      have h1 := hTrackAll j le_rfl; simpa [pathPrefix] using h1
    have hConSub : ConTrackAt q hn M_dir RB2 R_bdy m_micro D₀ (p.Mstk - 1) hm true j st := by
      rw [← hStEq']
      exact (conTrackAt_of_not_conFullActual q hQD hn3 hM hDiv80k hMSize hnSize hm jF ω' hProb' (hPrefEq.symm ▸ hNotCon)).2.2.2
    exact ⟨hFibJ, ⟨ω', hPrefEq, hProb'⟩, hNotAb, hInv1, hInvSt, hDisj, hNonempty, hQGe, hColHit, hM4, hCone,
      hSlackAll, hR1Le, hSlAll, hB3Pt, (by have h := hAux.1; rwa [hPtJ] at h), hStk1, hStkAll, hStkTrack,
      (by have h := hAux.2; rwa [hPtJ] at h), hNotHaz, hNotQAll, hNotQHatAll, hNotS, hNotSHat, hConSub⟩
  -- Split crossing event by bad step vs good Freedman crossing:
  have hSplit :
      μ.probOf (fun ω => ∃ k ≤ N, stkResKAct (N := N) q r < k ∧ k ≤ prefixStop rStopEff ω ∧ 0 ≤ liftPrefixProc Z () k ω) ≤
      μ.probOf (fun ω => ∃ i < N, i < prefixStop rStopEff ω ∧ bad_r i ω) +
      μ.probOf (fun ω =>
        (∀ i < N, i < prefixStop rStopEff ω → ¬ bad_r i ω) ∧
        ∃ k ≤ N, stkResKAct (N := N) q r < k ∧ k ≤ prefixStop rStopEff ω ∧ 0 ≤ liftPrefixProc Z () k ω) := by
    refine le_trans (μ.probOf_mono ?_) (μ.probOf_or_le _ _)
    intro ω hCross
    by_cases hBad : ∃ i < N, i < prefixStop rStopEff ω ∧ bad_r i ω
    · exact Or.inl hBad
    · push Not at hBad; exact Or.inr ⟨hBad, hCross⟩
  -- Part A: Bad-step probability `≤ 3 * N * exp(-(ln n)^2)`:
  have hBadTail : μ.probOf (fun ω => ∃ i < N, i < prefixStop rStopEff ω ∧ bad_r i ω) ≤
      3 * (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
    have hBound := probOf_exists_prefixStop_bad_le μ rStopEff bad_r (p_bad := 3 * Real.exp (-((Real.log (n : ℝ)) ^ 2)))
      (by positivity) fun j hj ω hjLt => by
      rcases hGoodAtJ j hj ω hjLt with
        ⟨_, ⟨ω', hPrefEq, hProb'⟩, hNotAb, _, _, hDisj, hNonempty, _, _, _, _, _, _, hSlAll, _, hHS, hStk1, hStkAll, _, _, _, _, _, _, _, _⟩
      have hStEq' : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = ω ⟨j, Nat.lt_succ_of_le hj.le⟩ := by
        have h := congrFun hPrefEq (Fin.last j); simpa [pathPrefix] using h
      rw [← condExp_eq_of_pathPrefix_eq hj.le μ _ hPrefEq]
      have hLeSum : μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
            (fun ω₁ => if bad_r j ω₁ then (1 : ℝ) else 0) ω' ≤
          μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
            (fun ω₁ => if conBadBand1Lines j hj ω₁ then (1 : ℝ) else 0) ω' +
          μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
            (fun ω₁ => if ¬ stkResRetired r j (ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩) ∧
              stkBadThinStep (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r j hj ω₁ then (1 : ℝ) else 0) ω' := by
        rw [← μ.condExp_add, ← sub_nonpos, ← stk_condExp_sub μ]
        unfold FinProbSpace.condExp
        split_ifs with hFib0
        · exact le_rfl
        · refine div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun ω₁ _ => ?_)
            (by unfold FinProbSpace.fiberProb; exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl])
          split_ifs with hH
          · by_cases hP1 : 0 < μ.prob ω₁
            · refine mul_nonpos_of_nonneg_of_nonpos hP1.le ?_
              have hTransPos : 0 < fullThreeBandTrans spec j (ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω₁ ⟨j + 1, Nat.succ_lt_succ hj⟩) :=
                markovPathSpace_trans_pos_of_prob_pos (fullThreeBandKernel spec) _ hj hP1
              by_cases h1 : conBadBand1Lines j hj ω₁ <;>
                by_cases h2 : ¬ stkResRetired r j (ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩) ∧
                  stkBadThinStep (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r j hj ω₁ <;>
                simp [bad_r, hj, hTransPos.ne', h1, h2]
            · have h0 : μ.prob ω₁ = 0 := le_antisymm (not_lt.mp hP1) (μ.prob_nonneg ω₁)
              rw [h0, zero_mul]
          · exact le_rfl
      have hB1 : μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
            (fun ω₁ => if conBadBand1Lines j hj ω₁ then (1 : ℝ) else 0) ω' ≤
          Real.exp (-((Real.log (n : ℝ)) ^ 2)) :=
        condProb_conBadBand1Lines_le hn8 hM hDiv80k hMSize hnSize hj ω' hProb'
          (by rwa [hStEq']) (fun c hc => by rw [hStEq']; exact hNonempty c hc)
      have hThin : μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
            (fun ω₁ => if ¬ stkResRetired r j (ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩) ∧
              stkBadThinStep (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r j hj ω₁ then (1 : ℝ) else 0) ω' ≤
          2 * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
        by_cases hNotRetJ : ¬ stkResRetired r j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩)
        · have hEqT : μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
              (fun ω₁ => if ¬ stkResRetired r j (ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩) ∧
                stkBadThinStep (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r j hj ω₁ then (1 : ℝ) else 0) ω' =
              μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
              (fun ω₁ => if stkBadThinStep (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r j hj ω₁ then (1 : ℝ) else 0) ω' := by
            rw [← sub_eq_zero, ← stk_condExp_sub μ]
            refine condExp_zero_of_fiber_zero μ _ j _ ω' fun ω₁ hH _ => ?_
            have hAtJ : ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩ = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ :=
              agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
            rw [hAtJ]; simp [hNotRetJ]
          rw [hEqT]
          exact condProb_stkBadThinStep_le hn3 hR0RB2 hRB2_1 hRB2LeR hRLeN hm hmRB2LeN hMicroRB2Eps hj
            hCstk1_0 hCstkAll_0 (by dsimp [P_thin_max]; unfold certAlphaDiscDerivMax; have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity)
            ω' hProb' (by rwa [hStEq']) (by rwa [hStEq']) (fun c hc => by rw [hStEq']; exact hNonempty c hc)
            (fun u hu => by rw [hStEq'] at hu ⊢; exact (hSlAll u hu).2.2.2)
            (by rwa [hStEq']) (by rwa [hStEq']) (fun r' hG' hNR' => by rw [hStEq']; exact stkResBoundAt_apply_good hStkAll r' hG' (by rwa [← hStEq']))
            (fun c hcL hjEx => hQSlLo j hj.le c hcL hjEx) hMomMicro hMomBdy r hGood hNotRetJ
        · have hZero : μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
              (fun ω₁ => if ¬ stkResRetired r j (ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩) ∧
                stkBadThinStep (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r j hj ω₁ then (1 : ℝ) else 0) ω' = 0 := by
            refine condExp_zero_of_fiber_zero μ _ j _ ω' fun ω₁ hH _ => ?_
            have hAtJ : ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩ = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ :=
              agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
            rw [hAtJ, if_neg (fun h => hNotRetJ h.1)]
          rw [hZero]; positivity
      refine le_trans (le_of_eq ?_) (hLeSum.trans ((add_le_add hB1 hThin).trans_eq (by ring)))
      exact congrArg (fun f => μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j f ω')
        (funext fun ω₁ => congrArg (fun d => @ite ℝ (bad_r j ω₁) d 1 0) (Subsingleton.elim _ _))
    linarith only [hBound]
  -- Part B: Good-step critical-window excursion Freedman bound `≤ N * exp(-(ln n)^2)`:
  set k_act := stkResKAct (N := N) q r
  let W_crit : ℕ → ℝ := fun k' => stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k'
  let B_cap : ℕ → ℝ := fun k' => C_J * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k'
  let ν_cap : ℕ → ℝ := fun k' => 2 * C_Q * (Real.log (n : ℝ) * (m_micro : ℝ) / (RB2 : ℝ)) * (stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k') ^ 2
  have hVScaleMul : ∀ k' ≤ N, stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k' ≤ L_mult * W_crit k' := fun k' hk'N => by
    have h1 := stkResVScale_le_wCrit_div_eClock (RB2 := RB2) q hn3 hM hDiv80k hMSize hnSize hm hk'N r
    have hELo : (n : ℝ) ^ (-(p.eta1 / 4)) ≤ egloEClock p n k' :=
      (egloEClock_bounds p hn2 le_rfl hk'N).1
    have hInvE : (egloL n) ^ (3 * q.Mfac) / egloEClock p n k' ≤ L_mult := by
      dsimp [L_mult]; rw [div_le_iff₀ (egloEClock_pos p n k')]
      have hP := mul_le_mul_of_nonneg_left hELo (Real.rpow_nonneg hnPos.le (p.eta1 / 4))
      rw [← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero] at hP
      rw [mul_assoc]; exact le_mul_of_one_le_right (pow_nonneg (egloL_pos hn2).le _) hP
    exact le_trans h1 (mul_le_mul_of_nonneg_right hInvE
      (stkResWCrit_compare_full (RB2 := RB2) q hQD hn3 hM hDiv80k hMSize hnSize hm hk'N r).1.le)
  have hFreed := stopped_criticalWindow_trunc_freedman_single μ
    (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) N
    (prefixStop rStopEff) (fun j hj => prefixStop_gt_isMeasurable hj.le rStopEff)
    (fun k ω => liftPrefixProc Z () k ω) (fun k hk => liftPrefixProc_isMeasurable Z () k hk)
    k_act (stkResKAct_le_N q r) W_crit bad_r
    -- `hInit`:
    (fun ω hkActLt => by
      let kActF : Fin (N + 1) := ⟨k_act, Nat.lt_succ_of_le (stkResKAct_le_N q r)⟩
      have hNSAll : ∀ t : Fin (N + 1), (ht : t ≤ kActF) →
          ¬ rStop t (fun i => pathPrefix ω kActF ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp ht))⟩) :=
        fun t ht hR => by
          have hEq : (fun i : Fin (t.1 + 1) => pathPrefix ω kActF ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp ht))⟩) =
              pathPrefix ω t := by funext i; rfl
          rw [hEq] at hR
          exact not_rule_of_lt_prefixStop rStopEff ω hkActLt t (Fin.le_iff_val_le_val.mp ht) (Or.inl (Or.inl hR))
      have hPre0 : PreExtBoundAt hn M_dir RB2 0 (pathPrefix ω kActF 0) :=
        (hCovAux ⟨0, Nat.zero_lt_succ N⟩ (pathPrefix ω ⟨0, Nat.zero_lt_succ N⟩) (hNSAll ⟨0, Nat.zero_lt_succ N⟩ (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))).2
      have hInit := (hExt n hnExt hn D₀ kActF (pathPrefix ω kActF) hPre0 (fun c hcL hEx => hQSlLo 0 (Nat.zero_le N) c hcL hEx)
        (fun t ht => hCovStk t (pathPrefix ω t) (hNSAll t ht))).2.2.2.2 r hGood le_rfl sgn
      unfold liftPrefixProc; rw [dif_pos (stkResKAct_le_N q r)]
      exact hInit)
    B_cap ν_cap
    -- `hBPos`:
    (fun k' _ => mul_pos (mul_pos hCJPos (by positivity)) (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r k'))
    -- `hνPos`:
    (fun k' _ => mul_pos (mul_pos (mul_pos (by norm_num) hCQPos) (by positivity))
      (sq_pos_of_pos (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r k')))
    -- `hMargin`:
    (fun k' hk' => by
      have hk'N : k' ≤ N := (Finset.mem_Ico.mp hk').2.le
      have hVS := hVScaleMul k' hk'N
      have hWPos := (stkResWCrit_compare_full (RB2 := RB2) q hQD hn3 hM hDiv80k hMSize hnSize hm hk'N r).1
      have hBLe : B_cap k' ≤ (1 / 2 : ℝ) * W_crit k' := by
        dsimp only [B_cap, W_crit]
        calc _ ≤ C_J * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * (L_mult * W_crit k') :=
              mul_le_mul_of_nonneg_left hVS (by positivity)
          _ = (C_J * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * L_mult) * W_crit k' := by ring
          _ ≤ (1 / 2 : ℝ) * W_crit k' := mul_le_mul_of_nonneg_right hMarginCal hWPos.le
      linarith only [hWPos,hBLe])
    -- `hSuperCrit`:
    (fun j hj hkActLt ω hjLt hZLo hZHi => by
      rcases hGoodAtJ j hj ω hjLt with
        ⟨_, ⟨ω', hPrefEq, hProb'⟩, hNotAb, hInv1, hInvSt, hDisj, hNonempty, hQGe, hColHit, hM4, hCone,
         hSlackAll, hR1Le, hSlAll, hB3Pt, hHS, hStk1, hStkAll, hStkTrack, hPreExt, hNotHaz, hNotQAll, hNotQHatAll, hNotS, hNotSHat, hConSub⟩
      have hStEq' : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = ω ⟨j, Nat.lt_succ_of_le hj.le⟩ := by
        have h := congrFun hPrefEq (Fin.last j); simpa [pathPrefix] using h
      have hZeq : liftPrefixProc Z () j ω' = liftPrefixProc Z () j ω := by
        unfold liftPrefixProc; rw [dif_pos hj.le, dif_pos hj.le, hPrefEq]
      rw [← condExp_eq_of_pathPrefix_eq hj.le μ _ hPrefEq]
      rcases hCalJ j hj.le with ⟨hTolHalf, hErrPickLe, hSmallRemW_simple⟩
      have hNotQ : ¬ ruleGloEgloQ p hn M_dir RB2 c_Q ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) := by
        have hReq : restrictPref (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (Nat.le_of_lt_succ (Fin.last j).2) =
            pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩ := by funext i; rfl
        have hQ0 := hNotQAll (Fin.last j); rw [hReq] at hQ0; rwa [hPrefEq]
      have hδB3NN : 0 ≤ C_stk * (Real.log (n : ℝ)) ^ 8 * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j :=
        mul_nonneg (mul_nonneg (mul_nonneg hCstk0 (pow_nonneg hLogPos.le _)) hLogDivN0) (egloEClock_pos p n j).le
      have hSimp0 : 0 ≤ 2 * (C_stk_all * ((2 * p.uMax / c_beta) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) +
          (2 * ε_area + (6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)) * certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) +
          (K_ref : ℝ) ^ 2 * (2 : ℝ) ^ D * (2 * p.uMax / c_beta) * 25 *
            (((2 * p.Mstk : ℝ) * (128 + 3 * D_R * C_w) + (p.Mstk : ℝ) * 4096) * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)) *
            (Real.log (n : ℝ) / (n : ℝ)) * (1 / (RB2 : ℝ))) := by
        have hEpsArea0 : 0 ≤ ε_area := by dsimp [ε_area]; unfold certAreaErrConst; positivity
        have hCBeta0 : 0 ≤ c_beta := by dsimp [c_beta]; unfold certEpsDir; positivity
        have hCw0 : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
        have hCq0 : 0 ≤ c_Q := (egloCQ_pos p q hn2).le
        have hEc0 : 0 ≤ egloEClock p n j := (egloEClock_pos p n j).le
        have hDr0 : 0 ≤ D_R := Nat.cast_nonneg _
        have hDeriv0 : 0 ≤ certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; positivity
        have hKref0 : 0 ≤ (K_ref : ℝ) := Nat.cast_nonneg _
        positivity
      by_cases hNotRetJ : ¬ stkResRetired r j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩)
      · by_cases hLtMax : r.len.1 + 1 < p.Mstk
        · -- Case 1: Simple leaf (`r.len.1 + 1 < p.Mstk`) via `stkResDev_simple_leaf_b3Res_le`!
          have hLeaf := stkResDev_simple_leaf_b3Res_le q hQD hCgeo hM hDiv80k hMSize hNumCells
            hn3 hR0RB2 hRB2_1 hRB2LeR hRLeN hm hmRB2LeN hMicro2RB2Eps hRB2Eps hnSize hj
            hCstk1_0 hCstkAll_0 (egloCQ_pos p q hn2).le (by dsimp [ε_area]; unfold certAreaErrConst; positivity)
            hEpsHalf (hErrPickLe.trans (by norm_num : (1 / 10 : ℝ) ≤ 1)) hTolHalf hCover hScaleSum hAreaAll
            (by rw [show pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ by rfl, hStEq']; exact hInv1)
            (by rw [show pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ by rfl, hStEq']; exact hInvSt)
            hNotQ
            (by rw [show pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ by rfl, hStEq']; exact hHS)
            (by rw [show pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ by rfl, hStEq']; exact hStk1)
            (fun r' hG' hNR' => by
              rw [show pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ by rfl, hStEq'] at hNR' ⊢
              exact stkResBoundAt_apply_good hStkAll r' hG' hNR')
            (by rw [show pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ by rfl, hStEq']; exact hStkTrack)
            (by rw [show pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ by rfl, hStEq']; exact hPreExt)
            (fun c hcL hjEx => hQSlLo j hj.le c hcL hjEx) hMomMicro hMomBdy r hLtMax hGood
            (by rw [show pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ by rfl]; exact hNotRetJ)
          exact condExp_stkResPostZProc_le_zero q hQD hn3 hM hDiv80k hMSize hCdeltaQ hnSize
            hR0RB2 hRB2_1 hRB2LeR hRLeN hm hmRB2LeN rfl hMicro2RB2CubeEps hRB2Bound sgn r hGood hj hkActLt
            hCstk1_0 hCstkAll_0 hQPos
            (by dsimp [p_col_max, Q_min]; positivity) (by dsimp [M_4cyc]; positivity) (by dsimp [M_cone]; positivity)
            (by dsimp [R1_max]; have := p.Cdir_pos; positivity)
            (by dsimp [H_sl_max]; unfold certAlphaDiscDerivMax; have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity)
            (by dsimp [P_thin_max]; unfold certAlphaDiscDerivMax; have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity)
            hδB3NN (egloCQ_pos p q hn2).le (by dsimp [ε_area]; unfold certAreaErrConst; positivity)
            hEpsHalf hCstep0 hSimp0
            ω' hProb' (by rwa [hStEq']) (by rwa [hStEq'])
            (fun c hc => by rw [hStEq']; exact hNonempty c hc)
            (fun c hc => by rw [hStEq']; exact hQGe c hc)
            (by simpa only [hStEq'] using hColHit)
            (by simpa only [hStEq'] using hM4) (by simpa only [hStEq'] using hCone)
            (by simpa only [hStEq'] using hSlackAll) hR1Le (by simpa only [hStEq'] using hSlAll)
            (by simpa only [hStEq'] using hB3Pt) (by rwa [hStEq']) (by rwa [hStEq'])
            (fun r' hG' hNR' => by rw [hStEq']; exact stkResBoundAt_apply_good hStkAll r' hG' (by rwa [← hStEq']))
            (by rwa [hStEq']) (by rwa [hStEq']) (by rwa [hPrefEq]) hNotQ hScaleSum hAreaAll
            (fun c hcL hjEx => hQSlLo j hj.le c hcL hjEx) hMomMicro hMomBdy hLeaf
            (hStepAll n hnStep RB2 m_micro D₀ j hm r hkActLt hj hPlLive)
            hTolHalf hErrPickLe hSmallRemW_simple
            (by dsimp only; rw [hZeq]; exact hZLo) (by dsimp only; rw [hZeq]; exact hZHi)
        · -- Case 2: Outer leaf (`r.len.1 + 1 = p.Mstk`) via `stkResDev_outer_leaf_b3Res_le` (`leafExtra = 0`)!
          have hMaxEq : r.len.1 + 1 = p.Mstk := Nat.le_antisymm r.len.2 (le_of_not_gt hLtMax)
          have hLeafOut := hOuter n hnOuter hn RB2 R_bdy m_micro j rfl hR0RB2 hRB2_1 hRB2LeR hRLeN
            hm rfl hmLeN hmRB2LeN hRB2Ratio hScaleRatio hMicro2RB2Eps hRB2Eps hj
            hCover hAreaFinset hScaleSum hQSlLo hMomMicro hMomBdy
            (pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩)
            (by rw [show pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ by rfl, hStEq']; exact hInv1)
            (by rw [show pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ by rfl, hStEq']; exact hInvSt)
            (by rw [show pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ by rfl, hStEq']; exact hDisj)
            (fun t => by rw [hPrefEq]; exact hNotQAll t)
            (fun t => by rw [hPrefEq]; exact hNotQHatAll t)
            (by rwa [hPrefEq]) (by rwa [hPrefEq])
            (by rw [show pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ by rfl, hStEq']; exact hHS)
            (by rw [show pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ by rfl, hStEq']; exact hStk1)
            (by rw [show pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ by rfl, hStEq']; exact hPreExt)
            (by rw [show pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ by rfl, hStEq']; exact hStkTrack)
            (by rw [show pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ by rfl, hStEq']; exact hConSub)
            r hMaxEq hGood
            (by rw [show pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ by rfl]; exact hNotRetJ)
            (fun r' hG' hNR' => by
              rw [show pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ by rfl, hStEq'] at hNR' ⊢
              exact stkResBoundAt_apply_good hStkAll r' hG' hNR')
          have hSmallRemW_zero :
              let D_R : ℝ := (D : ℝ)
              let K_tot : ℕ := 3 * p.Mstk + 1
              let c_cap : ℝ := 0.45 * certEpsDir
              let L_b1 : ℝ := p.uMax + 1
              let C_Q1 : ℝ := C_deltaQ ^ 2 / 2 + certAlphaDiscStepLip / 2
              let C_Qquad : ℝ := (K_op : ℝ) ^ 2 * C_deltaQ ^ 2 + (K_op : ℝ) * C_Q1
              let C_e1 : ℝ := 4 * L_b1 ^ 2 / c_cap
              let C_stepB : ℝ := 2 * L_b1 / c_cap + C_e1
              let C_metz : ℝ := D_R * C_e1 + (D_R * C_stepB) ^ 2
              let C_bStep : ℝ := max (160000 : ℝ) (D_R * p.Cdir + C_metz)
              let C_Bquad : ℝ := (K_tot : ℝ) ^ 2 * ((320000 : ℝ) ^ K_tot) * C_bStep ^ 2 + (K_op : ℝ) * ((320000 : ℝ) ^ K_tot) * C_metz
              let C_PQB : ℝ := C_Qquad * ((320000 : ℝ) ^ K_tot) + C_Bquad + ((K_op : ℝ) * C_deltaQ) * ((K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep)
              let C_lin : ℝ := ((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * ((320000 : ℝ) ^ K_tot)
              let C_gbAll : ℝ := 4096 + 64 * D_R + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
              let C_self : ℝ := ((p.Mstk : ℝ) * (2 * (p.Mstk : ℝ) + 1) * (64 * (K_ref : ℝ) * C_stk1 + C_gbAll) +
                ((p.Mstk : ℝ) ^ 2 * (2 * (p.Mstk : ℝ) + 1)) * 4096) * C_w ^ p.Mstk
              let C_join : ℝ := ((2 * p.Mstk : ℝ) * (128 + 3 * D_R * C_w) + (p.Mstk : ℝ) * 4096) * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)
              let C_bar1 : ℝ := (q.Bstk : ℝ) ^ (p.Mstk - 1) * (8 : ℝ) ^ 2 +
                2 * conBeta0Inv * (q.Bstk : ℝ) ^ (p.Mstk - 1) * Real.exp (conK2Post q * p.T) * (8 * Real.exp (conK1Post q)) ^ (2 * D + 2)
              let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
              let Dm_max : ℕ := K_op * D + K_op
              let errPick : ℝ := 2 * ε_area + (6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)
              let H_max : ℝ := (K_op : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ))
              let prefFac : ℝ := 1 + 7680000 * ((24 : ℝ) ^ p.Mstk + 1) * (1 + C_lin * (Real.log (n : ℝ) / (n : ℝ)))
              let δ_B3_max : ℝ := C_stk * (Real.log (n : ℝ)) ^ 8 * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j
              let stayErr : ℝ := ((2 : ℝ) ^ (D * K_op) * C_stk_all) * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap) +
                ((K_op : ℝ) ^ 2 * (27 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) *
                  (H_max + (K_op : ℝ) * (H_sl_max + P_thin_max + 2 * D_R * R1_max + δ_B3_max))
              let creErr : ℝ := (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
                ((K_op : ℝ) * (D_R * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) +
                  (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)))
              let crossLinErr : ℝ := (C_lin * (Real.log (n : ℝ) / (n : ℝ))) * (7680000 * ((24 : ℝ) ^ p.Mstk + 1)) *
                ((H_max + (K_op : ℝ) * D_R * R1_max + (K_op : ℝ) * δ_B3_max) * C_stk_all +
                  (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) * ((2 : ℝ) ^ D * C_stk_all))
              let pickErr : ℝ := (p.uMax / (n : ℝ)) * errPick * (6 ^ (2 * p.Mstk) + 7680000 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1))
              let detErr : ℝ := C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (1 + 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1))
              let quadB3Err : ℝ := (K_op : ℝ) * δ_B3_max *
                (C_bar1 * (egloL n) ^ 15 * egloEClock p n j * 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) +
                  C_join * (1 / (RB2 : ℝ)))
              let C_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) * ((320001 : ℝ) * Real.exp (conK1Post q)) ^ q.Mfac
              let C_root : ℝ := (2 : ℝ) ^ (D * K_op) * C_stk_all * (1 + 25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) +
                C_ex + 3 * ((egloL n) ^ 15 * C_cv) * (C_ex + 2 * C_W)
              let L_e : ℝ := (egloL n) ^ (3 * q.Mfac) / egloEClock p n j
              (prefFac * (stayErr + creErr) + crossLinErr + pickErr + detErr + quadB3Err +
                0 + C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) + (1 / Q_min) * C_root) * L_e +
                (p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac)) +
                C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) ≤
                conK2Post q / (n : ℝ) := by
            dsimp only
            have hLe0 : 0 ≤ (egloL n) ^ (3 * q.Mfac) / egloEClock p n j :=
              div_nonneg (pow_nonneg (egloL_pos hn2).le _) (egloEClock_pos p n j).le
            linarith only [hSmallRemW_simple, mul_nonneg hSimp0 hLe0]
          exact condExp_stkResPostZProc_le_zero q hQD hn3 hM hDiv80k hMSize hCdeltaQ hnSize
            hR0RB2 hRB2_1 hRB2LeR hRLeN hm hmRB2LeN rfl hMicro2RB2CubeEps hRB2Bound sgn r hGood hj hkActLt
            hCstk1_0 hCstkAll_0 hQPos
            (by dsimp [p_col_max, Q_min]; positivity) (by dsimp [M_4cyc]; positivity) (by dsimp [M_cone]; positivity)
            (by dsimp [R1_max]; have := p.Cdir_pos; positivity)
            (by dsimp [H_sl_max]; unfold certAlphaDiscDerivMax; have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity)
            (by dsimp [P_thin_max]; unfold certAlphaDiscDerivMax; have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity)
            hδB3NN (egloCQ_pos p q hn2).le (by dsimp [ε_area]; unfold certAreaErrConst; positivity)
            hEpsHalf hCstep0 le_rfl
            ω' hProb' (by rwa [hStEq']) (by rwa [hStEq'])
            (fun c hc => by rw [hStEq']; exact hNonempty c hc)
            (fun c hc => by rw [hStEq']; exact hQGe c hc)
            (by simpa only [hStEq'] using hColHit)
            (by simpa only [hStEq'] using hM4) (by simpa only [hStEq'] using hCone)
            (by simpa only [hStEq'] using hSlackAll) hR1Le (by simpa only [hStEq'] using hSlAll)
            (by simpa only [hStEq'] using hB3Pt) (by rwa [hStEq']) (by rwa [hStEq'])
            (fun r' hG' hNR' => by rw [hStEq']; exact stkResBoundAt_apply_good hStkAll r' hG' (by rwa [← hStEq']))
            (by rwa [hStEq']) (by rwa [hStEq']) (by rwa [hPrefEq]) hNotQ hScaleSum hAreaAll
            (fun c hcL hjEx => hQSlLo j hj.le c hcL hjEx) hMomMicro hMomBdy
            (by dsimp only; rw [zero_mul, add_zero]; exact hLeafOut)
            (hStepAll n hnStep RB2 m_micro D₀ j hm r hkActLt hj hPlLive)
            hTolHalf hErrPickLe hSmallRemW_zero
            (by dsimp only; rw [hZeq]; exact hZLo) (by dsimp only; rw [hZeq]; exact hZHi)
      · -- Already retired at `j`: `Z(j+1) - Z(j) = 0` on the entire fiber `ℱ_j`!
        push Not at hNotRetJ
        have hZero : μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
            (fun ω₁ => liftPrefixProc Z () (j + 1) ω₁ - liftPrefixProc Z () j ω₁) ω' = 0 := by
          refine condExp_zero_of_fiber_zero μ _ j _ ω' fun ω₁ hH _ => ?_
          have hAtJ : ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩ = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ :=
            agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
          rw [(stkResPostZProc_identities q hn M_dir RB2 hm D₀ p.Mstk r sgn).2.2 j hj ω₁ hkActLt.le, if_neg]
          rintro ⟨_, hLtRet⟩
          have hNR := not_rule_of_lt_prefixStop (stkResFullRetireRule (N := N) r) ω₁ hLtRet ⟨j, Nat.lt_succ_of_le hj.le⟩ (Nat.le_succ j)
          unfold stkResFullRetireRule at hNR
          have hLast : pathPrefix ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩ := by unfold pathPrefix; congr 1
          rw [hLast, hAtJ] at hNR; exact hNR hNotRetJ
        rw [hZero])
    -- `hJumpGood`:
    (fun k' hk' j hj hk'j ω hjLt hNotBad => by
      have hkActLe : k_act ≤ k' := (Finset.mem_Ico.mp hk').1
      rcases hGoodAtJ j hj ω hjLt with
        ⟨hFibJ, _, hNotAb, _, _, hDisj, hNonempty, _, _, _, _, _, _, _, _, hHS, hStk1, hStkAll, _, hPreExt, hNotHaz, _, _, _, _, _⟩
      dsimp only [bad_r] at hNotBad; rw [dif_pos hj] at hNotBad
      push Not at hNotBad
      rcases hNotBad with ⟨hTransNe0, hGoodB1, hGoodThinImp⟩
      have hTransPos : 0 < fullThreeBandTrans spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) :=
        lt_of_le_of_ne ((fullThreeBandKernel spec).nonneg j _ _) (Ne.symm hTransNe0)
      rcases exists_prob_pos_next_of_prefix_and_trans_pos (fullThreeBandKernel spec) _ hj hFibJ hTransPos with
        ⟨ω₁, hPrefEq1, hProb1⟩
      have hStJ : ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩ = ω ⟨j, Nat.lt_succ_of_le hj.le⟩ := by
        have h := congrFun hPrefEq1 ⟨j, Nat.lt_succ_of_le (Nat.le_succ j)⟩; simpa [pathPrefix] using h
      have hStJ1 : ω₁ ⟨j + 1, Nat.succ_lt_succ hj⟩ = ω ⟨j + 1, Nat.succ_lt_succ hj⟩ := by
        have h := congrFun hPrefEq1 (Fin.last (j + 1)); simpa [pathPrefix] using h
      have hPrefEqJ : pathPrefix ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩ = pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩ := by
        funext i; have h := congrFun hPrefEq1 ⟨i.1, Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_of_lt_succ i.2))⟩
        simpa [pathPrefix] using h
      have hDiffEq : liftPrefixProc Z () (j + 1) ω - liftPrefixProc Z () j ω =
          liftPrefixProc Z () (j + 1) ω₁ - liftPrefixProc Z () j ω₁ := by
        unfold liftPrefixProc
        rw [dif_pos (Nat.succ_le_of_lt hj), dif_pos hj.le, dif_pos (Nat.succ_le_of_lt hj), dif_pos hj.le, hPrefEq1, hPrefEqJ]
      rw [hDiffEq]
      by_cases hNotRetJ : ¬ stkResRetired r j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)
      · have hGoodB1' : ¬ conBadBand1Lines j hj ω₁ := by unfold conBadBand1Lines at hGoodB1 ⊢; rwa [hStJ, hStJ1]
        have hGoodThin' : ¬ stkBadThinStep (RB2 := RB2) hn hm C_stk1 C_stk_all P_thin_max r j hj ω₁ := by
          have hGT := hGoodThinImp hNotRetJ
          unfold stkBadThinStep stkBadThinSingle at hGT ⊢; rwa [hStJ, hStJ1]
        exact stkResPostZProc_jump_cap_on_good q hQD hn3 hM hDiv80k hMSize hnSize hK1Sm hK2Sm
          hR0RB2 hRB2_1 hRB2LeR hRLeN hm hmLeRB2 hmRB2LeN hMicroRB2Eps hMicro2RB2SqEps sgn r hGood
          hkActLe hk'j hj hCstk1_0 hCstkAll_1
          (by dsimp [P_thin_max]; unfold certAlphaDiscDerivMax; have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity)
          hThinRB2 hDetRate ω₁ hProb1 (by rwa [hStJ]) (by rwa [hStJ])
          (fun c hc => by rw [hStJ]; exact hNonempty c hc)
          (by rwa [hStJ]) (by rwa [hStJ])
          (fun r'' hG'' hNR'' => by rw [hStJ]; exact stkResBoundAt_apply_good hStkAll r'' hG'' (by rwa [← hStJ]))
          (by rwa [hStJ]) (by rwa [hPrefEqJ]) (fun c hcL hjEx => hQSlLo j hj.le c hcL hjEx)
          hMomMicro hMomBdy hGoodB1' hGoodThin'
      · push Not at hNotRetJ
        rw [(stkResPostZProc_identities q hn M_dir RB2 hm D₀ p.Mstk r sgn).2.2 j hj ω₁ (le_trans hkActLe hk'j), if_neg]
        · exact mul_nonneg (mul_nonneg hCJPos.le (by positivity)) (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r k').le
        · rintro ⟨_, hLtRet⟩
          have hNR := not_rule_of_lt_prefixStop (stkResFullRetireRule (N := N) r) ω₁ hLtRet ⟨j, Nat.lt_succ_of_le hj.le⟩ (Nat.le_succ j)
          unfold stkResFullRetireRule at hNR
          have hLast : pathPrefix ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩ := by unfold pathPrefix; congr 1
          rw [hLast, hStJ] at hNR; exact hNR hNotRetJ)
    -- `hQuad`:
    (fun k' hk' k hkN ω => by
      have hkActLe : k_act ≤ k' := (Finset.mem_Ico.mp hk').1
      have hTerm : ∀ j ∈ Finset.range k,
          (if k' + 1 ≤ j ∧ j < prefixStop rStopEff ω ∧
              (∀ m ∈ Finset.Icc (k' + 1) j, -W_crit m < liftPrefixProc Z () m ω ∧ liftPrefixProc Z () m ω < 0) then
            μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
              (fun ω' => (liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ^ 2) ω
          else 0) ≤
          C_Q * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * (stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k') ^ 2 := by
        intro j hjR
        split_ifs with hAct
        · have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hjR) hkN
          have hk'j : k' ≤ j := by omega
          rcases hGoodAtJ j hjN ω hAct.2.1 with
            ⟨_, ⟨ω', hPrefEq, hProb'⟩, hNotAb, _, _, hDisj, hNonempty, _, _, _, _, hSlackAll, hR1Le, hSlAll, _,
             hHS, hStk1, hStkAll, _, hPreExt, hNotHaz, hNotQAll, _, _, _, _⟩
          have hStEq' : ω' ⟨j, Nat.lt_succ_of_le hjN.le⟩ = ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ := by
            have h := congrFun hPrefEq (Fin.last j); simpa [pathPrefix] using h
          rw [← condExp_eq_of_pathPrefix_eq hjN.le μ _ hPrefEq]
          rcases hCalJ j hjN.le with ⟨hTolHalf, hErrPickLe, _⟩
          have hNotQ : ¬ ruleGloEgloQ p hn M_dir RB2 c_Q ⟨j, Nat.lt_succ_of_le hjN.le⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_le hjN.le⟩) := by
            have hReq : restrictPref (pathPrefix ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) (Nat.le_of_lt_succ (Fin.last j).2) =
                pathPrefix ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ := by funext i; rfl
            have hQ0 := hNotQAll (Fin.last j); rw [hReq] at hQ0; rwa [hPrefEq]
          have hRatesLe : R1_max ≤ C_rate * (Real.log (n : ℝ) / (n : ℝ)) ∧
              H_sl_max ≤ C_rate * (Real.log (n : ℝ) / (n : ℝ)) ∧
              P_thin_max ≤ C_rate * (Real.log (n : ℝ) / (n : ℝ)) := by
            have hC1 : p.Cdir ≤ C_rate := le_trans (le_max_left _ _) (le_max_right _ _)
            have hC2 : 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + 1 ≤ C_rate :=
              le_trans (le_max_right _ _) (le_max_right _ _)
            refine ⟨?_, mul_le_mul_of_nonneg_right hC2 hLogDivN0, ?_⟩
            · dsimp [R1_max]
              calc p.Cdir / (n : ℝ) ≤ p.Cdir * (Real.log (n : ℝ) / (n : ℝ)) := by
                    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (le_mul_of_one_le_right p.Cdir_pos.le hLogGe1) hnPos.le
                _ ≤ C_rate * (Real.log (n : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right hC1 hLogDivN0
            · dsimp [P_thin_max]; exact mul_le_mul_of_nonneg_right (by linarith only [hC2]) hLogDivN0
          exact stkResPostZProc_quadVar_step_le q hQD hn3 hM hDiv80k hMSize hnSize hK1Sm hK2Sm
            hR0RB2 hRB2_1 hRB2LeR hRLeN hm hmLeRB2 hmRB2LeN hMicroRB2Eps hMicro2RB2SqEps sgn r hGood
            hkActLe hk'j hjN hCstk1_0 hCstkAll_1
            (by dsimp [R1_max]; have := p.Cdir_pos; positivity)
            (by dsimp [H_sl_max]; unfold certAlphaDiscDerivMax; have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity)
            (by dsimp [P_thin_max]; unfold certAlphaDiscDerivMax; have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity)
            (egloCQ_pos p q hn2).le (by dsimp [ε_area]; unfold certAreaErrConst; positivity)
            hEpsHalf (le_max_left _ _) hRatesLe hLogNRB2 hDetQV hTolHalf hErrPickLe
            ω' hProb' (by rwa [hStEq']) (by rwa [hStEq'])
            (fun c hc => by rw [hStEq']; exact hNonempty c hc) hR1Le
            (fun u hu => by rw [hStEq'] at hu ⊢; exact ⟨(hSlAll u hu).2.2.1, (hSlAll u hu).2.2.2⟩)
            (fun l hl => by rw [hStEq'] at hl ⊢; exact (hSlackAll l hl).1)
            (by rwa [hStEq']) (by rwa [hStEq'])
            (fun r'' hG'' hNR'' => by rw [hStEq']; exact stkResBoundAt_apply_good hStkAll r'' hG'' (by rwa [← hStEq']))
            (by rwa [hStEq']) (by rwa [hPrefEq]) hNotQ hScaleSum hAreaAll
            (fun c hcL hjEx => hQSlLo j hjN.le c hcL hjEx) hMomMicro hMomBdy
        · exact mul_nonneg (mul_nonneg hCQPos.le (by positivity)) (sq_nonneg _)
      have hKLe2n : (k : ℝ) ≤ 2 * (n : ℝ) := by
        have h1 : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN
        have h2 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
        have h3 : certMass ≤ 2 := by unfold certMass; norm_num
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hnPos.le))
      calc _ ≤ ∑ _j ∈ Finset.range k, C_Q * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * (stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k') ^ 2 := by
            refine Finset.sum_le_sum fun j hjR => ?_
            have ht := hTerm j hjR
            convert ht using 1
            split_ifs <;> rfl
        _ = (k : ℝ) * (C_Q * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * (stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k') ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (2 * (n : ℝ)) * (C_Q * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * (stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k') ^ 2) :=
            mul_le_mul_of_nonneg_right hKLe2n (by positivity)
        _ = ν_cap k' := by dsimp [ν_cap]; field_simp [hnPos.ne', hRB2RealPos.ne'] <;> ring)
  -- Bound each Freedman summand by `exp(-(ln n)^2)`:
  have hFreedSum :
      (∑ k' ∈ Finset.Ico k_act N,
        Real.exp (-((W_crit k' - B_cap k') ^ 2 / (2 * (ν_cap k' + (W_crit k' - B_cap k') * B_cap k' / 3))))) ≤
      (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
    have hEach : ∀ k' ∈ Finset.Ico k_act N,
        Real.exp (-((W_crit k' - B_cap k') ^ 2 / (2 * (ν_cap k' + (W_crit k' - B_cap k') * B_cap k' / 3)))) ≤
        Real.exp (-((Real.log (n : ℝ)) ^ 2)) := fun k' hk' => by
      have hk'N : k' ≤ N := (Finset.mem_Ico.mp hk').2.le
      have hVS := hVScaleMul k' hk'N
      have hWPos := (stkResWCrit_compare_full (RB2 := RB2) q hQD hn3 hM hDiv80k hMSize hnSize hm hk'N r).1
      have hBPos : 0 < B_cap k' := mul_pos (mul_pos hCJPos (by positivity)) (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r k')
      have hνPos : 0 < ν_cap k' := mul_pos (mul_pos (mul_pos (by norm_num) hCQPos) (by positivity))
        (sq_pos_of_pos (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r k'))
      have hBLe : B_cap k' ≤ (C_J * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * L_mult) * W_crit k' := by
        dsimp only [B_cap, W_crit]
        calc _ ≤ C_J * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * (L_mult * W_crit k') :=
              mul_le_mul_of_nonneg_left hVS (by positivity)
          _ = _ := by ring
      have hBHalf : B_cap k' ≤ (1 / 2 : ℝ) * W_crit k' :=
        le_trans hBLe (mul_le_mul_of_nonneg_right hMarginCal hWPos.le)
      have hνLe : ν_cap k' ≤ (2 * C_Q * (Real.log (n : ℝ) * (m_micro : ℝ) / (RB2 : ℝ)) * L_mult ^ 2) * (W_crit k') ^ 2 := by
        dsimp only [ν_cap, W_crit]
        have hSq := pow_le_pow_left₀ (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r k').le hVS 2
        rw [mul_pow] at hSq
        calc _ ≤ 2 * C_Q * (Real.log (n : ℝ) * (m_micro : ℝ) / (RB2 : ℝ)) * (L_mult ^ 2 * (W_crit k') ^ 2) :=
              mul_le_mul_of_nonneg_left hSq (by positivity)
          _ = _ := by ring
      exact stkFinal_freedman_exp hWPos hBPos hνPos hBLe hBHalf hνLe hFreedCal
    have hCard : ((Finset.Ico k_act N).card : ℝ) ≤ (N : ℝ) := by
      exact Nat.cast_le.mpr (by rw [Nat.card_Ico]; exact Nat.sub_le N k_act)
    calc _ ≤ ∑ _k' ∈ Finset.Ico k_act N, Real.exp (-((Real.log (n : ℝ)) ^ 2)) := Finset.sum_le_sum hEach
      _ = ((Finset.Ico k_act N).card : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := mul_le_mul_of_nonneg_right hCard (Real.exp_pos _).le
  linarith only [hSplit, hBadTail, le_trans hFreed hFreedSum]

end NoThreeInLine.Closure
