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
import NoThreeInLine.Closure.ConcreteStkDevWidth
import NoThreeInLine.Closure.ConcreteStkDevTV
import NoThreeInLine.Closure.ConcreteStkDevBounds

namespace NoThreeInLine.Closure

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen stkResParentIdx

/-- Helper: sum of `band1SigProbStep` over all `Band1StateSig` equals `∏ d, band1BetaTotStep`. -/
lemma sum_band1SigProbStep_eq_prod_betaTot {n M_dir k : ℕ}
    (c : PaperRefinedCell certScheduleBaseActual.R0) :
    (∑ σ : Band1StateSig certScheduleBaseActual.R0, band1SigProbStep M_dir n k c σ) =
      ∏ d : PaperBand1DirIdx certScheduleBaseActual.R0, band1BetaTotStep M_dir n k d.1 (c.band1Band d) :=
  sum_band1SigProbStep_eq_prod k c

set_option maxHeartbeats 13600000 in
/-- The center error is bounded by the exact barrier term with coefficient one
and one eighth of the critical width. The two error budgets are 1/24 and 1/12. -/
theorem stkRes_rawCenter_sub_tvCenter_le
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D) :

    ∃ N_ctr : ℕ, 100 ≤ N_ctr ∧ ∀ n ≥ N_ctr, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM certScheduleBaseActual n
      let hm : 0 < m_micro := egloMicroGridM_pos certScheduleBaseActual n
      let RB2 := Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)
      ∀ (D₀ : ℕ) (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk),
        StkResDevEligible r →
        let k₀ := stkResK0 r
        ∀ k : ℕ, k₀ < k → k ≤ stkResKAct (N := N) q r →
          ∀ st₀ : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0),
            ¬ stkResRetired r k st₀ →
            StkTrackAt q hn M_dir RB2 m_micro D₀ hm k₀ st₀ →
            |stkResRawWinCenter hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k st₀ -
             stkResTVWinCenter hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k st₀| ≤
              stkResFV q n r.pathLen k * stkResVScaleExact hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k +
              (1 / 8 : ℝ) * stkResWCrit q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k := by
  let p := certScheduleBaseActual
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
  set δ : ℝ := γ / 2
  set c_step_g : ℝ := (2 * Real.exp q.K1) ^ (-(q.Mfac : ℤ))
  set C_stk_all : ℝ := (9000000 : ℝ) ^ p.Mstk
  set c_b0 : ℝ := 0.225 * certEpsDir / (1 + 10 / (0.45 * certEpsDir))
  set c_b1 : ℝ := certBeta1LoConst / (2 * (certMassDen : ℝ))
  set c_min_s : ℝ := min c_b0 c_b1
  set C_lip_s : ℝ := (5 / certEpsDir) * certMaxStageRate / c_min_s
  set c_bt : ℝ := 0.225 * certEpsDir
  set cM : ℝ := min 1 (min (1 / (20000 * (certMassDen : ℝ))) c_b1)
  set C_ctr : ℝ := max 1 (((24 : ℝ) ^ p.Mstk + 24) * (2 : ℝ) ^ (D * p.Mstk) * C_stk_all *
    (2 * ((1 / c_bt) ^ (D * p.Mstk)) * (1 / cM ^ q.Mfac)))
  set C_qsl_b : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip + certMaxStageRate + 1
  have hγPos : 0 < γ := by dsimp [γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity
  have hδPos : 0 < δ := by dsimp [δ]; positivity
  have hcStepPos : 0 < c_step_g := by dsimp [c_step_g]; positivity
  have hCctrPos : 0 < C_ctr := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBGe1 : (1 : ℝ) ≤ (q.Bstk : ℝ) := by
    have : 1 ≤ q.Bstk := Nat.succ_le_of_lt (Nat.cast_pos.mp q.Bstk_pos)
    exact_mod_cast this
  obtain ⟨_, _, N_cal4, _, _, hNcal100, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨N_reg, _, hReg⟩ := stkRes_devWindow_regime_data hM hDiv80k hMSize q hQD
  obtain ⟨N_bd, _, hBd⟩ := stkResBoundAt_and_depth1_of_stkTrackAt q hQD hM hDiv80k hMSize
  obtain ⟨N_ce, _, hCe⟩ := stkRes_winCenters_early_le hM hDiv80k hMSize q hQD
  obtain ⟨N_sm, _, hNsm⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := max (2 * ((D : ℝ) + 1) * C_lip_s + C_qsl_b + 1) (16 * (2 * (p.Mstk : ℝ) + 1) + 1)) (δ := δ) hδPos 2
  obtain ⟨N_err, _, hNerr⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 24 * (1 + C_ctr) * (8 * (2 * (p.Mstk : ℝ) + 1)) / c_step_g + 1) (δ := δ) hδPos 1
  obtain ⟨N_wc, _, hNwc⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 12 * stkDevWidthCost q + 1) (δ := γ) hγPos 1
  obtain ⟨N_fv1, _, hNfv1⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (q.Bstk : ℝ) ^ p.Mstk + 1) (δ := p.eta1 / 8) (div_pos p.eta1_pos (by norm_num)) 8
  let N_ctr := max (max (max 100 N_cal4) (max N_reg (max N_bd N_ce))) (max (max N_sm N_err) (max N_wc N_fv1))
  refine ⟨N_ctr, by omega, fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 D₀ r hElig k₀ k hk0Lt hkLeAct st₀ hNotRet hTrack0
  have hkN : k ≤ N := hkLeAct.trans (stkResKAct_le_N q r)
  have hn100 : 100 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hnCal : N_cal4 ≤ n := by omega
  have hnReg : N_reg ≤ n := by omega
  have hnBd : N_bd ≤ n := by omega
  have hnCe : N_ce ≤ n := by omega
  have hnSm : N_sm ≤ n := by omega
  have hnErr : N_err ≤ n := by omega
  have hnWc : N_wc ≤ n := by omega
  have hnFv1 : N_fv1 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnGe1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one hn3
  have hLPos : 0 < egloL n := lt_of_lt_of_le zero_lt_one hLGe1
  have hLLog : egloL n ≤ Real.log (n : ℝ) := by
    have hSq := egloL_sq_eq_log (by omega : 1 ≤ n); nlinarith only [hLGe1, hSq]
  rcases hCal4 n hnCal hn with ⟨hR0RB2, hRB2Pos, _, _, _, _, _, _, _, _, _, _, hnSize, hnDen, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hWC := stkResWCrit_compare_full (RB2 := RB2) q hQD hn3 hM hDiv80k hMSize hnSize hm hkN r
  by_cases hk0Z : k₀ = 0
  · unfold stkResRawWinCenter stkResTVWinCenter
    dsimp only; rw [if_pos hk0Z, if_pos hk0Z, sub_self, abs_zero]
    have hFV0 : 0 ≤ stkResFV q n r.pathLen k := mul_nonneg (stkCV_pos q (by omega : 2 ≤ n) r.pathLen).le (egloEClock_pos _ _ _).le
    have hVSE0 : 0 ≤ stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k := by
      unfold stkResVScaleExact stkResVScaleFull stkBeta0Prod
      exact mul_nonneg (mul_nonneg (mul_nonneg (stkResVScale_nonneg _ _ _ _ _ _ _ _)
        (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _))
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _))
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    exact add_nonneg (mul_nonneg hFV0 hVSE0) (mul_nonneg (by norm_num) hWC.1.le)
  -- Active window with `0 < k₀`:
  rcases hReg n hnReg hn (RB2 := RB2) hm r hElig with ⟨_, hk0AddN, _, _, hkActLe, _, hAllReg, _, _⟩
  have hkLeN : k ≤ N := le_trans (le_trans hkLeAct hkActLe) hk0AddN
  have hk0LeN : k₀ ≤ N := le_trans hk0Lt.le hkLeN
  have hStkAll0 : StkResBoundAt hn M_dir RB2 m_micro D₀ p.Mstk hm C_stk_all k₀ st₀ :=
    (hBd n hnBd hn RB2 m_micro D₀ k₀ hm hR0RB2 hRB2Pos hk0LeN st₀ hTrack0).2
  have hTVBd : stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀ ≤ C_ctr * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k :=
    (hCe n hnCe hn D₀ r hElig k hk0Lt hkLeAct st₀ hStkAll0 hNotRet).2.2.2
  set ε_sm : ℝ := (n : ℝ) ^ (-δ)
  have hεSmPos : 0 < ε_sm := Real.rpow_pos_of_pos hnPos _
  have hSubLeMhi : ((k - k₀ : ℕ) : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
    have hki : k ≤ k₀ + Nat.floor ((n : ℝ) ^ (1 - γ)) := hkLeAct.trans hkActLe
    have h1 : k - k₀ ≤ Nat.floor ((n : ℝ) ^ (1 - γ)) := by omega
    have h2 : ((k - k₀ : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
    rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne', show -γ + 1 = 1 - γ by ring]; exact h2
  have hPlNE : r.template.nonRootPlacedSlots.Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    exact hk0Z (by dsimp [k₀]; unfold stkResK0; rw [hEmp]; simp)
  obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup r.template.nonRootPlacedSlots hPlNE
    (fun i => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)))
  have hk0GeDiv : n / certMassDen ≤ k₀ := by
    have hEqS : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region iStar)) = k₀ := hSup.symm
    exact (stage_entryTick_ge_div_of_pos (n := n) _ (hElig.2.2 iStar hiStar).1
      (hEqS.symm ▸ Nat.pos_of_ne_zero hk0Z)).trans_eq hEqS
  have hPNewNE : (stkResPNew r k₀).Nonempty := by
    have hPlT := (Finset.mem_filter.mp (Finset.mem_filter.mp hiStar).1).2
    unfold Band3PathTemplateRes.isPlaced at hPlT; split_ifs at hPlT with hOdd
    · let jS : Fin r.pathLen := ⟨iStar.1 / 2, by have := iStar.2; unfold StkResIdx.pathLen; omega⟩
      have hEqI : midSlot jS = iStar := Fin.ext (by dsimp [midSlot, jS]; omega)
      refine ⟨jS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPlT, fun hO => ?_⟩⟩
      have hLt := (Finset.mem_filter.mp hO).2.2
      rw [hEqI] at hLt
      have he : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region iStar)) = k₀ := hSup.symm
      exact (not_lt_of_ge he.ge) hLt
  have hFrozen : StkDevFrozen r k₀ k := fun j hj => by
    have hjPl : midSlot j ∈ r.template.nonRootPlacedSlots := stkDev_mid_mem (r := r) (Finset.mem_filter.mp hj).2.1
    have hF := concreteRhoCell_frozen_of_lt_entryTick hnDen (hElig.2.2 (midSlot j) hjPl).1 (hElig.2.2 iStar hiStar).1
      (hElig.2.2 (midSlot j) hjPl).2 (hSup.symm ▸ (Finset.mem_filter.mp hj).2.2)
    unfold concreteRhoCell unifiedStepCellDensityGen; congr 1
    refine Finset.sum_subset (Finset.range_mono hk0Lt.le) fun t htK htNot0 => ?_
    exact unifiedStageCellVel_eq_zero_of_ge_exitTick (hElig.2.2 (midSlot j) hjPl).1 (hElig.2.2 (midSlot j) hjPl).2
      (le_trans (hF.1.trans hSup.symm.le) (not_lt.mp fun h => htNot0 (Finset.mem_range.mpr h))) (lt_of_lt_of_le (Finset.mem_range.mp htK) hkLeN)
  have hSmBounds :
      2 * (D : ℝ) * C_lip_s * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) ≤ ε_sm ∧
      C_lip_s * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / (2 * ((D : ℝ) + 1)) ∧
      ((k - k₀ : ℕ) : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤ ε_sm ∧
      16 * (2 * (p.Mstk : ℝ) + 1) * ε_sm ≤ 1 := by
    have hB := hNsm n hnSm
    have hLogSq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe1]
    have hPowEq : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_sm := by dsimp [ε_sm, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
    have hLipPos : 0 ≤ C_lip_s := by dsimp [C_lip_s, c_min_s, c_b0, c_b1]; have := certBeta1LoConst_pos; have := certMaxStageRate_pos; unfold certEpsDir certMassDen; positivity
    have hQslPos : 0 ≤ C_qsl_b := by dsimp [C_qsl_b]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos; have := (lt_of_lt_of_le zero_lt_one p.huMax_ge1); have := p.eta1_pos; have := certMaxStageRate_pos; positivity
    have hC1 : 2 * ((D : ℝ) + 1) * C_lip_s + C_qsl_b + 1 ≤ (n : ℝ) ^ δ :=
      le_trans (le_mul_of_one_le_right (by positivity) hLogSq)
        (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hB)
    have hC2 : 16 * (2 * (p.Mstk : ℝ) + 1) + 1 ≤ (n : ℝ) ^ δ :=
      le_trans (le_mul_of_one_le_right (by positivity) hLogSq)
        (le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hB)
    have hD1Pos : (0 : ℝ) < 2 * ((D : ℝ) + 1) := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc 2 * (D : ℝ) * C_lip_s * (((k - k₀ : ℕ) : ℝ) / (n : ℝ))
          ≤ (2 * ((D : ℝ) + 1) * C_lip_s) * (n : ℝ) ^ (-γ) := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by norm_num)) hLipPos) hSubLeMhi (by positivity) (by positivity)
        _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_right (by linarith only [hC1,hQslPos]) (Real.rpow_nonneg hnPos.le _)
        _ = ε_sm := hPowEq
    · rw [le_div_iff₀ hD1Pos]
      have hSmLe1 : ε_sm ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnGe1R (neg_nonpos.mpr hδPos.le)
      calc C_lip_s * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) * (2 * ((D : ℝ) + 1))
          = (2 * ((D : ℝ) + 1) * C_lip_s) * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) := by ring
        _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul (by linarith only [hC1,hQslPos]) hSubLeMhi (by positivity) (by positivity)
        _ = ε_sm := hPowEq
        _ ≤ 1 := hSmLe1
    · have hLogLeSq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe1]
      have hCQ : (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
        have h1 : 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ C_qsl_b := by
          dsimp [C_qsl_b]; have hL0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
          linarith only [div_le_self hL0 (by linarith only [hnGe1R] : (1 : ℝ) ≤ 2 * (n : ℝ)), certMaxStageRate_pos]
        exact le_trans (mul_le_mul h1 hLogLeSq hLogPos.le hQslPos)
          (le_trans (mul_le_mul_of_nonneg_right (le_trans ((le_add_of_nonneg_left (mul_nonneg hD1Pos.le hLipPos)).trans (le_add_of_nonneg_right zero_le_one)) (le_max_left _ _)) (sq_nonneg _)) hB)
      calc _ = (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * Real.log (n : ℝ) * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) := by ring
        _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul hCQ hSubLeMhi (by positivity) (by positivity)
        _ = ε_sm := hPowEq
    · have hEq : ε_sm = 1 / (n : ℝ) ^ δ := by dsimp [ε_sm]; rw [Real.rpow_neg hnPos.le, one_div]
      rw [hEq, show 16 * (2 * (p.Mstk : ℝ) + 1) * (1 / (n : ℝ) ^ δ) = (16 * (2 * (p.Mstk : ℝ) + 1)) / (n : ℝ) ^ δ by ring,
          div_le_one (Real.rpow_pos_of_pos hnPos _)]; linarith only [hC2]
  have hεSmLe16 : ε_sm ≤ 1 / 16 := by
    have hm1 : (1 : ℝ) ≤ 2 * (p.Mstk : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hm1 hεSmPos.le
    linarith only [hmul,hSmBounds.2.2.2]
  have hSlots : StkDevSlots hn M_dir RB2 k₀ k ε_sm := fun c σ => by
    have hRat := band1SigProbStep_window_ratio hn hM hDiv80k hMSize hnSize hnDen hk0GeDiv hk0Lt.le hkLeN c σ
    have hSig0Pos : 0 < band1SigProbStep M_dir n k₀ c σ := lt_of_lt_of_le (pow_pos hRat.1 D) hRat.2.2.1
    have hSig := hRat.2.2.2 hSmBounds.2.1
    have hQLo := stkDev_survival_lower (M := M_dir) (R := RB2) hn3 hk0Lt.le hkLeN c hSmBounds.2.2.1
    have hQHi : concreteQSlCell hn M_dir RB2 k c ≤ concreteQSlCell hn M_dir RB2 k₀ c :=
      concreteQSlCell_anti hn hk0Lt.le c
    exact stkDev_slot_ratio hεSmPos.le hεSmLe16 hSig0Pos (Real.exp_pos _) (Real.exp_pos _)
      (le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hSmBounds.1 1) hSig0Pos.le) hSig.1)
      (le_trans hSig.2 (mul_le_mul_of_nonneg_right (add_le_add le_rfl hSmBounds.1) hSig0Pos.le))
      hQLo hQHi
  have hQ2 : ∀ c : PaperRefinedCell p.R0, concreteQSlCell hn M_dir RB2 k₀ c ≤ 2 * concreteQSlCell hn M_dir RB2 k c := fun c => by
    have h1 := stkDev_survival_upper hεSmPos.le (by linarith only [hεSmLe16]) (Real.exp_pos _).le
      (stkDev_survival_lower (M := M_dir) (R := RB2) hn3 hk0Lt.le hkLeN c hSmBounds.2.2.1)
    exact le_trans h1 (mul_le_mul_of_nonneg_right (by linarith only [hεSmLe16]) (Real.exp_pos _).le)
  have hVToW : stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k ≤
      (egloL n / c_step_g) * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k := by
    have h1 := (hAllReg k hk0Lt hkLeAct).2.2.1
    have h2 := (hAllReg k hk0Lt hkLeAct).2.2.2.1
    have hV0 : 0 ≤ stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k := by
      unfold stkResVScaleFull; exact mul_nonneg (mul_nonneg (stkResVScale_nonneg _ _ _ _ _ _ _ _)
        (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _))
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _)
    have hM1 : (c_step_g / egloL n) * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k ≤ stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k :=
      le_trans (mul_le_mul_of_nonneg_right h1 hV0) (h2 ▸ hWC.2.1)
    have hM2 := mul_le_mul_of_nonneg_left hM1 (show 0 ≤ egloL n / c_step_g by positivity)
    have hCanc : (egloL n / c_step_g) * ((c_step_g / egloL n) * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k) =
        stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k := by field_simp [hcStepPos.ne', hLPos.ne']
    exact hCanc.symm.trans_le hM2
  have hFVLe1 : stkResFV q n r.pathLen k ≤ 1 := by
    have hE := (egloEClock_bounds p (n := n) (k := k) (by omega : 1 < n) le_rfl hkLeN).2.1
    have hLPow : (egloL n) ^ 15 ≤ (Real.log (n : ℝ)) ^ 8 := by
      calc (egloL n) ^ 15 ≤ (egloL n) ^ 16 := pow_le_pow_right₀ hLGe1 (by decide)
        _ = ((egloL n) ^ 2) ^ 8 := by ring
        _ = (Real.log (n : ℝ)) ^ 8 := by rw [egloL_sq_eq_log (by omega)]
    have hCV : stkCV q n r.pathLen ≤ (Real.log (n : ℝ)) ^ 8 * ((q.Bstk : ℝ) ^ p.Mstk) := by
      unfold stkCV; exact mul_le_mul hLPow (pow_le_pow_right₀ hBGe1 (Nat.sub_le p.Mstk r.pathLen)) (by positivity) (by positivity)
    have hB := hNfv1 n hnFv1
    have hRpow : (n : ℝ) ^ (-(p.eta1 / 8)) = 1 / ((n : ℝ) ^ (p.eta1 / 8)) := by rw [Real.rpow_neg hnPos.le, one_div]
    unfold stkResFV
    calc stkCV q n r.pathLen * egloEClock p n k
        ≤ ((Real.log (n : ℝ)) ^ 8 * ((q.Bstk : ℝ) ^ p.Mstk)) * (n : ℝ) ^ (-(p.eta1 / 8)) :=
          mul_le_mul hCV hE (egloEClock_pos _ _ _).le (by positivity)
      _ = (((q.Bstk : ℝ) ^ p.Mstk) * (Real.log (n : ℝ)) ^ 8) / ((n : ℝ) ^ (p.eta1 / 8)) := by rw [hRpow]; ring
      _ ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hnPos _)).mpr (le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) hB)
  -- Combine parent `StkTrackAt` with `stkDev_exact_close`, `stkDev_width_sum`, and `stkDev_tv_close`!
  set I := stkDevIdeal hn RB2 r k₀ k
  have hINN : 0 ≤ I := stkDevIdeal_nonneg_prod hn RB2 r k₀ k
  have hFVMono : stkResFV q n r.pathLen k₀ ≤ stkResFV q n r.pathLen k :=
    mul_le_mul_of_nonneg_left (egloEClock_mono p (by omega) hk0Lt.le) (stkCV_pos q (by omega : 2 ≤ n) r.pathLen).le
  have hRawSubSumTV :
      |stkResRawWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀ -
        (∑ τ : StkDevChoice r k₀, stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r k₀ τ) k₀ st₀) * I| ≤
      stkResFV q n r.pathLen k *
        ((∑ τ : StkDevChoice r k₀, stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r k₀ τ) k₀) * I) +
      2 * (∑ τ : StkDevChoice r k₀, stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r k₀ τ) k₀) * I := by
    have hRawEq : stkResRawWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀ =
        (∑ τ : StkDevChoice r k₀, stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r k₀ τ) st₀) * I := by
      unfold stkResRawWinCenter; dsimp only; rw [if_neg hk0Z] <;> rfl
    rw [hRawEq, ← sub_mul, abs_mul, abs_of_nonneg hINN, ← Finset.sum_sub_distrib]
    have hPerPar : ∀ τ : StkDevChoice r k₀,
        |stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r k₀ τ) st₀ -
          stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r k₀ τ) k₀ st₀| ≤
        stkResFV q n r.pathLen k * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r k₀ τ) k₀ +
        2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r k₀ τ) k₀ := fun τ => by
      have hTr := hTrack0 (stkResParentIdx r k₀ τ) (stkResParentIdx_isGood hElig.1 k₀ τ)
        (stkDev_parent_not_retired hElig (stkResTargetRel_refl r) hk0Lt.le hNotRet τ)
      unfold stkResDev stkResBarrierExact at hTr
      have hV0 : 0 ≤ stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r k₀ τ) k₀ := by
        unfold stkResVScaleExact stkResVScaleFull stkBeta0Prod
        exact mul_nonneg (mul_nonneg (mul_nonneg (stkResVScale_nonneg _ _ _ _ _ _ _ _)
          (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k₀ _))
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k₀ _ _))
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      exact le_trans hTr (add_le_add (mul_le_mul_of_nonneg_right hFVMono hV0) le_rfl)
    calc _
        ≤ (∑ τ : StkDevChoice r k₀, |stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r k₀ τ) st₀ -
            stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r k₀ τ) k₀ st₀|) * I :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hINN
      _ ≤ (∑ τ : StkDevChoice r k₀, (stkResFV q n r.pathLen k * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r k₀ τ) k₀ +
            2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r k₀ τ) k₀)) * I :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun τ _ => hPerPar τ) hINN
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hExCl := (stkDev_exact_close (hn := hn) (R := RB2) hm r hFrozen hεSmPos.le hSmBounds.2.2.2 hεSmLe16 hSlots).upper
  have hTVCl := stkDev_tv_close hn RB2 hm r st₀ hk0Z hFrozen hεSmPos.le hSmBounds.2.2.2 hεSmLe16 hSlots
  have hWdSum := stkDev_width_sum (R := RB2) q hn3 hM hDiv80k hMSize hnSize hnDen hm r hElig hk0GeDiv hk0Lt.le hkLeN hPNewNE
    (Real.rpow_nonneg hnPos.le (-γ)) (Real.rpow_le_one_of_one_le_of_nonpos hnGe1R (neg_nonpos.mpr hγPos.le)) hSubLeMhi hQ2
  have hWdSum' : 2 * (∑ τ : StkDevChoice r k₀, stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r k₀ τ) k₀) * I ≤
      stkDevWidthCost q * (n : ℝ) ^ (-γ) * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k := hWdSum
  have hExLeFull : stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k ≤ stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k := by
    unfold stkResVScaleExact
    refine mul_le_of_le_one_right ?_ (stkBeta0Prod_bounds hn hM hDiv80k hMSize hnSize hkLeN r).2
    unfold stkResVScaleFull
    exact mul_nonneg (mul_nonneg (stkResVScale_nonneg _ _ _ _ _ _ _ _)
      (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _))
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _)

  have hErrSmall : (1 + C_ctr) * stkDevError ε_sm * (egloL n / c_step_g) ≤ (1 / 24 : ℝ) := by
    have hB := hNerr n hnErr
    have h1 : 24 * (1 + C_ctr) * (8 * (2 * (p.Mstk : ℝ) + 1)) / c_step_g * egloL n ≤ (n : ℝ) ^ δ :=
      le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hLLog hLPos.le (by positivity)) (by simpa only [pow_one] using hB)
    have hEq : ε_sm = 1 / (n : ℝ) ^ δ := by dsimp [ε_sm]; rw [Real.rpow_neg hnPos.le, one_div]
    unfold stkDevError; rw [hEq]
    have hDiv := (div_le_one (Real.rpow_pos_of_pos hnPos δ)).mpr h1
    have hEq2 : 24 * ((1 + C_ctr) * (8 * (2 * (p.Mstk : ℝ) + 1) * (1 / (n : ℝ) ^ δ)) * (egloL n / c_step_g)) =
        (24 * (1 + C_ctr) * (8 * (2 * (p.Mstk : ℝ) + 1)) / c_step_g * egloL n) / (n : ℝ) ^ δ := by ring
    linarith only [hDiv,hEq2]
  have hWcSmall : stkDevWidthCost q * (n : ℝ) ^ (-γ) ≤ (1 / 12 : ℝ) := by
    have hB := hNwc n hnWc
    have h1 : 12 * stkDevWidthCost q ≤ (n : ℝ) ^ γ :=
      le_trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) (stkDevWidthCost_nonneg q)) hLogGe1)
        (le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hLogPos.le) (by simpa only [pow_one] using hB))
    have hEq : (n : ℝ) ^ (-γ) = 1 / (n : ℝ) ^ γ := by rw [Real.rpow_neg hnPos.le, one_div]
    rw [hEq]
    have hDiv := (div_le_one (Real.rpow_pos_of_pos hnPos γ)).mpr h1
    have hEq2 : 12 * (stkDevWidthCost q * (1 / (n : ℝ) ^ γ)) = (12 * stkDevWidthCost q) / (n : ℝ) ^ γ := by ring
    linarith only [hDiv,hEq2]
  have hFV0 : 0 ≤ stkResFV q n r.pathLen k := mul_nonneg (stkCV_pos q (by omega : 2 ≤ n) r.pathLen).le (egloEClock_pos _ _ _).le
  have hErr0 : 0 ≤ stkDevError ε_sm := by unfold stkDevError; positivity
  have hTri : |stkResRawWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀ -
        stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀| ≤
      |stkResRawWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀ -
        (∑ τ : StkDevChoice r k₀, stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r k₀ τ) k₀ st₀) * I| +
      |(∑ τ : StkDevChoice r k₀, stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r k₀ τ) k₀ st₀) * I -
        stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀| := abs_sub_le _ _ _
  have hT1 : stkResFV q n r.pathLen k *
      ((∑ τ : StkDevChoice r k₀, stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r k₀ τ) k₀) * I) ≤
      stkResFV q n r.pathLen k * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k +
      stkDevError ε_sm * (egloL n / c_step_g) * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k := by
    have hA := mul_le_mul_of_nonneg_left hExCl hFV0
    have hB : stkDevError ε_sm * (stkResFV q n r.pathLen k * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k) ≤
        stkDevError ε_sm * (egloL n / c_step_g) * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k := by
      have hEx0 : 0 ≤ stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k := by
        unfold stkResVScaleExact stkResVScaleFull stkBeta0Prod
        exact mul_nonneg (mul_nonneg (mul_nonneg (stkResVScale_nonneg _ _ _ _ _ _ _ _)
          (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _))
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _))
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      have h1 := le_trans (mul_le_of_le_one_left hEx0 hFVLe1) (le_trans hExLeFull hVToW)
      exact (mul_le_mul_of_nonneg_left h1 hErr0).trans_eq (by ring)
    have hDist : stkResFV q n r.pathLen k * ((1 + stkDevError ε_sm) * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k) =
        stkResFV q n r.pathLen k * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k +
        stkDevError ε_sm * (stkResFV q n r.pathLen k * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r k) := by ring
    linarith only [hA, hB, hDist]
  have hT2 : stkDevError ε_sm * stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀ ≤
      C_ctr * stkDevError ε_sm * (egloL n / c_step_g) * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k :=
    (mul_le_mul_of_nonneg_left (le_trans hTVBd (mul_le_mul_of_nonneg_left hVToW hCctrPos.le)) hErr0).trans_eq (by ring)
  have hSumW : stkDevError ε_sm * (egloL n / c_step_g) * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k +
      stkDevWidthCost q * (n : ℝ) ^ (-γ) * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k +
      C_ctr * stkDevError ε_sm * (egloL n / c_step_g) * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k ≤
      (1 / 8 : ℝ) * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k := by
    have hCoef : (1 + C_ctr) * stkDevError ε_sm * (egloL n / c_step_g) + stkDevWidthCost q * (n : ℝ) ^ (-γ) ≤ (1 / 8 : ℝ) := by
      linarith only [hErrSmall, hWcSmall]
    have hM := mul_le_mul_of_nonneg_right hCoef hWC.1.le
    have hDist : ((1 + C_ctr) * stkDevError ε_sm * (egloL n / c_step_g) + stkDevWidthCost q * (n : ℝ) ^ (-γ)) *
          stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k =
        stkDevError ε_sm * (egloL n / c_step_g) * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k +
        stkDevWidthCost q * (n : ℝ) ^ (-γ) * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k +
        C_ctr * stkDevError ε_sm * (egloL n / c_step_g) * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k := by ring
    linarith only [hM, hDist]
  have hTVCl' : |(∑ τ : StkDevChoice r k₀, stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r k₀ τ) k₀ st₀) * I -
        stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀| ≤
      stkDevError ε_sm * stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀ := hTVCl
  linarith only [hTri, hRawSubSumTV, hT1, hWdSum', hTVCl', hT2, hSumW]

end NoThreeInLine.Closure
