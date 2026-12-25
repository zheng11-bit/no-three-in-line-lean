import NoThreeInLine.Closure.ConcreteStkDevImage

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

set_option maxHeartbeats 138000000 in
/-- **UNIFIED WEIGHTED LATE-WINDOW UPPER DISCHARGE (`stkRes_weighted_late_hi_discharge`)**:
    Given the shared `seqGrid_singleStage_params_discharge` grid at `(r_ref, r_tgt, hRel, wt, W_max, v_center)`
    with `k₁ < k ≤ k_act`, constructs `(H_hi : Fin 3 → ..., w_hi, E_hi, E'_hi)` satisfying
    `kvConst ≤ (1/72) G`, `|E[H_hi 0] - v_center| ≤ (1/16) G`, `E[H_hi 1] + E[H_hi 2] ≤ (1/16) G`,
    and the deterministic weighted upper sandwich — with ZERO `hTrack0` needed at `k₀ > 0`! -/
theorem stkRes_weighted_late_hi_discharge
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) (C_wt_l C_bj : ℝ) (hCwtl : 1 ≤ C_wt_l) (hCbj : 0 ≤ C_bj) :
    stkResWeightedLateHiProp hM hDiv80k hMSize q hQD D₀ C_wt_l C_bj hCwtl hCbj := by
  unfold stkResWeightedLateHiProp
  intro p d C_con C_stk1 C_stk_all γ δ
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set K_ref := (paperRefinedCellFinset p.R0 M_dir).card
  set c_step_g : ℝ := (2 * Real.exp q.K1) ^ (-(q.Mfac : ℤ))
  set C_rat : ℝ := max 1 (certMaxStageRate / certBeta1LoConst)
  have hCmsrPos : 0 < certMaxStageRate := certMaxStageRate_pos
  have hcStepPos : 0 < c_step_g := by dsimp [c_step_g]; positivity
  obtain ⟨c_area, C_area, N_cal4, _, _, hNcal100, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨N_reg, _, hReg⟩ := stkRes_devWindow_regime_data hM hDiv80k hMSize q hQD
  let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ D)
  let C_b1_late : ℝ := 2 * (K_ref : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt + 2 * (certMaxStageRate / (0.225 * certEpsDir))
  let K_fac : ℝ := max 2 (2 / ((0.225 * certEpsDir) ^ D))
  let c_old : ℝ := min 1 (min (1 / (20000 * (certMassDen : ℝ))) (certBeta1LoConst / (2 * (certMassDen : ℝ))))
  let C_w : ℝ := max 64 C_stk1
  let B_pt : ℝ := max 1 (2 * C_pt)
  obtain ⟨C_e0_l, hCe0_def⟩ : ∃ x : ℝ, x = max ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac)
    (((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_stk_all * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac)) := ⟨_, rfl⟩
  let C_e1_l : ℝ := ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (2 * p.Mstk + 1)) * (K_fac ^ q.Mfac) * B_pt
  let C_e2_l : ℝ := (q.Mfac : ℝ) * ((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_stk_all * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac) * C_b1_late
  let C_ep_l : ℝ := (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) * (1 + C_b1_late) *
    ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) *
    (C_w ^ p.Mstk) * (8 * (2 * C_rat) ^ q.Mfac)
  have hcOldPos : 0 < c_old := by dsimp [c_old]; have := certBeta1LoConst_pos; unfold certMassDen; positivity
  have hCwtl0_l : 0 ≤ C_wt_l := le_trans zero_le_one hCwtl
  have hCrat0_l : 0 ≤ C_rat := le_trans zero_le_one (le_max_left 1 _)
  have hCpt0_l : 0 ≤ C_pt := by dsimp only [C_pt]; unfold certEpsDir; positivity
  have hCb10_l : 0 ≤ C_b1_late := by dsimp only [C_b1_late]; unfold certEpsDir; positivity
  have hKfac0_l : 0 ≤ K_fac := le_trans (by norm_num) (le_max_left 2 _)
  have hCw0_l : 0 ≤ C_w := le_trans (by norm_num) (le_max_left 64 _)
  have hBpt0_l : 0 ≤ B_pt := le_trans zero_le_one (le_max_left 1 _)
  have hCstkAll0_l : 0 ≤ C_stk_all := by dsimp only [C_stk_all]; positivity
  have hCstk10_l : 0 ≤ C_stk1 := by dsimp only [C_stk1, C_con]; positivity
  have hCe0_left : (2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac ≤ C_e0_l := hCe0_def ▸ le_max_left _ _
  have hCe0_right : ((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_stk_all * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac) ≤ C_e0_l := hCe0_def ▸ le_max_right _ _
  have hCe0_0_l : 0 ≤ C_e0_l := le_trans (by positivity) hCe0_left
  clear hCe0_def
  have hCe1_0_l : 0 ≤ C_e1_l := by dsimp only [C_e1_l]; positivity
  have hCe2_0_l : 0 ≤ C_e2_l := by dsimp only [C_e2_l]; positivity
  have hCep0_l : 0 ≤ C_ep_l := by dsimp only [C_ep_l]; positivity
  obtain ⟨C_lhi_tot, hClhi_def⟩ : ∃ x : ℝ, x = C_wt_l * max 1 (max (C_e0_l + C_e1_l + C_e2_l) C_ep_l) := ⟨_, rfl⟩
  have hClhiPos : 0 < C_lhi_tot := hClhi_def ▸ mul_pos (lt_of_lt_of_le zero_lt_one hCwtl) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hCepLeLhi : C_wt_l * C_ep_l ≤ C_lhi_tot := hClhi_def ▸ mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right _ _)) hCwtl0_l
  have hCe0LeLhi : C_wt_l * C_e0_l ≤ C_lhi_tot := hClhi_def ▸ mul_le_mul_of_nonneg_left (le_trans (by linarith only [hCe1_0_l, hCe2_0_l]) (le_trans (le_max_left _ _) (le_max_right _ _))) hCwtl0_l
  have hCe1LeLhi : C_wt_l * C_e1_l ≤ C_lhi_tot := hClhi_def ▸ mul_le_mul_of_nonneg_left (le_trans (by linarith only [hCe0_0_l, hCe2_0_l]) (le_trans (le_max_left _ _) (le_max_right _ _))) hCwtl0_l
  have hCe2LeLhi : C_wt_l * C_e2_l ≤ C_lhi_tot := hClhi_def ▸ mul_le_mul_of_nonneg_left (le_trans (by linarith only [hCe0_0_l, hCe1_0_l]) (le_trans (le_max_left _ _) (le_max_right _ _))) hCwtl0_l
  clear hClhi_def
  -- Thresholds for KV (`1/72`), mean-match (`1/16`), `E_1` (`1/32`), `E_2` (`1/16`), `E_join` (`1/64`):
  let C_kv_l : ℝ := 72 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_lhi_tot / c_step_g + 1)
  obtain ⟨N_kv, _, hNkv⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_kv_l) (δ := p.eta1 / 24) (by have := p.eta1_pos; positivity) (d + 4 * q.Mfac + 1)
  obtain ⟨N_e1, _, hNe1⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 64 * C_wt_l * C_e1_l * (2 * C_rat) ^ q.Mfac / c_step_g + 1)
    (δ := 1 - p.eta1 / 4) (by linarith only [p.eta1_lt_one_div_seven]) (4 * q.Mfac + 1)
  let C_qsl_b : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip + certMaxStageRate + 1
  obtain ⟨N_e2, _, hNe2⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := max (32 * C_wt_l * C_e2_l / c_step_g + 1) (C_qsl_b + 1))
    (δ := δ) (by dsimp [δ, γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity) 2
  let C_mm : ℝ := 64 * C_wt_l * (40 * (q.Mfac : ℝ) * (C_e0_l + 1) +
    4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 1) / c_step_g +
    40 * ((q.Mfac : ℝ) + ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 1
  obtain ⟨N_mm, _, hNmm⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_mm) (δ := δ) (by dsimp [δ, γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity) 2
  obtain ⟨N_bj, _, hNbj⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 128 * C_bj / c_step_g + 4) (δ := p.eta1) p.eta1_pos 1
  let N_lhi : ℕ := max (max N_cal4 N_reg) (max (max N_kv N_e1) (max (max N_e2 N_mm) N_bj))
  refine ⟨N_lhi, le_trans hNcal100 (le_trans (le_max_left _ _) (le_max_left _ _)), fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 spec lam ε_win rStop hQSlLo rk r_tgt hRel wt W_max v_center pref₀ r_ref k₀ k k_act k₁ st₀ m₁ hmLe hk1Lt hW0 hWtB hWtScaleK hJoinZero hCenterPos hPos0 hHS0 hPre0 hStk0 hStk1_0 hNotRet0 A_win hAWin hASub hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 ρ_min D_lo D_hi μ_grid pHi _ _ hPtApprox hPtMax0 hWitApprox0 hWitSumAll hEnvS
  rcases prefixFiberProb_pos_invariants hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 le_rfl hPos0 with
    ⟨hInit0, hInv0, hDisj0, hInv1_0, hPlEmp0⟩
  have hnL : max N_cal4 N_reg ≤ n := le_trans (le_max_left _ _) hnGe
  have hnR : max (max N_kv N_e1) (max (max N_e2 N_mm) N_bj) ≤ n := le_trans (le_max_right _ _) hnGe
  have hnCal : N_cal4 ≤ n := le_trans (le_max_left _ _) hnL
  have hnReg : N_reg ≤ n := le_trans (le_max_right _ _) hnL
  have hnKv : N_kv ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR)
  have hnE1 : N_e1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR)
  have hnR2 : max (max N_e2 N_mm) N_bj ≤ n := le_trans (le_max_right _ _) hnR
  have hnE2 : N_e2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR2)
  have hnMm : N_mm ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR2)
  have hnBj : N_bj ≤ n := le_trans (le_max_right _ _) hnR2
  have hn100 : 100 ≤ n := le_trans hNcal100 hnCal
  have hn3 : 3 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  have hLPos : 0 < egloL n := lt_of_lt_of_le zero_lt_one hLGe1
  rcases hCal4 n hnCal hn with ⟨hR0RB2, hRB2Pos, hRB2LeRbdy, hRbdyLeN, hmRB2LeN, _, _, hRB2955,
    hMicroSqDiv, hMomMicro, hMomBdy, _, hSn, hnDen, _, _, _, _, hBetaCap, _, hQslSmall, _, _, _, _, _⟩
  set R_bdy := Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
  set m_hi := Nat.floor ((n : ℝ) ^ (1 - γ))
  set B_inv : ℝ := (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)
  have hBinv1 : 1 ≤ B_inv := by
    have h1 : (1 : ℝ) ≤ (2 * C_rat) ^ q.Mfac := one_le_pow₀ (by linarith only [show (1 : ℝ) ≤ C_rat from le_max_left 1 _])
    have h2 : (1 : ℝ) ≤ (egloL n) ^ (7 * q.Mfac) := one_le_pow₀ hLGe1
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 4) := Real.one_le_rpow hn1 (by have := p.eta1_pos; positivity)
    dsimp only [B_inv]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hElig : StkResDevEligible r_ref := rk.2.1
  have hk0Lt : k₀ < k := rk.2.2.1
  have hkLeAct : k ≤ k_act := rk.2.2.2
  rcases hReg n hnReg hn (RB2 := RB2) hm r_ref hElig with ⟨hmGap, hk0AddN, hk0Lt1, hk1LeAct, hkActLe, _, hAllReg, _, hInvProdRef⟩
  change m_hi + 2 ≤ n / certMassDen at hmGap
  change k₀ + m_hi ≤ N at hk0AddN
  change k₀ < k₁ at hk0Lt1; change k₁ ≤ k_act at hk1LeAct; change k_act ≤ k₀ + m_hi at hkActLe
  have hm₁LeMhi : m₁ ≤ m_hi := by dsimp only [m₁, m_hi]; omega
  have hm₁LeGap : m₁ + 2 ≤ n / certMassDen := (Nat.add_le_add_right hm₁LeMhi 2).trans hmGap
  have hkLeN : k ≤ N := le_trans hkLeAct (le_trans hkActLe hk0AddN)
  have hk0LtN : k₀ < N := by omega
  have hDisjCells : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂) :=
    fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hpHi0 : ∀ i, 0 ≤ pHi i := fun i =>
    (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).1
  set S1_tgt := r_tgt.template.nonRootOpenSlots.sigma fun i =>
    Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r_tgt.template.sig i d = true
  set P_fac_tgt : ℝ := (∏ i ∈ r_tgt.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_tgt.template.region i))) *
    (∏ e ∈ S1_tgt, concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region e.1)) e.2)
  set V_tgt : ℝ := P_fac_tgt * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k
  set V_ref : ℝ := stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_ref k
  set G : ℝ := stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r_ref k
  have hInvTgt := hRel.invProd (hInvRef := ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdRef k hk1Lt.le hkLeAct⟩)
  have hVtgtEq : stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_tgt k = V_tgt := by
    unfold stkResVScaleFull; dsimp only [V_tgt, P_fac_tgt, S1_tgt]; rw [Finset.prod_sigma]; ring
  have hVtgt0 : 0 ≤ V_tgt := mul_nonneg
    (mul_nonneg (Finset.prod_nonneg fun i hi => (hInvTgt.1 i hi).le) (Finset.prod_nonneg fun e he => (hInvTgt.2.1 e he).le))
    (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r_tgt k)
  have hVref0 : 0 ≤ V_ref := by
    dsimp only [V_ref]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.2]
    exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k hk0Lt hkLeAct).1 i hi).le)
      (Finset.prod_nonneg fun e he => ((hAllReg k hk0Lt hkLeAct).2.1 e he).le))
      (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r_ref k)
  have hGPos : 0 ≤ G := by
    dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1]
    exact mul_nonneg (le_trans (by positivity) (hAllReg k hk0Lt hkLeAct).2.2.1) hVref0
  have hVrefToG : V_ref ≤ (egloL n / c_step_g) * G := by
    have hGVLo : c_step_g / egloL n ≤ stkResGV q r_ref k := (hAllReg k hk0Lt hkLeAct).2.2.1
    dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1]
    have hM := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGVLo hVref0) (show 0 ≤ egloL n / c_step_g by positivity)
    have hEq : (egloL n / c_step_g) * (c_step_g / egloL n * V_ref) = V_ref := by field_simp [hcStepPos.ne', hLPos.ne']
    exact hEq.symm.trans_le hM
  have hWtVtgtToRef : W_max * V_tgt ≤ C_wt_l * V_ref := by rw [← hVtgtEq]; exact hWtScaleK
  have hWtVtgtToG : W_max * V_tgt ≤ (C_wt_l * egloL n / c_step_g) * G := by
    calc W_max * V_tgt ≤ C_wt_l * V_ref := hWtVtgtToRef
      _ ≤ C_wt_l * ((egloL n / c_step_g) * G) := mul_le_mul_of_nonneg_left hVrefToG hCwtl0_l
      _ = (C_wt_l * egloL n / c_step_g) * G := by ring
  have hQSlWinK : ∀ c : PaperRefinedCell p.R0, (1 / 2 : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c ≤ concreteQSlCell hn M_dir RB2 k c := fun c =>
    (concreteQSlCell_window_ratio hn3 M_dir RB2 k₀ m₁ (by dsimp [m₁]; omega) c (by
      have h1 : (m₁ : ℝ) ≤ (m_hi : ℝ) := Nat.cast_le.mpr hm₁LeMhi
      have hB0 : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos; have := (lt_of_lt_of_le zero_lt_one p.huMax_ge1); have := p.eta1_pos; positivity
      exact le_trans (mul_le_mul_of_nonneg_right h1 hB0) (le_trans (le_trans hQslSmall (min_le_left _ _)) (by norm_num)))
      k (by omega) (by dsimp [m₁]; omega)).1
  have hEpsSmall : 10 * ε_win ≤ 1 / 4 := by
    have hB := hNmm n hnMm
    have hC40 : (40 : ℝ) ≤ C_mm := by
      dsimp only [C_mm]; have := q.Mfac_ge_66
      have h1 : (40 : ℝ) ≤ 40 * ((q.Mfac : ℝ) + ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) := by
        have : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (by omega : 1 ≤ q.Mfac)
        linarith only [this,show (0 : ℝ) ≤ ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) by positivity]
      have hRem0 : 0 ≤ 64 * C_wt_l * (40 * (q.Mfac : ℝ) * (C_e0_l + 1) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 1) / c_step_g :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCwtl0_l) (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (add_nonneg hCe0_0_l zero_le_one)) (mul_nonneg (by norm_num) (by positivity))) zero_le_one)) hcStepPos.le
      linarith only [h1, hRem0]
    have h40 : (40 : ℝ) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hLogGe1)) (le_trans (mul_le_mul_of_nonneg_right hC40 (by positivity)) hB)
    have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
    rw [hEq, mul_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h40]
  have hMicroBinv : ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv ≤
      8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) := by
    have hExp : (n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4) = (n : ℝ) ^ (-(p.eta1 / 12)) := by rw [← Real.rpow_add hnPos]; congr 1; ring
    calc ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv ≤ (8 * (n : ℝ) ^ (-(p.eta1 / 3))) * B_inv := mul_le_mul_of_nonneg_right hMicroSqDiv (by positivity)
      _ = 8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4)) := by dsimp [B_inv]; ring
      _ = _ := by rw [hExp]
  have hKvLate : ∀ (E E' : ℝ), 0 ≤ E → 0 ≤ E' → E ≤ C_lhi_tot * V_ref →
      E' ≤ (C_wt_l * C_ep_l) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * V_ref →
      kvConst d * Real.sqrt (E * E') * lam ^ d ≤ (1 / 72 : ℝ) * G := fun E E' hE0 hE'0 hEB hE'B => by
    have hEpLe : C_wt_l * C_ep_l ≤ C_lhi_tot := hCepLeLhi
    have hE_G : E ≤ (C_lhi_tot / c_step_g) * egloL n * G := by
      have := le_trans hEB (mul_le_mul_of_nonneg_left hVrefToG hClhiPos.le); exact this.trans_eq (by ring)
    have hE'_G : E' ≤ (C_lhi_tot / c_step_g) * (egloL n) ^ (7 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 12)) * G := by
      have h1 := le_trans hE'B (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEpLe (pow_nonneg hLPos.le (7 * q.Mfac))) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hVref0)
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left hVrefToG (by positivity))
      have hPow : (egloL n) ^ (7 * q.Mfac) * egloL n = (egloL n) ^ (7 * q.Mfac + 1) := (pow_succ _ _).symm
      calc E' ≤ (C_lhi_tot / c_step_g) * ((egloL n) ^ (7 * q.Mfac) * egloL n) * (n : ℝ) ^ (-(p.eta1 / 12)) * G := h2.trans_eq (by ring)
        _ = _ := by rw [hPow]
    have hL2 : (egloL n) ^ (7 * q.Mfac + 2) ≤ (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) := by
      calc (egloL n) ^ (7 * q.Mfac + 2) ≤ (egloL n) ^ (2 * (8 * q.Mfac + 2)) := pow_le_pow_right₀ hLGe1 (by omega)
        _ = ((egloL n) ^ 2) ^ (8 * q.Mfac + 2) := by rw [pow_mul]
        _ = (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) := by rw [egloL_sq_eq_log (by omega)]
    have hProd : E * E' ≤ ((C_lhi_tot / c_step_g) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 24)) * G) ^ 2 := by
      have hRpowSq : ((n : ℝ) ^ (-(p.eta1 / 24))) ^ 2 = (n : ℝ) ^ (-(p.eta1 / 12)) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(p.eta1 / 24))) 2, ← Real.rpow_mul hnPos.le]; congr 1; push_cast; ring
      have hLogSq : ((Real.log (n : ℝ)) ^ (4 * q.Mfac + 1)) ^ 2 = (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) := by rw [← pow_mul]; congr 1; ring
      have hLPow : egloL n * (egloL n) ^ (7 * q.Mfac + 1) = (egloL n) ^ (7 * q.Mfac + 2) := by rw [← pow_succ']
      calc E * E' ≤ ((C_lhi_tot / c_step_g) * egloL n * G) * ((C_lhi_tot / c_step_g) * (egloL n) ^ (7 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 12)) * G) :=
            mul_le_mul hE_G hE'_G hE'0 (by positivity)
        _ = (C_lhi_tot / c_step_g) ^ 2 * (egloL n * (egloL n) ^ (7 * q.Mfac + 1)) * (n : ℝ) ^ (-(p.eta1 / 12)) * G ^ 2 := by ring
        _ ≤ (C_lhi_tot / c_step_g) ^ 2 * (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) * (n : ℝ) ^ (-(p.eta1 / 12)) * G ^ 2 := by
            rw [hLPow]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (by positivity)) (Real.rpow_nonneg hnPos.le _)) (sq_nonneg _)
        _ = ((C_lhi_tot / c_step_g) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 24)) * G) ^ 2 := by rw [mul_pow, mul_pow, mul_pow, hLogSq, hRpowSq]
    have hSqrt := le_trans (Real.sqrt_le_sqrt hProd) (by rw [Real.sqrt_sq (by positivity)])
    have hLamEq : lam ^ d = ((2 * (d : ℝ) + 20) ^ d) * (Real.log (n : ℝ)) ^ d := by dsimp only [lam]; rw [mul_pow]
    have hKVPos : 0 ≤ kvConst d := kvConst_nonneg d
    calc kvConst d * Real.sqrt (E * E') * lam ^ d
        ≤ kvConst d * ((C_lhi_tot / c_step_g) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 24)) * G) * (((2 * (d : ℝ) + 20) ^ d) * (Real.log (n : ℝ)) ^ d) := by
          rw [hLamEq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrt hKVPos) (by positivity)
      _ = (1 / 72 : ℝ) * ((72 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_lhi_tot / c_step_g)) * (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1)) * (n : ℝ) ^ (-(p.eta1 / 24)) * G := by
          rw [show d + 4 * q.Mfac + 1 = (4 * q.Mfac + 1) + d by omega, pow_add]; ring
      _ ≤ (1 / 72 : ℝ) * (n : ℝ) ^ (p.eta1 / 24) * (n : ℝ) ^ (-(p.eta1 / 24)) * G := by
          have h1 : (72 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_lhi_tot / c_step_g)) * (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) ≤ C_kv_l * (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) := by
            dsimp only [C_kv_l]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (mul_nonneg (mul_nonneg (by norm_num) hKVPos) (pow_nonneg (by positivity) d))) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans h1 (hNkv n hnKv)) (by norm_num)) (Real.rpow_nonneg hnPos.le _)) hGPos
      _ = (1 / 72 : ℝ) * G := by rw [mul_assoc ((1 / 72 : ℝ)), ← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hEpToLate : (C_wt_l * C_ep_l) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ C_lhi_tot := by
    have hEpLe : C_wt_l * C_ep_l ≤ C_lhi_tot := hCepLeLhi
    have hKv := hNkv n hnKv
    have hL7 : (egloL n) ^ (7 * q.Mfac) ≤ (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) := by
      calc (egloL n) ^ (7 * q.Mfac) ≤ (egloL n) ^ (2 * (d + 4 * q.Mfac + 1)) := pow_le_pow_right₀ hLGe1 (by omega)
        _ = ((egloL n) ^ 2) ^ (d + 4 * q.Mfac + 1) := by rw [pow_mul]
        _ = (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) := by rw [egloL_sq_eq_log (by omega)]
    have hCkv1 : (1 : ℝ) ≤ C_kv_l := by
      dsimp only [C_kv_l]
      have h1 : (1 : ℝ) ≤ kvConst d := one_le_kvConst_of_pos (by dsimp only [d]; omega)
      have h2 : (1 : ℝ) ≤ (2 * (d : ℝ) + 20) ^ d := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) d])
      have h3 : (1 : ℝ) ≤ C_lhi_tot / c_step_g + 1 := le_add_of_nonneg_left (div_nonneg hClhiPos.le hcStepPos.le)
      have h12 : (1 : ℝ) ≤ 72 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) := by have := one_le_mul_of_one_le_of_one_le h1 h2; linarith only [this]
      exact one_le_mul_of_one_le_of_one_le h12 h3
    have hRpowLe1 : (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ 1 := by
      have h1 : (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) ≤ (n : ℝ) ^ (p.eta1 / 24) := le_trans (le_mul_of_one_le_left (by positivity) hCkv1) hKv
      have h2 : (n : ℝ) ^ (p.eta1 / 24) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ 1 := by
        rw [← Real.rpow_add hnPos]; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith only [p.eta1_pos])
      exact le_trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPos.le _)) h2
    calc (C_wt_l * C_ep_l) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))
        = (C_wt_l * C_ep_l) * ((egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))) := by ring
      _ ≤ (C_wt_l * C_ep_l) * 1 := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hL7 (Real.rpow_nonneg hnPos.le _)) hRpowLe1)
          (by positivity)
      _ = C_wt_l * C_ep_l := mul_one _
      _ ≤ C_lhi_tot := hEpLe
  -- Shared target `P_old, P_new, hLive, hNewEqK0, hPtFac`:
  let P_old : Finset (Fin r_tgt.pathLen) := stkResPOld r_tgt k₀
  let P_new : Finset (Fin r_tgt.pathLen) := stkResPNew r_tgt k₀
  have hPartP : P_old ∪ P_new = Finset.univ.filter (fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h); exact (Finset.mem_filter.mp h).2.1; exact (Finset.mem_filter.mp h).2.1
    · intro h; by_cases hO : j ∈ P_old
      · exact Or.inl hO
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hO⟩)
  have hDisjP : Disjoint P_old P_new := Finset.disjoint_left.mpr fun j h1 h2 => (Finset.mem_filter.mp h2).2.2 h1
  have hNotRetTgt0 : ¬ stkResRetired r_tgt k st₀ := hRel.not_retired hNotRet0
  have hRoot0 : r_tgt.root ∉ st₀.placed := fun hR => hNotRetTgt0 (Or.inl hR)
  have hGoodTgt : IsGoodStkIdx r_tgt := hRel.isGood hElig.1
  have hTgtPlGood : ∀ i ∈ r_tgt.template.nonRootPlacedSlots,
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r_tgt.template.region i)) ∧
      (∀ j₁ : Fin 10000, (band3RegionResCell (r_tgt.template.region i)).phase1Slice = some j₁ →
        (band3RegionResCell (r_tgt.template.region i)).coarseCell.2.1 < 150) ∧
      paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r_tgt.template.region i)) ≤ k₀ := fun i hi => by
    have hiRef := hRel.placed_mem_ref hi
    rw [hRel.hRegEq i]
    exact ⟨(hElig.2.2 _ hiRef).1, (hElig.2.2 _ hiRef).2,
      Finset.le_sup (f := fun i' => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r_ref.template.region i'))) hiRef⟩
  have hLive : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r_tgt.pathLen)), ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r_tgt.template.region i)) ∧
      k₀ ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r_tgt.template.region i)) := fun i hi hNotO => by
    have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2.1
    by_cases hPl : r_tgt.template.isPlaced i = true
    · have hiMem : i ∈ r_tgt.template.nonRootPlacedSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩, hi0⟩
      have hG := hTgtPlGood i hiMem
      have hNotLt : ¬ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r_tgt.template.region i)) < k₀ := fun hLt => by
        unfold Band3PathTemplateRes.isPlaced at hPl; split_ifs at hPl with hOdd
        · exact hNotO ⟨⟨i.1 / 2, by have : i.1 < 2 * r_tgt.pathLen + 1 := i.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl, by
              have hEq : midSlot (⟨i.1 / 2, by have : i.1 < 2 * r_tgt.pathLen + 1 := i.2; omega⟩ : Fin r_tgt.pathLen) = i := Fin.ext (by dsimp [midSlot]; omega)
              rwa [hEq]⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
      have hGapI := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) (band3RegionResCell (r_tgt.template.region i)) hG.1
      have hEntI : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r_tgt.template.region i)) = k₀ := by omega
      exact ⟨hG.1, hEntI ▸ le_trans (Nat.le_add_right _ _) hGapI⟩
    · have hiOp : i ∈ r_tgt.template.nonRootOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hPl⟩, hi0⟩
      by_contra hNot; push Not at hNot
      by_cases hL : paperRefinedCellIsLive p.R0 (band3RegionResCell (r_tgt.template.region i))
      · exact hNotRetTgt0 (Or.inr ⟨i, hiOp, Or.inr (lt_trans (hNot hL) hk0Lt)⟩)
      · exact hNotRetTgt0 (Or.inr ⟨i, hiOp, Or.inl hL⟩)
  have hNewEqK0 : ∀ j ∈ P_new, paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r_tgt.template.region (midSlot j))) = k₀ := fun j hj => by
    have hjT := (Finset.mem_filter.mp hj).2.1
    have hjMem : midSlot j ∈ r_tgt.template.nonRootPlacedSlots :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT⟩, by simp [midSlot]⟩
    have hLe := (hTgtPlGood (midSlot j) hjMem).2.2
    have hNotLt : ¬ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r_tgt.template.region (midSlot j))) < k₀ := fun hLt =>
      (Finset.mem_filter.mp hj).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjT, hLt⟩)
    omega
  have hMidInj : Function.Injective (midSlot (m := r_tgt.pathLen)) := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hPlEq : r_tgt.template.nonRootPlacedSlots = (P_old ∪ P_new).image (midSlot (m := r_tgt.pathLen)) :=
    stkDev_placed_slots r_tgt k₀

  have hCardPlS1 : r_tgt.template.nonRootPlacedSlots.card + S1_tgt.card ≤ q.Mfac := by
    have hPlLe : r_tgt.template.nonRootPlacedSlots.card ≤ p.Mstk := by
      rw [r_tgt.template.nonRootPlacedSlots_eq_placedSlots]
      exact le_trans r_tgt.template.placedSlots_card_le r_tgt.len.2
    have hOpLe : r_tgt.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r_tgt.len.2) 1)
    have hS1B : S1_tgt.card ≤ r_tgt.template.nonRootOpenSlots.card * q.D := by
      dsimp only [S1_tgt]; rw [Finset.card_sigma]
      calc _ ≤ ∑ _i ∈ r_tgt.template.nonRootOpenSlots, q.D := Finset.sum_le_sum fun _ _ => le_trans (Finset.card_le_univ _) hQD
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    exact stkDev_card_factors hPlLe hOpLe hS1B
  have hPtFac : ∀ (j : Fin r_tgt.pathLen), j ∈ P_new → ∀ (x : Fin n × Fin n)
      (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
      x ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r_tgt.template.region (midSlot j))) →
      pHi (hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA) ≤
        K_fac * (concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r_tgt.template.region (midSlot j))) := fun j hj x hxA hxCell => by
    rcases hPtApprox j hj with ⟨hcA, _, hUpJ⟩
    set c := band3RegionResCell (r_tgt.template.region (midSlot j))
    have hxF : x ∈ st₀.openSet ∩ spec.cellPts c := Finset.mem_inter.mpr
      ⟨(mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hxA |>.elim fun _ h => (Finset.mem_inter.mp h).1, hxCell⟩
    have hEqP := pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi ⟨c, hcA⟩ x hxF hxA
    rw [show hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA = hiPtCoord spec st₀ m₁ A_win x hxA from rfl]; dsimp only [pHi]; rw [hEqP]
    have hBetaProd : (0.225 * certEpsDir) ^ D ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d) := by
      rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
      exact Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; positivity) fun d _ =>
        betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) (hBetaCap k₀ hk0LtN.le d (c.band1Band d))
    have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c := Real.exp_pos _
    have hBtPos : 0 < (0.225 * certEpsDir) ^ D := by unfold certEpsDir; positivity
    have hIdealLe : stkResIdealFac hn M_dir RB2 r_tgt k₀ k j ≤
        (1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by
      unfold stkResIdealFac
      calc _ ≤ (concreteRhoCell n k c / (n : ℝ)) / ((0.225 * certEpsDir) ^ D * concreteQSlCell hn M_dir RB2 k₀ c) :=
            div_le_div_of_nonneg_left (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (by positivity) (mul_le_mul_of_nonneg_right hBetaProd hQPos.le)
        _ = _ := by field_simp [hBtPos.ne', hQPos.ne', hnPos.ne']
    have hKGe : 2 / ((0.225 * certEpsDir) ^ D) ≤ K_fac := le_max_right _ _
    calc seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl ⟨⟨c, hcA⟩, ⟨x, hxF⟩⟩)
        ≤ (1 + 10 * ε_win) * stkResIdealFac hn M_dir RB2 r_tgt k₀ k j := hUpJ
      _ ≤ 2 * ((1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c) :=
          mul_le_mul (by linarith only [hEpsSmall]) hIdealLe (by unfold stkResIdealFac; exact div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) hQPos.le)) (by norm_num)
      _ = (2 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by ring
      _ ≤ K_fac * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKGe (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) hQPos.le
  -- Split on `k₀ = 0` vs `k₀ > 0`!
  by_cases hk0Z : k₀ = 0
  · as_aux_lemma => -- **CASE 1: `k₀ = 0`**!
    have hSt0Eq : st₀ = initFullState n (PaperBand1LineIdx n p.R0) := hInit0 hk0Z
    have hPoldEmp : P_old = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by have := (Finset.mem_filter.mp hj).2.2; omega
    have hPnewEq : P_new = Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true := by
      rw [← hPartP, hPoldEmp, Finset.empty_union]
    let m_l1 : ℕ := S1_tgt.card
    let eS1 : Fin m_l1 ≃ {x // x ∈ S1_tgt} := S1_tgt.equivFin.symm
    let s1Slot : Fin m_l1 → Fin (2 * r_tgt.pathLen + 1) := fun e => (eS1 e).1.1
    let s1Dir : Fin m_l1 → PaperBand1DirIdx p.R0 := fun e => (eS1 e).1.2
    have hS1Mem : ∀ e : Fin m_l1, s1Slot e ∈ r_tgt.template.nonRootOpenSlots ∧ r_tgt.template.sig (s1Slot e) (s1Dir e) = true := fun e =>
      ⟨(Finset.mem_sigma.mp (eS1 e).2).1, (Finset.mem_filter.mp (Finset.mem_sigma.mp (eS1 e).2).2).2⟩
    have hS1Inj : Function.Injective (fun e : Fin m_l1 => (s1Slot e, s1Dir e)) := fun a b h =>
      eS1.injective (Subtype.ext (Sigma.ext (Prod.ext_iff.mp h).1 (heq_of_eq (Prod.ext_iff.mp h).2)))
    let Base := stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt
    let placedNewPts : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Finset (Fin n × Fin n) := fun f => P_new.image fun j => f (midSlot j)
    let reqLine1 : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Fin m_l1 → PaperBand1LineIdx n p.R0 := fun f e => band1LineOfPtDir (s1Dir e) (f (s1Slot e))
    let exclPts : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Fin m_l1 → Finset (Fin n × Fin n) := fun f e => {f (s1Slot e)}
    have hCardP : ∀ f ∈ Base, (placedNewPts f).card + m_l1 ≤ d := fun f _ => by
      have h1 : (placedNewPts f).card ≤ r_tgt.template.nonRootPlacedSlots.card := by
        rw [hPlEq, hPoldEmp, Finset.empty_union, Finset.card_image_of_injective _ hMidInj]; exact Finset.card_image_le
      dsimp only [d, m_l1]; omega
    let candWit := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e)
    let pairAct : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) × (Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Prop :=
      fun fw => (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_dist := (Base.sigma fun f => distinctWitTuples (candWit f)).filter fun fw => pairAct (fw.1, fw.2)
    let I_diag := (Base.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw => pairAct (fw.1, fw.2)
    let edgeFW := fun fw : (Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      seqGridHiEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2
    rcases stkDev_compile_seqGrid_upper_polys_ex (PromIdx := Unit) spec st₀ n k₀ m₁ (N - k₀) A_win hDisjCells L_lo L_mid
      (m_l1 := m_l1) (d_base := d) Base wt (fun f hf => (hWtB f hf).1)
      placedNewPts hCardP reqLine1 exclPts (∅ : Finset Unit) (fun _ => 0) (fun _ h => absurd h (Finset.notMem_empty _))
      (fun _ => ∅) (fun _ h => absurd h (Finset.notMem_empty _)) with
      ⟨H_hi, w_hi, hCompW0, hCompDeg, hCompPE0_raw, hCompPE1_raw, hCompPE2, hCompEval⟩
    have hCompPE0 : ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
        (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        partialExpect pHi (H_hi 0) (w_hi 0) A =
          ∑ fw ∈ I_dist.filter (fun fw => A ⊆ edgeFW fw), wt fw.1 * ∏ i ∈ edgeFW fw \ A, pHi i := fun pHi A =>
      (hCompPE0_raw I_dist edgeFW (fun _ => rfl) (fun fw => by
        simp only [I_dist, Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, pairAct, candWit, and_assoc]) pHi A).trans
        (Finset.sum_congr (by ext fw; simp only [Finset.mem_filter]) fun _ _ => rfl)
    have hCompPE1 : ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
        (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        partialExpect pHi (H_hi 1) (w_hi 1) A =
          ∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeFW fw), wt fw.1 * ∏ i ∈ edgeFW fw \ A, pHi i := fun pHi A =>
      (hCompPE1_raw I_diag edgeFW (fun _ => rfl) (fun fw => by
        simp only [I_diag, Finset.mem_filter, Finset.mem_sigma, Fintype.mem_piFinset, pairAct, candWit, and_assoc]) pHi A).trans
        (Finset.sum_congr (by ext fw; simp only [Finset.mem_filter]) fun _ _ => rfl)
    have hWitSumK : ∀ (e : Fin m_l1) f, f ∈ Base →
        (∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter (seqGridWitActive spec st₀ A_win)).attach,
          pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤
        K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region (s1Slot e))) (s1Dir e) := fun e f hf => by
      have hW := (hWitApprox0 hk0Z (s1Slot e) (hS1Mem e).1 (s1Dir e) (hS1Mem e).2 f hf).2
      have h12 : 1 + 10 * ε_win ≤ K_fac := le_trans (by linarith only [hEpsSmall]) (le_max_left 2 _)
      exact le_trans hW (mul_le_mul_of_nonneg_right h12 (hInvTgt.2.1 ⟨s1Slot e, s1Dir e⟩ (eS1 e).2).le)
    -- `H_hi 1` (`I_diag`) via clean `hDiagGen`:
    have hDiagGen : ∀ (st' : FullProcessState n (PaperBand1LineIdx n p.R0)) (hEqSt : st' = initFullState n (PaperBand1LineIdx n p.R0))
        (pHi' : Fin (Fintype.card (SeqGridHiIdx spec st' m₁ A_win)) → ℝ) (hpHi0' : ∀ i, 0 ≤ pHi' i)
        (hPtMax' : ∀ x (hxA : x ∈ seqGridActiveOpen spec st' A_win), pHi' (hiWitCoord spec st' m₁ A_win (Sum.inl x) hxA) ≤ B_pt / (n : ℝ))
        (hPtFac' : ∀ j : Fin r_tgt.pathLen, r_tgt.template.midPlaced j = true → ∀ x (hxA : x ∈ seqGridActiveOpen spec st' A_win),
          x ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r_tgt.template.region (midSlot j))) →
          pHi' (hiWitCoord spec st' m₁ A_win (Sum.inl x) hxA) ≤ K_fac * (concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j))) / (n : ℝ)))
        (hWitSum' : ∀ (e : Fin m_l1) f, f ∈ Base →
          (∑ w ∈ ((seqGridCandWit spec st' m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter (seqGridWitActive spec st' A_win)).attach,
            pHi' (hiWitCoord spec st' m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤
          K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region (s1Slot e))) (s1Dir e))
        (A' : Finset (Fin (Fintype.card (SeqGridHiIdx spec st' m₁ A_win)))),
        let candWit' := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
          seqGridCandWit spec st' m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
        let I_diag' := (Base.sigma fun f => (Fintype.piFinset (candWit' f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
          (∀ u ∈ (Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st' A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec st' A_win (fw.2 e))
        let edgeFW' := fun fw : (Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
          seqGridHiEdge spec st' m₁ A_win ((Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2
        (A' = ∅ → (∑ fw ∈ I_diag', ∏ i ∈ edgeFW' fw, pHi' i) ≤ C_e1_l * (1 / (n : ℝ)) * B_inv * V_tgt) ∧
        (A'.Nonempty → (∑ fw ∈ I_diag'.filter (fun fw => A' ⊆ edgeFW' fw), ∏ i ∈ edgeFW' fw \ A', pHi' i) ≤
          ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A'.card : ℝ) ^ q.Mfac) *
            (C_w ^ r_tgt.pathLen) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V_tgt) := by
      intro st' hEqSt; subst hEqSt; intro pHi' hpHi0' hPtMax' hPtFac' hWitSum' A'
      have hHS0' : HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by
        have h := hHS0; change HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k₀ st₀ at h; rwa [hk0Z, hSt0Eq] at h
      have hStk1_0' : StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by
        have h := hStk1_0; change StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k₀ st₀ at h; rwa [hk0Z, hSt0Eq] at h
      have hPre0' : PreExtBoundAt hn M_dir RB2 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by
        have h := hPre0; change PreExtBoundAt hn M_dir RB2 k₀ st₀ at h; rwa [hk0Z, hSt0Eq] at h
      have hD := stk_diag_partialExpect_le (k_eval := k) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
        hm hmRB2LeN hRB2955 (by positivity) q hQD
        (fun c hcL hcEx => hQSlLo c hcL 0 hcEx) hMomMicro hMomBdy (fun c => by have := hQSlWinK c; rwa [hk0Z] at this)
        hHS0' hStk1_0' hPre0' r_tgt (fun i hi => by have := hLive i hi (by simp [hPoldEmp]); rwa [hk0Z] at this)
        A_win (hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)
        (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
        s1Slot s1Dir hS1Mem hS1Inj pHi' hpHi0' (le_trans (by norm_num) (le_max_left 2 _)) (le_max_left _ _)
        hPtMax' hPtFac' hWitSum' hBinv1 hInvTgt A'
      have hUNe' : (Finset.univ : Finset (Fin (Fintype.card (SeqGridHiIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)))).Nonempty :=
        ⟨seqGridHiEquivFin spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (Sum.inr (Sum.inr (⟨0, hn⟩, ⟨0, hn⟩))), Finset.mem_univ _⟩
      have hIeq' : (Base.sigma fun f => (Fintype.piFinset (fun e => seqGridCandWit spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)})).filter fun w => ¬ Function.Injective w).filter
          (fun fw => (∀ u ∈ (Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))) =
          (Base.sigma fun f => (Fintype.piFinset (fun e => seqGridCandWit spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)})).filter fun w => ¬ Function.Injective w).filter
          (fun fw => (∀ j ∈ Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true, fw.1 (midSlot j) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))) := by
        ext fw; rw [Finset.mem_filter]; conv_rhs => rw [Finset.mem_filter]
        exact and_congr_right fun _ => and_congr_left fun _ => by simp only [Finset.mem_image]; exact ⟨fun h j hj => h (fw.1 (midSlot j)) ⟨j, hj, rfl⟩, fun h u hu => by rcases hu with ⟨j, hj, rfl⟩; exact h j hj⟩
      have hEdEq' : ∀ (fw : Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁), seqGridHiEdge spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win
            ((Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2 =
          (if h : (Finset.univ : Finset _).Nonempty then
            ((Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win)).image
              (fun (j : {x // x ∈ Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true}) => if h' : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win then hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h' else h.choose) ∪
            ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))).image
              (fun e => if h' : seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e) then hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (fw.2 e) h' else h.choose) else ∅) := fun fw => by
        rw [dif_pos hUNe']; ext a; unfold seqGridHiEdge
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
        constructor
        · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
          · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
            refine ⟨⟨j, hj⟩, hjEq.symm ▸ huA, ?_⟩; rw [dif_pos huA, dif_pos (hjEq.symm ▸ huA)]; simp_rw [← hjEq]; rfl
          · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
        · rintro (⟨j, hjA, rfl⟩ | ⟨e, heA, rfl⟩)
          · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hjA, ?_⟩; rw [dif_pos hjA, dif_pos hjA]; rfl
          · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
      let S_L := (Base.sigma fun f => (Fintype.piFinset (fun e => seqGridCandWit spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)})).filter fun w => ¬ Function.Injective w).filter
        (fun fw => (∀ u ∈ (Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e)))
      let S_R := (Base.sigma fun f => (Fintype.piFinset (fun e => seqGridCandWit spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)})).filter fun w => ¬ Function.Injective w).filter
        (fun fw => (∀ j ∈ Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true, fw.1 (midSlot j) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e)))
      let eL : (Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Finset (Fin (Fintype.card (SeqGridHiIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win))) :=
        fun fw => seqGridHiEdge spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win
          ((Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2
      let eR : (Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Finset (Fin (Fintype.card (SeqGridHiIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win))) :=
        fun fw => if h : (Finset.univ : Finset _).Nonempty then
          ((Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win)).image
            (fun (j : {x // x ∈ Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true}) => if h' : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win then hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h' else h.choose) ∪
          ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))).image
            (fun e => if h' : seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e) then hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (fw.2 e) h' else h.choose) else ∅
      have hLR : ∀ fw, eL fw = eR fw := hEdEq'
      have hILR : S_L = S_R := hIeq'
      constructor
      · intro hA0
        have hS : (∑ fw ∈ S_L, ∏ i ∈ eL fw, pHi' i) = ∑ fw ∈ S_R, ∏ i ∈ eR fw, pHi' i :=
          Finset.sum_congr hILR fun fw _ => by rw [hLR fw]
        change (∑ fw ∈ S_L, ∏ i ∈ eL fw, pHi' i) ≤ _
        rw [hS]; exact hD.1 hA0
      · intro hANE
        have hS : (∑ fw ∈ S_L.filter (fun fw => A' ⊆ eL fw), ∏ i ∈ eL fw \ A', pHi' i) =
            ∑ fw ∈ S_R.filter (fun fw => A' ⊆ eR fw), ∏ i ∈ eR fw \ A', pHi' i := by
          simp_rw [hILR, hLR]
        change (∑ fw ∈ S_L.filter (fun fw => A' ⊆ eL fw), ∏ i ∈ eL fw \ A', pHi' i) ≤ _
        rw [hS]; exact hD.2 hANE
    have hDiag0 : (∑ fw ∈ I_diag, ∏ i ∈ edgeFW fw, pHi i) ≤ C_e1_l * (1 / (n : ℝ)) * B_inv * V_tgt := by
      have hCall := (hDiagGen st₀ hSt0Eq pHi hpHi0
        (fun x hxA => le_trans (hPtMax0 x hxA hk0Z) (div_le_div_of_nonneg_right (le_max_right _ _) hnPos.le))
        (fun j hjT x hxA hxC => by
          have hjN : j ∈ P_new := by rw [hPnewEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjT⟩
          have h1 := hPtFac j hjN x hxA hxC; rwa [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at h1)
        hWitSumK ∅).1 rfl
      simpa only [I_diag, edgeFW, pairAct, placedNewPts, candWit, reqLine1, exclPts, hPnewEq] using hCall
    have hBinvN_64 : C_wt_l * C_e1_l * (1 / (n : ℝ)) * B_inv * (egloL n / c_step_g) ≤ 1 / 64 := by
      have hB := hNe1 n hnE1
      have hL8 : (egloL n) ^ (7 * q.Mfac + 1) ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by
        calc (egloL n) ^ (7 * q.Mfac + 1) ≤ (egloL n) ^ (2 * (4 * q.Mfac + 1)) := pow_le_pow_right₀ hLGe1 (by omega)
          _ = ((egloL n) ^ 2) ^ (4 * q.Mfac + 1) := by rw [pow_mul]
          _ = (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by rw [egloL_sq_eq_log (by omega)]
      have hNum : 64 * C_wt_l * C_e1_l * (2 * C_rat) ^ q.Mfac / c_step_g * (egloL n) ^ (7 * q.Mfac + 1) ≤ (n : ℝ) ^ (1 - p.eta1 / 4) :=
        le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hL8 (by positivity) (by positivity)) hB
      have hM := mul_le_mul_of_nonneg_right hNum (Real.rpow_nonneg hnPos.le (p.eta1 / 4))
      rw [← Real.rpow_add hnPos, sub_add_cancel, Real.rpow_one] at hM
      have hEqL : (egloL n) ^ (7 * q.Mfac) * egloL n = (egloL n) ^ (7 * q.Mfac + 1) := (pow_succ _ _).symm
      rw [show C_wt_l * C_e1_l * (1 / (n : ℝ)) * B_inv * (egloL n / c_step_g) =
          (C_wt_l * C_e1_l * (2 * C_rat) ^ q.Mfac / c_step_g * ((egloL n) ^ (7 * q.Mfac) * egloL n) * (n : ℝ) ^ (p.eta1 / 4)) / (n : ℝ) by dsimp [B_inv]; ring,
          hEqL, div_le_iff₀ hnPos]
      simp only [div_eq_mul_inv] at hM ⊢
      linarith only [hM]
    have hE1Empty64 : partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ (1 / 64 : ℝ) * G := by
      rw [hCompPE1 pHi ∅]
      have hWtStrip : (∑ fw ∈ I_diag.filter (fun fw => ∅ ⊆ edgeFW fw), wt fw.1 * ∏ i ∈ edgeFW fw \ ∅, pHi i) ≤
          W_max * (∑ fw ∈ I_diag, ∏ i ∈ edgeFW fw, pHi i) := by
        rw [Finset.mul_sum]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
        exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
          (hWtB fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1).2 (Finset.prod_nonneg fun _ _ => hpHi0 _)
      calc _ ≤ W_max * (C_e1_l * (1 / (n : ℝ)) * B_inv * V_tgt) := le_trans hWtStrip (mul_le_mul_of_nonneg_left hDiag0 hW0)
        _ = (C_e1_l * (1 / (n : ℝ)) * B_inv) * (W_max * V_tgt) := by ring
        _ ≤ (C_e1_l * (1 / (n : ℝ)) * B_inv) * ((C_wt_l * egloL n / c_step_g) * G) := mul_le_mul_of_nonneg_left hWtVtgtToG (by positivity)
        _ = (C_wt_l * C_e1_l * (1 / (n : ℝ)) * B_inv * (egloL n / c_step_g)) * G := by ring
        _ ≤ (1 / 64 : ℝ) * G := mul_le_mul_of_nonneg_right hBinvN_64 hGPos
    have hE1EmptyL : partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ C_lhi_tot * V_ref := by
      rw [hCompPE1 pHi ∅]
      have hWtStrip : (∑ fw ∈ I_diag.filter (fun fw => ∅ ⊆ edgeFW fw), wt fw.1 * ∏ i ∈ edgeFW fw \ ∅, pHi i) ≤
          W_max * (∑ fw ∈ I_diag, ∏ i ∈ edgeFW fw, pHi i) := by
        rw [Finset.mul_sum]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
        exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
          (hWtB fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1).2 (Finset.prod_nonneg fun _ _ => hpHi0 _)
      have hBinvLe1 : (1 / (n : ℝ)) * B_inv ≤ 1 := by
        have hC1 : (1 : ℝ) ≤ C_wt_l * C_e1_l * (egloL n / c_step_g) := by
          have hCe1 : (1 : ℝ) ≤ C_e1_l := by
            dsimp only [C_e1_l]
            have ha : (1 : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := one_le_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac))
            have hb : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) := one_le_pow₀ (by norm_num)
            have hc : (1 : ℝ) ≤ K_fac ^ q.Mfac := one_le_pow₀ (le_trans (by norm_num) (le_max_left 2 _))
            have hd : (1 : ℝ) ≤ B_pt := le_max_left _ _
            exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc) hd
          have hCs1 : c_step_g ≤ 1 := by dsimp [c_step_g]; rw [zpow_neg, zpow_natCast, inv_le_one₀ (by positivity)]; exact one_le_pow₀ (by linarith only [Real.one_le_exp q.K1_pos.le])
          have hEg : (1 : ℝ) ≤ egloL n / c_step_g := by rw [one_le_div hcStepPos]; exact hCs1.trans hLGe1
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCwtl hCe1) hEg
        have hM := mul_le_mul_of_nonneg_right hC1 (show 0 ≤ (1 / (n : ℝ)) * B_inv by positivity)
        linarith only [hM, hBinvN_64]
      have hCe1Le : C_wt_l * C_e1_l ≤ C_lhi_tot := hCe1LeLhi
      calc _ ≤ W_max * (C_e1_l * (1 / (n : ℝ)) * B_inv * V_tgt) := le_trans hWtStrip (mul_le_mul_of_nonneg_left hDiag0 hW0)
        _ ≤ C_e1_l * (W_max * V_tgt) := by
          have := mul_le_mul_of_nonneg_left hBinvLe1 (show 0 ≤ C_e1_l * (W_max * V_tgt) by positivity); exact (le_of_eq (by ring)).trans (this.trans_eq (by ring))
        _ ≤ C_e1_l * (C_wt_l * V_ref) := mul_le_mul_of_nonneg_left hWtVtgtToRef (by positivity)
        _ ≤ C_lhi_tot * V_ref := by have := mul_le_mul_of_nonneg_right hCe1Le hVref0; exact (le_of_eq (by ring)).trans this
    have hE1NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 1) (w_hi 1) A ≤
        (C_wt_l * C_ep_l) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * V_ref := fun A hANE => by
      rw [hCompPE1 pHi A]
      by_cases hAd : d < A.card
      · have hEmp : I_diag.filter (fun fw => A ⊆ edgeFW fw) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw => by
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeFW fw).card ≤ d := le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _) (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1); omega
        rw [hEmp, Finset.sum_empty]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCwtl0_l hCep0_l) (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hVref0
      · have hWtStrip : (∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeFW fw), wt fw.1 * ∏ i ∈ edgeFW fw \ A, pHi i) ≤
            W_max * (∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeFW fw), ∏ i ∈ edgeFW fw \ A, pHi i) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
            (hWtB fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1).2 (Finset.prod_nonneg fun _ _ => hpHi0 _)
        have hD : (∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeFW fw), ∏ i ∈ edgeFW fw \ A, pHi i) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
              (C_w ^ r_tgt.pathLen) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V_tgt := by
          have hCall := (hDiagGen st₀ hSt0Eq pHi hpHi0
            (fun x hxA => le_trans (hPtMax0 x hxA hk0Z) (div_le_div_of_nonneg_right (le_max_right _ _) hnPos.le))
            (fun j hjT x hxA hxC => by
              have hjN : j ∈ P_new := by rw [hPnewEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjT⟩
              have h1 := hPtFac j hjN x hxA hxC; rwa [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at h1)
            hWitSumK A).2 hANE
          simpa only [I_diag, edgeFW, pairAct, placedNewPts, candWit, reqLine1, exclPts, hPnewEq] using hCall
        have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
        have hPathLe : r_tgt.pathLen ≤ p.Mstk := r_tgt.len.2
        have hCw1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 C_stk1)
        have hCb1 : (1 : ℝ) ≤ 1 + C_b1_late := by linarith only [hCb10_l]
        have hStep1 : ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r_tgt.pathLen) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) := by
          have h1 : (A.card : ℝ) ^ q.Mfac ≤ (d : ℝ) ^ q.Mfac := pow_le_pow_left₀ (Nat.cast_nonneg _) hACard _
          have h2 : C_w ^ r_tgt.pathLen ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCw1 hPathLe
          have h3 : (1 : ℝ) ≤ ((d : ℝ) + 1) * (1 + C_b1_late) := one_le_mul_of_one_le_of_one_le (by linarith only [Nat.cast_nonneg (α := ℝ) d]) hCb1
          have hQ2K0 : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) :=
            mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_l _)
          have h4 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hQ2K0) h2 (pow_nonneg hCw0_l r_tgt.pathLen) (mul_nonneg hQ2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac))
          have h5 := le_mul_of_one_le_left (mul_nonneg (mul_nonneg hQ2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac)) (pow_nonneg hCw0_l p.Mstk)) h3
          exact (le_of_eq (by ring)).trans ((le_trans h4 h5).trans_eq (by ring))
        have hRhs0_l1 : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (add_nonneg zero_le_one hCb10_l)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_l _)) (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hCw0_l _)
        have hUnwt : (∑ x ∈ I_diag.filter (fun x => A ⊆ edgeFW x), ∏ i ∈ edgeFW x \ A, pHi i) ≤
            C_ep_l * (egloL n)^(7*q.Mfac) * (n:ℝ)^(-(p.eta1/12)) * V_tgt := by
          refine le_trans hD ?_
          have := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hMicroBinv (mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (le_trans zero_le_one hBinv1)) hRhs0_l1) hVtgt0
          dsimp [C_ep_l]
          exact (le_of_eq (by ring)).trans (this.trans_eq (by ring))
        have hWt := le_trans hWtStrip (mul_le_mul_of_nonneg_left hUnwt hW0)
        have hFin := mul_le_mul_of_nonneg_left hWtVtgtToRef (mul_nonneg (mul_nonneg hCep0_l (pow_nonneg hLPos.le (7 * q.Mfac))) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12))))
        exact hWt.trans ((le_of_eq (by ring)).trans (hFin.trans_eq (by ring)))
    -- `H_hi 0` empty-set, nonempty-`A`, and weighted `k₀ = 0` mean-match!
    have hE0Empty : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ C_lhi_tot * V_ref := by
      rw [hCompPE0 pHi ∅]
      have hWtStrip : (∑ fw ∈ I_dist.filter (fun fw => ∅ ⊆ edgeFW fw), wt fw.1 * ∏ i ∈ edgeFW fw \ ∅, pHi i) ≤
          W_max * (∑ fw ∈ I_dist, ∏ i ∈ edgeFW fw, pHi i) := by
        rw [Finset.mul_sum]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
        exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
          (hWtB fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1).2 (Finset.prod_nonneg fun _ _ => hpHi0 _)
      have hUnwt : (∑ fw ∈ I_dist, ∏ i ∈ edgeFW fw, pHi i) ≤ C_e0_l * V_tgt := by
        have hPerFW : ∀ fw ∈ I_dist, (∏ i ∈ edgeFW fw, pHi i) =
            (∏ j ∈ P_new.attach, if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then pHi (hiPtCoord spec st₀ m₁ A_win (fw.1 (midSlot j.1)) h) else 0) *
            (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pHi (hiWitCoord spec st₀ m₁ A_win (fw.2 e) h) else 0) := fun fw hfw => by
          have hfG := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
          have hfInj : Function.Injective fw.1 := (Finset.mem_filter.mp hfG).2.1
          have hwD := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).2
          have hwInj : Function.Injective fw.2 := (mem_distinctWitTuples_parts hwD).2
          have hwC : ∀ e, fw.2 e ∈ candWit fw.1 e := Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts hwD).1
          rcases (Finset.mem_filter.mp hfw).2 with ⟨hPA, hWA⟩
          have hDisjPW : Disjoint
              (P_new.attach.image fun j => hiPtCoord spec st₀ m₁ A_win (fw.1 (midSlot j.1)) (hPA _ (Finset.mem_image_of_mem _ j.2)))
              (Finset.univ.image fun e : Fin m_l1 => hiWitCoord spec st₀ m₁ A_win (fw.2 e) (hWA e)) :=
            Finset.disjoint_left.mpr fun a h1 h2 => by
              rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨e, _, hEq⟩
              apply hiPtCoord_ne_hiWitCoord (hPA _ (Finset.mem_image_of_mem _ j.2)) (hWA e) _ hEq.symm
              intro hW
              have hMem : Sum.inl (fw.1 (midSlot j.1)) ∈ candWit fw.1 e :=
                (congrArg (fun w => w ∈ candWit fw.1 e) hW).mpr (hwC e)

              rcases Finset.mem_union.mp hMem with hR | hV
              · rcases Finset.mem_image.mp hR with ⟨u, hu, huEq⟩; have huEq' := Sum.inl.inj huEq; subst huEq'
                have hSlotNe : midSlot j.1 ≠ s1Slot e := fun h => by
                  have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e).1).1).2
                  rw [← h, Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp j.2).2.1] at hF; cases hF
                exact notMem_band1LineOfPtDir_of_height_gt (s1Dir e) (fw.1 (s1Slot e)) (fw.1 (midSlot j.1))
                  ((Finset.mem_filter.mp hfG).2.2.2.2.1 _ _ hSlotNe.symm) (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).1
              · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
          have hEdEq : edgeFW fw =
              (P_new.attach.image fun j => hiPtCoord spec st₀ m₁ A_win (fw.1 (midSlot j.1)) (hPA _ (Finset.mem_image_of_mem _ j.2))) ∪
              (Finset.univ.image fun e : Fin m_l1 => hiWitCoord spec st₀ m₁ A_win (fw.2 e) (hWA e)) := by
            ext a; dsimp only [edgeFW, seqGridHiEdge, placedNewPts]
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
            constructor
            · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
              · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
                refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]
              · right; refine ⟨e, ?_⟩; rw [dif_pos heA]
            · rintro (⟨j, rfl⟩ | ⟨e, rfl⟩)
              · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hPA _ (Finset.mem_image_of_mem _ j.2), ?_⟩
                rw [dif_pos (hPA _ (Finset.mem_image_of_mem _ j.2))]
              · right; refine ⟨e, hWA e, ?_⟩; rw [dif_pos (hWA e)]
          rw [hEdEq, Finset.prod_union hDisjPW]
          rw [Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (hiPtCoord_injective _ _ h))))]
          rw [Finset.prod_image (fun e₁ _ e₂ _ h => hwInj (hiWitCoord_injective _ _ h))]
          congr 1
          · exact Finset.prod_congr rfl fun j _ => by rw [dif_pos (hPA _ (Finset.mem_image_of_mem _ j.2))]
          · exact Finset.prod_congr rfl fun e _ => by rw [dif_pos (hWA e)]
        rw [Finset.sum_congr rfl hPerFW]
        have hSubS : I_dist ⊆ Base.sigma (fun f => Fintype.piFinset fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win)) := fun fw hfw => by
          rcases Finset.mem_filter.mp hfw with ⟨hSig, _, hWA⟩; rcases Finset.mem_sigma.mp hSig with ⟨hfB, hwD⟩
          exact Finset.mem_sigma.mpr ⟨hfB, Fintype.mem_piFinset.mpr fun e => Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts hwD).1 e, hWA e⟩⟩
        have hPerF : ∀ f ∈ Base,
            (∏ j ∈ P_new.attach, if h : f (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then pHi (hiPtCoord spec st₀ m₁ A_win (f (midSlot j.1)) h) else 0) *
            (∑ w ∈ Fintype.piFinset (fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win)),
              ∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (w e) then pHi (hiWitCoord spec st₀ m₁ A_win (w e) h) else 0) ≤
            (K_fac ^ q.Mfac) * (P_fac_tgt * (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) := fun f hf => by
          have hP : (∏ j ∈ P_new.attach, if h : f (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then pHi (hiPtCoord spec st₀ m₁ A_win (f (midSlot j.1)) h) else 0) ≤
              (K_fac ^ P_new.card) * (∏ i ∈ r_tgt.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_tgt.template.region i)) / (n : ℝ)) := by
            rw [hPlEq, hPoldEmp, Finset.empty_union]
            erw [Finset.prod_image (fun a _ b _ h => hMidInj h)]
            rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_attach P_new]
            refine Finset.prod_le_prod₀ (fun _ _ => by split_ifs; exact hpHi0 _; exact le_rfl) fun j _ => ?_
            split_ifs with hA
            · have h1 := hPtFac j.1 j.2 (f (midSlot j.1)) hA (band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j.1) (by simp [midSlot])))
              rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at h1; exact h1
            · exact mul_nonneg hKfac0_l (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
          have hW : (∑ w ∈ Fintype.piFinset (fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win)),
                ∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (w e) then pHi (hiWitCoord spec st₀ m₁ A_win (w e) h) else 0) ≤
              (K_fac ^ S1_tgt.card) * (∏ e ∈ S1_tgt, concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region e.1)) e.2) := by
            rw [(Finset.prod_univ_sum (fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win))
              (fun _ w => if h : seqGridWitActive spec st₀ A_win w then pHi (hiWitCoord spec st₀ m₁ A_win w h) else 0)).symm]
            have hRe : (∏ e ∈ S1_tgt, concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region e.1)) e.2) =
                ∏ e : Fin m_l1, concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region (s1Slot e))) (s1Dir e) := by
              rw [← Finset.prod_attach S1_tgt]; exact (Fintype.prod_equiv eS1 _ _ (fun _ => rfl)).symm
            have hCard : S1_tgt.card = (Finset.univ : Finset (Fin m_l1)).card := by simp [m_l1]
            rw [hRe, hCard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
            refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact hpHi0 _; exact le_rfl) fun e _ => ?_
            rw [← Finset.sum_attach ((candWit f e).filter (seqGridWitActive spec st₀ A_win))]
            refine le_trans ?_ (hWitSumK e f hf)
            exact le_of_eq (Finset.sum_congr rfl fun w _ => dif_pos (Finset.mem_filter.mp w.2).2)
          have hKPow : K_fac ^ P_new.card * K_fac ^ S1_tgt.card ≤ K_fac ^ q.Mfac := by
            rw [← pow_add]; refine pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left 2 _)) ?_
            rw [show P_new.card = r_tgt.template.nonRootPlacedSlots.card by rw [hPlEq, hPoldEmp, Finset.empty_union, Finset.card_image_of_injective _ hMidInj]]; exact hCardPlS1
          have hPlSplit : (∏ i ∈ r_tgt.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_tgt.template.region i)) / (n : ℝ)) =
              (∏ i ∈ r_tgt.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_tgt.template.region i))) * (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) := by
            rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => by ring
          calc _ ≤ ((K_fac ^ P_new.card) * (∏ i ∈ r_tgt.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_tgt.template.region i)) / (n : ℝ))) *
                ((K_fac ^ S1_tgt.card) * (∏ e ∈ S1_tgt, concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region e.1)) e.2)) :=
              mul_le_mul hP hW (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs; exact hpHi0 _; exact le_rfl) (mul_nonneg (pow_nonneg hKfac0_l _) 
                (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le))
            _ = (K_fac ^ P_new.card * K_fac ^ S1_tgt.card) * (P_fac_tgt * (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) := by rw [hPlSplit]; dsimp [P_fac_tgt]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hKPow (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i hi => (hInvTgt.1 i hi).le) (Finset.prod_nonneg fun e he => (hInvTgt.2.1 e he).le)) (Finset.prod_nonneg fun _ _ => by positivity))
        have hQ1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) * ∏ i ∈ r_tgt.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_tgt.template.region i)) := by
          have hOpLe : r_tgt.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
            le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; have := r_tgt.len.2; omega)
          have hHalf : (1 / 2 : ℝ) ^ r_tgt.template.nonRootOpenSlots.card ≤
              ∏ i ∈ r_tgt.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_tgt.template.region i)) := by
            rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => by
              have := hQSlWinK (band3RegionResCell (r_tgt.template.region i)); rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, mul_one] at this; exact this
          have hM := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hOpLe) hHalf (by positivity) (by positivity)
          have hEq : (2 : ℝ) ^ r_tgt.template.nonRootOpenSlots.card * (1 / 2 : ℝ) ^ r_tgt.template.nonRootOpenSlots.card = 1 := by rw [← mul_pow]; norm_num
          linarith only [hM, hEq]
        calc (∑ fw ∈ I_dist, _) ≤ ∑ fw ∈ Base.sigma (fun f => Fintype.piFinset fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win)), _ :=
              Finset.sum_le_sum_of_subset_of_nonneg hSubS fun _ _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => by split_ifs; exact hpHi0 _; exact le_rfl) (Finset.prod_nonneg fun _ _ => by split_ifs; exact hpHi0 _; exact le_rfl)
          _ = ∑ f ∈ Base, (∏ j ∈ P_new.attach, if h : f (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then pHi (hiPtCoord spec st₀ m₁ A_win (f (midSlot j.1)) h) else 0) *
                (∑ w ∈ Fintype.piFinset (fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win)),
                  ∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (w e) then pHi (hiWitCoord spec st₀ m₁ A_win (w e) h) else 0) := by
              rw [Finset.sum_sigma]
              refine Finset.sum_congr rfl (fun f _ => ?_)
              rw [Finset.mul_sum]
          _ ≤ ∑ _f ∈ Base, (K_fac ^ q.Mfac) * (P_fac_tgt * (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) := Finset.sum_le_sum hPerF
          _ = (Base.card : ℝ) * (K_fac ^ q.Mfac) * (P_fac_tgt * (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac) * V_tgt := by
              have hM := mul_le_mul_of_nonneg_left hQ1 (show 0 ≤ (Base.card : ℝ) * (K_fac ^ q.Mfac) * (P_fac_tgt * (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) by
                have hP0 : 0 ≤ P_fac_tgt := mul_nonneg (Finset.prod_nonneg fun i hi => (hInvTgt.1 i hi).le) (Finset.prod_nonneg fun e he => (hInvTgt.2.1 e he).le)
                exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hKfac0_l _)) (mul_nonneg hP0 (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le)))
              have hEnv0 : 0 ≤ stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt := stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt
              have hRest0 : 0 ≤ ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac) * P_fac_tgt *
                  ((∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
                    ∏ i ∈ r_tgt.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_tgt.template.region i))) :=
                mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hKfac0_l _)) (mul_nonneg (Finset.prod_nonneg fun i hi => (hInvTgt.1 i hi).le) (Finset.prod_nonneg fun e he => (hInvTgt.2.1 e he).le)))
                  (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
              have hAdd := mul_le_mul_of_nonneg_right (show ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).card : ℝ) ≤
                ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).card : ℝ) + stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt from le_add_of_nonneg_right hEnv0) hRest0
              dsimp only [V_tgt, Base] at hM ⊢; unfold stkResVScale; linarith only [hM, hAdd]
          _ ≤ C_e0_l * V_tgt := mul_le_mul_of_nonneg_right hCe0_left hVtgt0
      have hCe0Le : C_wt_l * C_e0_l ≤ C_lhi_tot := hCe0LeLhi
      calc _ ≤ C_e0_l * (W_max * V_tgt) := by have := le_trans hWtStrip (mul_le_mul_of_nonneg_left hUnwt hW0); exact this.trans_eq (by ring)
        _ ≤ C_e0_l * (C_wt_l * V_ref) := mul_le_mul_of_nonneg_left hWtVtgtToRef hCe0_0_l
        _ ≤ C_lhi_tot * V_ref := by have := mul_le_mul_of_nonneg_right hCe0Le hVref0; exact (le_of_eq (by ring)).trans this
    have hE0NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 0) (w_hi 0) A ≤
        (C_wt_l * C_ep_l) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * V_ref := fun A hANE => by
      rw [hCompPE0 pHi A]
      by_cases hAd : d < A.card
      · have hEmp : I_dist.filter (fun fw => A ⊆ edgeFW fw) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw => by
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeFW fw).card ≤ d := le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _) (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1); omega
        rw [hEmp, Finset.sum_empty]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCwtl0_l hCep0_l) (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hVref0
      · have hWtStrip : (∑ fw ∈ I_dist.filter (fun fw => A ⊆ edgeFW fw), wt fw.1 * ∏ i ∈ edgeFW fw \ A, pHi i) ≤
            W_max * (∑ fw ∈ I_dist.filter (fun fw => A ⊆ edgeFW fw), ∏ i ∈ edgeFW fw \ A, pHi i) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
            (hWtB fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1).2 (Finset.prod_nonneg fun _ _ => hpHi0 _)
        have hB := stk_base_partialExpect_nonempty_le (k₀ := k₀) (k_eval := k) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
          hm hmRB2LeN hRB2955 (by positivity) q hQD hInv0 hDisj0 hHS0 hStk1_0 hPre0
          (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWinK r_tgt hRoot0 P_old P_new hPartP hDisjP hLive A_win
          (hiWitCoord spec st₀ m₁ A_win) (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
          s1Slot s1Dir hS1Mem hS1Inj Base (fun f hf => Finset.mem_filter.mpr ⟨hf, fun i _ => by
            dsimp only [IsSlotActiveAt]; rw [if_neg (by simp [hPoldEmp])]
            change f i ∈ st₀.openSet
            rw [hSt0Eq]; simp [initFullState]⟩)
          pHi hpHi0 (K_fac := K_fac) (le_trans (by norm_num) (le_max_left 2 _)) hPtFac hWitSumK hBinv1 hInvTgt A hANE
        have hIeq : I_dist = (Base.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
            (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e)) := by
          ext fw
          simp only [I_dist, Finset.mem_filter, pairAct, placedNewPts, Finset.forall_mem_image]

        have hEdEq : ∀ fw ∈ I_dist, edgeFW fw =
            ((P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
                (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h else hANE.choose) ∪
              ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
                (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then hiWitCoord spec st₀ m₁ A_win (fw.2 e) h else hANE.choose)) := fun fw _ => by
          ext a; dsimp only [edgeFW, seqGridHiEdge, placedNewPts]
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
          constructor
          · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
            · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
              refine ⟨⟨j, hj⟩, hjEq.symm ▸ huA, ?_⟩; rw [dif_pos huA, dif_pos (hjEq.symm ▸ huA)]; simp_rw [← hjEq]; rfl
            · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
          · rintro (⟨j, hjA, rfl⟩ | ⟨e, heA, rfl⟩)
            · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hjA, ?_⟩; rw [dif_pos hjA, dif_pos hjA]; rfl
            · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
        let edgeR : (Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) →
            Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) := fun fw =>
          ((P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
              (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h else hANE.choose) ∪
            ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
              (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then hiWitCoord spec st₀ m₁ A_win (fw.2 e) h else hANE.choose))
        have hSumEq : (∑ fw ∈ I_dist.filter (fun fw => A ⊆ edgeFW fw), ∏ i ∈ edgeFW fw \ A, pHi i) =
            ∑ fw ∈ ((Base.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
                (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))).filter
              (fun fw => A ⊆ edgeR fw), ∏ i ∈ edgeR fw \ A, pHi i := by
          exact stkDev_edges_sum pHi A (f := edgeFW) (g := edgeR) hIeq hEdEq

        have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
        have hPathLe : r_tgt.pathLen ≤ p.Mstk := r_tgt.len.2
        have hCw1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 C_stk1)
        have hMfac1 : (1 : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := one_le_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac))
        have hCb1 : (1 : ℝ) ≤ 1 + C_b1_late := by linarith only [hCb10_l]
        have hStep1 : ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r_tgt.pathLen) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) := by
          have h1 : (A.card : ℝ) ^ q.Mfac ≤ (d : ℝ) ^ q.Mfac := pow_le_pow_left₀ (Nat.cast_nonneg _) hACard _
          have h2 : C_w ^ r_tgt.pathLen ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCw1 hPathLe
          have h3 : (1 : ℝ) ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hMfac1 (by linarith only [Nat.cast_nonneg (α := ℝ) d])) hCb1
          have h2K0 : 0 ≤ ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) := mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hKfac0_l _)
          have h4 := mul_le_mul (mul_le_mul_of_nonneg_left h1 h2K0) h2 (pow_nonneg hCw0_l r_tgt.pathLen) (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac))
          have h5 := le_mul_of_one_le_left (mul_nonneg (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac)) (pow_nonneg hCw0_l p.Mstk)) h3
          exact (le_of_eq (by ring)).trans ((le_trans h4 h5).trans_eq (by ring))
        have hRhs0_l0 : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (add_nonneg zero_le_one hCb10_l)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_l _)) (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hCw0_l _)
        have hUnwt : (∑ x ∈ I_dist.filter (fun x => A ⊆ edgeFW x), ∏ i ∈ edgeFW x \ A, pHi i) ≤
            C_ep_l * (egloL n)^(7*q.Mfac) * (n:ℝ)^(-(p.eta1/12)) * V_tgt := by
          rw [hSumEq]
          refine le_trans hB ?_
          have := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hMicroBinv (mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (le_trans zero_le_one hBinv1)) hRhs0_l0) hVtgt0
          dsimp only [C_ep_l, V_tgt, P_fac_tgt, S1_tgt, C_w, RB2, p] at this ⊢
          exact (le_of_eq (by ring)).trans (this.trans_eq (by ring))
        have hWt := le_trans hWtStrip (mul_le_mul_of_nonneg_left hUnwt hW0)
        have hFin := mul_le_mul_of_nonneg_left hWtVtgtToRef (mul_nonneg (mul_nonneg hCep0_l (pow_nonneg hLPos.le (7 * q.Mfac))) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12))))
        exact hWt.trans ((le_of_eq (by ring)).trans (hFin.trans_eq (by ring)))
    -- Weighted `k₀ = 0` mean-match via `stkRes_weighted_k0_zero_mean_match`!
    have hNewInAO : ∀ f ∈ Base, ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win := fun f hf j hj => by
      rcases hPtApprox j hj with ⟨hcA, _, _⟩
      refine (mem_seqGridActiveOpen_iff spec st₀ A_win _).mpr ⟨⟨_, hcA⟩, Finset.mem_inter.mpr ⟨?_, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j) (by simp [midSlot]))⟩⟩
      rw [hSt0Eq]; simp [initFullState]
    let pF : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Fin (2 * r_tgt.pathLen + 1) → ℝ := fun f i =>
      if h : f i ∈ seqGridActiveOpen spec st₀ A_win then pHi (hiPtCoord spec st₀ m₁ A_win (f i) h) else 0
    let wF : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → (Σ _ : Fin (2 * r_tgt.pathLen + 1), PaperBand1DirIdx p.R0) → ℝ := fun f e =>
      ∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir e.2 (f e.1)) {f e.1}).filter (seqGridWitActive spec st₀ A_win)).attach,
        pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)
    have hPfB : ∀ f ∈ Base, ∀ i ∈ r_tgt.template.nonRootPlacedSlots,
        (1 - 10 * ε_win) * (concreteRhoCell n k (band3RegionResCell (r_tgt.template.region i)) / (n : ℝ)) ≤ pF f i ∧
        pF f i ≤ (1 + 10 * ε_win) * (concreteRhoCell n k (band3RegionResCell (r_tgt.template.region i)) / (n : ℝ)) := fun f hf i hi => by
      rw [hPlEq, hPoldEmp, Finset.empty_union] at hi; rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      rcases hPtApprox j hj with ⟨hcA, hLoJ, hUpJ⟩
      have hAO := hNewInAO f hf j hj
      have hxF : f (midSlot j) ∈ st₀.openSet ∩ spec.cellPts (band3RegionResCell (r_tgt.template.region (midSlot j))) :=
        Finset.mem_inter.mpr ⟨by rw [hSt0Eq]; simp [initFullState], band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j) (by simp [midSlot]))⟩
      have hEqP : pF f (midSlot j) = seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl ⟨⟨_, hcA⟩, ⟨f (midSlot j), hxF⟩⟩) := by
        dsimp only [pF, pHi]; rw [dif_pos hAO]; exact pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi ⟨_, hcA⟩ _ hxF hAO
      have hId0 : stkResIdealFac hn M_dir RB2 r_tgt k₀ k j = concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j))) / (n : ℝ) := by
        dsimp only [stkResIdealFac]; rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, mul_one]
        have hB1 : ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n 0 d.1 ((band3RegionResCell (r_tgt.template.region (midSlot j))).band1Band d) = 1 :=
          Finset.prod_eq_one fun d _ => by unfold band1BetaTotStep; exact band1BetaTotStepGen_zero _ _ _ _ _ _ _
        rw [hB1, div_one]
      rw [hEqP]; rw [hId0] at hLoJ hUpJ; exact ⟨hLoJ, hUpJ⟩
    have hWfB : ∀ f ∈ Base, ∀ e ∈ S1_tgt,
        (1 - 10 * ε_win) * concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region e.1)) e.2 ≤ wF f e ∧
        wF f e ≤ (1 + 10 * ε_win) * concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region e.1)) e.2 := fun f hf e he =>
      hWitApprox0 hk0Z e.1 (Finset.mem_sigma.mp he).1 e.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp he).2).2 f hf
    set E_diag' : ℝ := ∑ fw ∈ I_diag, wt fw.1 *
      (∏ j ∈ P_new, pF fw.1 (midSlot j)) *
      (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pHi (hiWitCoord spec st₀ m₁ A_win (fw.2 e) h) else 0)
    have hEdiag'Le : E_diag' ≤ partialExpect pHi (H_hi 1) (w_hi 1) ∅ := by
      rw [hCompPE1 pHi ∅]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      refine Finset.sum_le_sum fun fw hfw => ?_
      have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
      have hfInj : Function.Injective fw.1 := (Finset.mem_filter.mp hfB).2.1
      have hwC : ∀ e, fw.2 e ∈ candWit fw.1 e := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).2).1
      rcases (Finset.mem_filter.mp hfw).2 with ⟨hPA, hWA⟩
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (hWtB fw.1 hfB).1
      have hPtNeW : ∀ j ∈ P_new, ∀ e : Fin m_l1, Sum.inl (fw.1 (midSlot j)) ≠ fw.2 e := fun j hj e hEq => by
        have hMem := hwC e; rw [← hEq] at hMem
        rcases Finset.mem_union.mp hMem with hR | hV
        · rcases Finset.mem_image.mp hR with ⟨u, hu, huEq⟩; have huEq' := Sum.inl.inj huEq; subst huEq'
          have hSlotNe : midSlot j ≠ s1Slot e := fun h => by
            have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e).1).1).2
            rw [← h, Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp hj).2.1] at hF; cases hF
          exact notMem_band1LineOfPtDir_of_height_gt (s1Dir e) (fw.1 (s1Slot e)) (fw.1 (midSlot j))
            ((Finset.mem_filter.mp hfB).2.2.2.2.1 _ _ hSlotNe.symm) (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).1
        · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
      let S_p := P_new.attach.image fun j => hiPtCoord spec st₀ m₁ A_win (fw.1 (midSlot j.1)) (hNewInAO fw.1 hfB j.1 j.2)
      let S_w := (Finset.univ : Finset (Fin m_l1)).image fun e => hiWitCoord spec st₀ m₁ A_win (fw.2 e) (hWA e)
      have hEqEd : edgeFW fw = S_p ∪ S_w := by
        ext a; dsimp only [edgeFW, seqGridHiEdge, S_p, S_w]
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
        constructor
        · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
          · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
            refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]
          · right; refine ⟨e, ?_⟩; rw [dif_pos heA]
        · rintro (⟨j, rfl⟩ | ⟨e, rfl⟩)
          · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hNewInAO fw.1 hfB j.1 j.2, ?_⟩; rw [dif_pos (hNewInAO fw.1 hfB j.1 j.2)]
          · right; refine ⟨e, hWA e, ?_⟩; rw [dif_pos (hWA e)]
      have hDisjSW : Disjoint S_p S_w := Finset.disjoint_left.mpr fun a ha1 ha2 => by
        dsimp only [S_p] at ha1; dsimp only [S_w] at ha2; rcases Finset.mem_image.mp ha1 with ⟨j, _, rfl⟩; rcases Finset.mem_image.mp ha2 with ⟨e, _, hEq⟩
        exact hiPtCoord_ne_hiWitCoord _ _ (hPtNeW j.1 j.2 e) hEq.symm
      rw [hEqEd, Finset.prod_union hDisjSW]
      have hPEq : (∏ j ∈ P_new, pF fw.1 (midSlot j)) = ∏ a ∈ S_p, pHi a := by
        dsimp only [S_p]
        rw [Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (hiPtCoord_injective _ _ h))))]
        rw [← Finset.prod_attach P_new]
        exact Finset.prod_congr rfl fun j _ => by dsimp [pF]; rw [dif_pos (hNewInAO fw.1 hfB j.1 j.2)]
      have hWLe : (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pHi (hiWitCoord spec st₀ m₁ A_win (fw.2 e) h) else 0) ≤ ∏ a ∈ S_w, pHi a := by
        have hEqW : (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pHi (hiWitCoord spec st₀ m₁ A_win (fw.2 e) h) else 0) =
            ∏ e : Fin m_l1, pHi (hiWitCoord spec st₀ m₁ A_win (fw.2 e) (hWA e)) := Finset.prod_congr rfl fun e _ => dif_pos (hWA e)
        rw [hEqW]
        have hp1 : ∀ a, pHi a ≤ 1 := fun a => (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).2
        exact stkDev_prod_le_image Finset.univ (fun e : Fin m_l1 => hiWitCoord spec st₀ m₁ A_win (fw.2 e) (hWA e)) pHi hpHi0 hp1

      rw [hPEq]; exact mul_le_mul_of_nonneg_left hWLe (Finset.prod_nonneg fun _ _ => hpHi0 _)
    have hValSplit : partialExpect pHi (H_hi 0) (w_hi 0) ∅ + E_diag' =
        ∑ f ∈ Base, wt f * ((∏ i ∈ r_tgt.template.nonRootPlacedSlots, pF f i) * (∏ e ∈ S1_tgt, wF f e)) := by
      rw [hCompPE0 pHi ∅]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      have hDistEq : (∑ fw ∈ I_dist, wt fw.1 * ∏ i ∈ edgeFW fw, pHi i) =
          ∑ fw ∈ I_dist, wt fw.1 * (∏ j ∈ P_new, pF fw.1 (midSlot j)) *
            (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pHi (hiWitCoord spec st₀ m₁ A_win (fw.2 e) h) else 0) := by
        refine Finset.sum_congr rfl fun fw hfw => ?_
        have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
        have hfInj : Function.Injective fw.1 := (Finset.mem_filter.mp hfB).2.1
        have hwD := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).2
        have hwInj : Function.Injective fw.2 := (mem_distinctWitTuples_parts hwD).2
        have hwC : ∀ e, fw.2 e ∈ candWit fw.1 e := Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts hwD).1
        rcases (Finset.mem_filter.mp hfw).2 with ⟨_, hWA⟩
        rw [mul_assoc]; congr 1
        have hPtNeW : ∀ j ∈ P_new, ∀ e : Fin m_l1, Sum.inl (fw.1 (midSlot j)) ≠ fw.2 e := fun j hj e hEq => by
          have hMem := hwC e; rw [← hEq] at hMem
          rcases Finset.mem_union.mp hMem with hR | hV
          · rcases Finset.mem_image.mp hR with ⟨u, hu, huEq⟩; have huEq' := Sum.inl.inj huEq; subst huEq'
            have hSlotNe : midSlot j ≠ s1Slot e := fun h => by
              have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e).1).1).2
              rw [← h, Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp hj).2.1] at hF; cases hF
            exact notMem_band1LineOfPtDir_of_height_gt (s1Dir e) (fw.1 (s1Slot e)) (fw.1 (midSlot j))
              ((Finset.mem_filter.mp hfB).2.2.2.2.1 _ _ hSlotNe.symm) (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).1
          · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
        let S_p := P_new.attach.image fun j => hiPtCoord spec st₀ m₁ A_win (fw.1 (midSlot j.1)) (hNewInAO fw.1 hfB j.1 j.2)
        let S_w := (Finset.univ : Finset (Fin m_l1)).image fun e => hiWitCoord spec st₀ m₁ A_win (fw.2 e) (hWA e)
        have hEqEd : edgeFW fw = S_p ∪ S_w := by
          ext a; dsimp only [edgeFW, seqGridHiEdge, S_p, S_w]
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
          constructor
          · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
            · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
              refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]
            · right; refine ⟨e, ?_⟩; rw [dif_pos heA]
          · rintro (⟨j, rfl⟩ | ⟨e, rfl⟩)
            · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hNewInAO fw.1 hfB j.1 j.2, ?_⟩; rw [dif_pos (hNewInAO fw.1 hfB j.1 j.2)]
            · right; refine ⟨e, hWA e, ?_⟩; rw [dif_pos (hWA e)]
        have hDisjSW : Disjoint S_p S_w := Finset.disjoint_left.mpr fun a ha1 ha2 => by
          dsimp only [S_p] at ha1; dsimp only [S_w] at ha2; rcases Finset.mem_image.mp ha1 with ⟨j, _, rfl⟩; rcases Finset.mem_image.mp ha2 with ⟨e, _, hEq⟩
          exact hiPtCoord_ne_hiWitCoord _ _ (hPtNeW j.1 j.2 e) hEq.symm
        rw [hEqEd, Finset.prod_union hDisjSW]
        congr 1
        · dsimp only [S_p]
          rw [Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (hiPtCoord_injective _ _ h))))]
          rw [← Finset.prod_attach P_new]
          exact Finset.prod_congr rfl fun j _ => by dsimp [pF]; rw [dif_pos (hNewInAO fw.1 hfB j.1 j.2)]
        · rw [Finset.prod_image (fun e₁ _ e₂ _ h => hwInj (hiWitCoord_injective _ _ h))]
          exact Finset.prod_congr rfl fun e _ => by rw [dif_pos (hWA e)]
      refine (congrArg (fun x => x + E_diag') hDistEq).trans ?_
      have hDisjDD : Disjoint I_dist I_diag := Finset.disjoint_left.mpr fun fw h1 h2 =>
        (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h2).1).2).2
          (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp h1).1).2).2
      have hUnionDD : I_dist ∪ I_diag = Base.sigma fun f => Fintype.piFinset fun e : Fin m_l1 => (candWit f e).filter (seqGridWitActive spec st₀ A_win) := by
        ext fw; simp only [Finset.mem_union, I_dist, I_diag, Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, pairAct, placedNewPts, Finset.mem_image]
        constructor
        · rintro (⟨⟨hfB, hw, _⟩, _, hWA⟩ | ⟨⟨hfB, hw, _⟩, _, hWA⟩) <;> exact ⟨hfB, fun e => ⟨hw e, hWA e⟩⟩
        · rintro ⟨hfB, hw⟩
          have hPA : ∀ u, (∃ j ∈ P_new, fw.1 (midSlot j) = u) → u ∈ seqGridActiveOpen spec st₀ A_win := by rintro _ ⟨j, hj, rfl⟩; exact hNewInAO fw.1 hfB j hj
          by_cases hInj : Function.Injective fw.2
          · exact Or.inl ⟨⟨hfB, fun e => (hw e).1, hInj⟩, hPA, fun e => (hw e).2⟩
          · exact Or.inr ⟨⟨hfB, fun e => (hw e).1, hInj⟩, hPA, fun e => (hw e).2⟩
      rw [← Finset.sum_union hDisjDD, hUnionDD, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun f _ => ?_
      dsimp only
      refine (Finset.mul_sum
        (Fintype.piFinset fun e : Fin m_l1 => (candWit f e).filter (seqGridWitActive spec st₀ A_win))
        (fun s => ∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (s e) then pHi (hiWitCoord spec st₀ m₁ A_win (s e) h) else 0)
        (wt f * (∏ j ∈ P_new, pF f (midSlot j)))).symm.trans ?_
      rw [mul_assoc (wt f)]
      refine congrArg (fun x : ℝ => wt f * x) (congrArg₂ (fun x y : ℝ => x * y) ?_ ?_)
      · rw [hPlEq, hPoldEmp, Finset.empty_union]; symm
        exact (Finset.prod_congr (by ext i; simp only [Finset.mem_image]) fun _ _ => rfl).trans
          (Finset.prod_image (s := P_new) (f := pF f) (g := midSlot (m := r_tgt.pathLen)) (fun _ _ _ _ h => hMidInj h))
      · rw [(Finset.prod_univ_sum (fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win))
          (fun _ w => if h : seqGridWitActive spec st₀ A_win w then pHi (hiWitCoord spec st₀ m₁ A_win w h) else 0)).symm]
        rw [← Finset.prod_attach S1_tgt]
        refine Fintype.prod_equiv eS1 _ _ fun e => ?_
        dsimp only [wF, candWit, reqLine1, exclPts, s1Slot, s1Dir]
        rw [← Finset.sum_attach ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (eS1 e).1.2 (f (eS1 e).1.1)) {f (eS1 e).1.1}).filter (seqGridWitActive spec st₀ A_win))]
        exact Finset.sum_congr rfl fun w _ => dif_pos (Finset.mem_filter.mp w.2).2
    have hMeanMatch : |partialExpect pHi (H_hi 0) (w_hi 0) ∅ - v_center| ≤ (1 / 16 : ℝ) * G := by
      have hkDiv : (k : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
        have hkLeMhi : k ≤ m_hi := by dsimp [m₁] at hm₁LeMhi; omega
        have h1 : (k : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr hkLeMhi) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
        rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne']; simpa [sub_eq_add_neg, add_comm] using h1
      have hB0Close : ∀ i ∈ r_tgt.template.nonRootOpenSlots, ∀ d_i : PaperBand1DirIdx p.R0, r_tgt.template.sig i d_i = false →
          1 - ε_win ≤ band1Beta0Step M_dir n k d_i.1 ((band3RegionResCell (r_tgt.template.region i)).band1Band d_i) := fun i _ d_i _ => by
        set Λ := band1CumLoadStep M_dir n k d_i.1 ((band3RegionResCell (r_tgt.template.region i)).band1Band d_i)
        have hΛ0 : 0 ≤ Λ := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
        have hΛCap : Λ ≤ 2 - 0.45 * certEpsDir := hBetaCap k hkLeN d_i _
        have hCapEq : band1Cap (band1ParamOfLoad Λ) = 2 - Λ := band1Cap_band1ParamOfLoad hΛ0 (by unfold certEpsDir at hΛCap; linarith only [hΛCap])
        have hSum : beta0Of (band1ParamOfLoad Λ) + betaTotOf (band1ParamOfLoad Λ) = 2 - Λ := by unfold band1Cap at hCapEq; unfold beta0Of betaTotOf; linarith only [hCapEq]
        have hTot1 : betaTotOf (band1ParamOfLoad Λ) ≤ 1 := betaTotOf_band1ParamOfLoad_le_one Λ
        have hΛLe : Λ ≤ certMaxStageRate * ((k : ℝ) / (n : ℝ)) := by
          dsimp only [Λ]; unfold band1CumLoadStep band1CumLoadStepGen
          calc _ ≤ (1 / (n : ℝ)) * ∑ _j ∈ Finset.range k, certMaxStageRate := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => band1TildeLambda_le_certMaxStageRate M_dir _ _ _) (by positivity)
            _ = certMaxStageRate * ((k : ℝ) / (n : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        have hΛEps : Λ ≤ ε_win := by
          have hE2 := hNe2 n hnE2
          have h1 : certMaxStageRate ≤ (n : ℝ) ^ δ := by
            have hC : certMaxStageRate ≤ max (32 * C_wt_l * C_e2_l / c_step_g + 1) (C_qsl_b + 1) := by
              refine le_trans ?_ (le_max_right _ _)
              have h20 : 0 ≤ 20 * p.C0 * p.uMax * p.eta1 := by
                have := p.C0_pos
                have := lt_of_lt_of_le zero_lt_one p.huMax_ge1
                have := p.eta1_pos
                positivity
              dsimp only [C_qsl_b]
              unfold certAlphaDiscDerivMax certAlphaDiscStepLip
              linarith only [h20]
            exact le_trans (le_mul_of_one_le_right certMaxStageRate_pos.le (one_le_pow₀ hLogGe1)) (le_trans (mul_le_mul_of_nonneg_right hC (by positivity)) hE2)
          have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
          exact le_trans hΛLe (le_trans (mul_le_mul_of_nonneg_left hkDiv certMaxStageRate_pos.le) (le_trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPos.le _)) h2.le))
        change 1 - ε_win ≤ beta0Of (band1ParamOfLoad Λ); linarith only [hSum, hTot1, hΛEps]
      have hQSlClose : ∀ i ∈ r_tgt.template.nonRootOpenSlots, 1 - ε_win ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_tgt.template.region i)) := fun i _ => by
        have hW := concreteQSlHat_window_lower hn3 p.R0 M_dir RB2 p.C0 p.uMax p.eta1 0 k (by simpa using hkLeN) (band3RegionResCell (r_tgt.template.region i))
        rw [zero_add] at hW
        have h0 : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 0 (band3RegionResCell (r_tgt.template.region i)) = 1 :=
          concreteQSlCell_zero_eq_one hn M_dir RB2 _
        try dsimp only at hW
        rw [h0, mul_one] at hW
        have hExp : 1 - (k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤
            Real.exp (-((k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))))) := by
          linarith only [Real.add_one_le_exp (-((k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)))))]
        have hSmall : (k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤ ε_win := by
          have hE2 := hNe2 n hnE2
          have hBLe : 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ C_qsl_b := by
            dsimp [C_qsl_b]; have hL0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; positivity
            have hD : certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ certAlphaDiscStepLip := div_le_self hL0 (by linarith only [hn1]); linarith only [hD, certMaxStageRate_pos]
          have hCLe : C_qsl_b * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
            have hC0 : 0 ≤ C_qsl_b := by dsimp [C_qsl_b]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos; have := (lt_of_lt_of_le zero_lt_one p.huMax_ge1); have := p.eta1_pos; positivity
            exact le_trans (mul_le_mul (le_trans (le_add_of_nonneg_right zero_le_one) (le_max_right _ _)) (by nlinarith only [hLogGe1] : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2) hLogPos.le (le_trans (add_nonneg hC0 zero_le_one) (le_max_right _ _))) hE2
          have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
          calc _ = (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * Real.log (n : ℝ) * ((k : ℝ) / (n : ℝ)) := by ring
            _ ≤ (C_qsl_b * Real.log (n : ℝ)) * (n : ℝ) ^ (-γ) := mul_le_mul (mul_le_mul_of_nonneg_right hBLe hLogPos.le) hkDiv (by positivity) (by dsimp [C_qsl_b]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos; have := (lt_of_lt_of_le zero_lt_one p.huMax_ge1); have := p.eta1_pos; positivity)
            _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_right hCLe (Real.rpow_nonneg hnPos.le _)
            _ = ε_win := h2
        exact le_trans (by linarith only [hSmall]) (le_trans hExp hW)
      have hBndMM := hNmm n hnMm
      have hM1 : (q.Mfac : ℝ) * (10 * ε_win) ≤ 1 / 4 := by
        have hC : 40 * (q.Mfac : ℝ) ≤ C_mm := by
          have hRem0 : 0 ≤ 64 * C_wt_l * (40 * (q.Mfac : ℝ) * (C_e0_l + 1) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 1) / c_step_g + 40 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) + 1 :=
            add_nonneg (add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCwtl0_l) (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (add_nonneg hCe0_0_l zero_le_one)) (mul_nonneg (by norm_num) (by positivity))) zero_le_one)) hcStepPos.le) (mul_nonneg (by norm_num) (by positivity))) zero_le_one
          dsimp only [C_mm]; linarith only [hRem0]
        have h1 : 40 * (q.Mfac : ℝ) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hLogGe1)) (le_trans (mul_le_mul_of_nonneg_right hC (by positivity)) hBndMM)
        have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
        rw [hEq, show (q.Mfac : ℝ) * (10 * (1 / (n : ℝ) ^ δ)) = (10 * (q.Mfac : ℝ)) / (n : ℝ) ^ δ by ring, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h1]
      have hM2 : ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win ≤ 1 / 4 := by
        have hC : 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) ≤ C_mm := by
          have hRem0 : 0 ≤ 64 * C_wt_l * (40 * (q.Mfac : ℝ) * (C_e0_l + 1) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 1) / c_step_g + 40 * (q.Mfac : ℝ) + 36 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) + 1 :=
            add_nonneg (add_nonneg (add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCwtl0_l) (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (add_nonneg hCe0_0_l zero_le_one)) (mul_nonneg (by norm_num) (by positivity))) zero_le_one)) hcStepPos.le) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (mul_nonneg (by norm_num) (by positivity))) zero_le_one
          dsimp only [C_mm]; linarith only [hRem0]
        have h1 : 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hLogGe1)) (le_trans (mul_le_mul_of_nonneg_right hC (by positivity)) hBndMM)
        have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
        rw [hEq, mul_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h1]
      have hMM := stkRes_weighted_k0_zero_mean_match hn3 hm q hQD r_tgt Base Finset.Subset.rfl wt hW0 hWtB
        (ε_m := 10 * ε_win) (δ_b0 := ε_win) (by dsimp [ε_win]; positivity) hM1 (by dsimp [ε_win]; positivity) hM2
        hB0Close hQSlClose (partialExpect pHi (H_hi 0) (w_hi 0) ∅) E_diag' 0 v_center
        (C_bj * (1 / (RB2 : ℝ)) * V_ref)
        (Finset.sum_nonneg fun fw hfw => mul_nonneg (mul_nonneg (hWtB fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1).1 (Finset.prod_nonneg fun j _ => by dsimp [pF]; split_ifs; exact hpHi0 _; exact le_rfl)) (Finset.prod_nonneg fun _ _ => by split_ifs; exact hpHi0 _; exact le_rfl))
        le_rfl (mul_nonneg (mul_nonneg hCbj (one_div_nonneg.mpr (Nat.cast_nonneg _))) hVref0) ⟨pF, wF, hValSplit, hPfB, hWfB⟩ (by
          have hEmp : stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt \ Base = ∅ := Finset.sdiff_self _
          erw [hEmp, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul, mul_zero]) (hJoinZero hk0Z)
      have hLin64 : (4 * (q.Mfac : ℝ) * (10 * ε_win) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win)) * (W_max * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_tgt k) ≤ (1 / 64 : ℝ) * G := by
        have hLLog : egloL n ≤ (Real.log (n : ℝ)) ^ 2 := by have hSq := egloL_sq_eq_log (by omega : 1 ≤ n); nlinarith only [hSq, hLGe1, hLogGe1]
        have hC : 64 * C_wt_l * (40 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ))) / c_step_g ≤ C_mm := by
          dsimp only [C_mm]
          have hA : 40 * (q.Mfac : ℝ) ≤ 40 * (q.Mfac : ℝ) * (C_e0_l + 1) := by
            have : (1 : ℝ) ≤ C_e0_l + 1 := le_add_of_nonneg_left hCe0_0_l
            exact le_mul_of_one_le_right (by positivity) this
          have hB' : 64 * C_wt_l * (40 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ))) / c_step_g ≤
              64 * C_wt_l * (40 * (q.Mfac : ℝ) * (C_e0_l + 1) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 1) / c_step_g :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hA]) (mul_nonneg (by norm_num) hCwtl0_l)) hcStepPos.le
          linarith only [hB', show 0 ≤ 40 * ((q.Mfac : ℝ) + ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 1 by positivity]
        have hCmm0 : 0 ≤ C_mm := le_trans (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCwtl0_l) (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (by norm_num) (by positivity)))) hcStepPos.le) hC
        have h1 : 64 * C_wt_l * (40 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ))) / c_step_g * egloL n ≤ (n : ℝ) ^ δ :=
          le_trans (mul_le_mul hC hLLog hLPos.le hCmm0) hBndMM
        have hFrac : (40 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ))) * ε_win * (C_wt_l * egloL n / c_step_g) ≤ 1 / 64 := by
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, show (40 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ))) * (1 / (n : ℝ) ^ δ) * (C_wt_l * egloL n / c_step_g) =
              (C_wt_l * (40 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ))) / c_step_g * egloL n) / (n : ℝ) ^ δ by ring,
              div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
          linarith only [h1, show 64 * (C_wt_l * (40 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ))) / c_step_g * egloL n) =
              64 * C_wt_l * (40 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ))) / c_step_g * egloL n by ring]
        rw [hVtgtEq]
        calc _ = ((40 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ))) * ε_win) * (W_max * V_tgt) := by ring
          _ ≤ ((40 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ))) * ε_win) * ((C_wt_l * egloL n / c_step_g) * G) :=
              mul_le_mul_of_nonneg_left hWtVtgtToG (by dsimp [ε_win]; positivity)
          _ = ((40 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ))) * ε_win * (C_wt_l * egloL n / c_step_g)) * G := by ring
          _ ≤ (1 / 64 : ℝ) * G := mul_le_mul_of_nonneg_right hFrac hGPos
      have hJoin64 : C_bj * (1 / (RB2 : ℝ)) * V_ref ≤ (1 / 64 : ℝ) * G := by
        have hBj := hNbj n hnBj; rw [pow_one] at hBj
        have hRB2Ge : (1 / 2 : ℝ) * (n : ℝ) ^ p.eta1 ≤ (RB2 : ℝ) := by
          have h2 : (2 : ℝ) ≤ (n : ℝ) ^ p.eta1 := le_trans (by linarith only [show 0 ≤ 128 * C_bj / c_step_g by positivity]) (le_trans (le_mul_of_one_le_right (by positivity) hLogGe1) hBj)
          have hF := (Nat.lt_floor_add_one ((n : ℝ) ^ p.eta1)).le; dsimp [RB2]; linarith only [h2, hF]
        have hL1 : egloL n ≤ Real.log (n : ℝ) := by have hSq := egloL_sq_eq_log (by omega : 1 ≤ n); nlinarith only [hSq, hLGe1, hLogGe1]
        have h1 : 128 * C_bj / c_step_g * egloL n ≤ (n : ℝ) ^ p.eta1 :=
          le_trans (mul_le_mul (le_add_of_nonneg_right (by norm_num) : 128 * C_bj / c_step_g ≤ 128 * C_bj / c_step_g + 4) hL1 hLPos.le (by positivity)) hBj
        have hFrac : C_bj * (1 / (RB2 : ℝ)) * (egloL n / c_step_g) ≤ 1 / 64 := by
          have hInv : 1 / (RB2 : ℝ) ≤ 2 / (n : ℝ) ^ p.eta1 := by
            rw [show 2 / (n : ℝ) ^ p.eta1 = 1 / ((1 / 2 : ℝ) * (n : ℝ) ^ p.eta1) by field_simp [(Real.rpow_pos_of_pos hnPos _).ne']]
            exact one_div_le_one_div_of_le (by positivity) hRB2Ge
          calc C_bj * (1 / (RB2 : ℝ)) * (egloL n / c_step_g)
              ≤ C_bj * (2 / (n : ℝ) ^ p.eta1) * (egloL n / c_step_g) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInv hCbj) (by positivity)
            _ = (2 * C_bj / c_step_g * egloL n) / (n : ℝ) ^ p.eta1 := by ring
            _ ≤ 1 / 64 := stkDev_join_rescale (Real.rpow_pos_of_pos hnPos _) h1
        calc C_bj * (1 / (RB2 : ℝ)) * V_ref ≤ C_bj * (1 / (RB2 : ℝ)) * ((egloL n / c_step_g) * G) := mul_le_mul_of_nonneg_left hVrefToG (by positivity)
          _ = (C_bj * (1 / (RB2 : ℝ)) * (egloL n / c_step_g)) * G := by ring
          _ ≤ (1 / 64 : ℝ) * G := mul_le_mul_of_nonneg_right hFrac hGPos
      linarith only [hGPos, hMM, hLin64, hEdiag'Le, hE1Empty64, hJoin64]
    have hEHi2Z : ∀ A, partialExpect pHi (H_hi 2) (w_hi 2) A = 0 := fun A => by rw [hCompPE2 pHi A]; simp
    let eHiVal : ℝ := C_lhi_tot * V_ref
    let e'HiVal : ℝ := (C_wt_l * C_ep_l) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * V_ref
    have heHi0 : 0 ≤ eHiVal := mul_nonneg hClhiPos.le hVref0
    have he'Hi0 : 0 ≤ e'HiVal := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCwtl0_l hCep0_l) (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hVref0
    have he'HiLe : e'HiVal ≤ eHiVal := mul_le_mul_of_nonneg_right hEpToLate hVref0
    let E_hi : Fin 3 → ℝ := ![eHiVal, eHiVal, 0]
    let E'_hi : Fin 3 → ℝ := ![e'HiVal, e'HiVal, 0]
    have hE'Hi0 : ∀ j : Fin 3, 0 ≤ E'_hi j := fun j => by fin_cases j; exact he'Hi0; exact he'Hi0; exact le_rfl
    have hE'HiLe : ∀ j : Fin 3, E'_hi j ≤ E_hi j := fun j => by fin_cases j; exact he'HiLe; exact he'HiLe; exact le_rfl
    refine ⟨H_hi, w_hi, E_hi, E'_hi, hCompW0, hCompDeg, hE'Hi0, hE'HiLe, ?_, ?_, ?_, hMeanMatch, ?_, ?_⟩
    · intro j; fin_cases j
      · exact hE0Empty
      · exact hE1EmptyL
      · change partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ 0; rw [hEHi2Z ∅]
    · intro j A hANE; fin_cases j
      · exact hE0NE A hANE
      · exact hE1NE A hANE
      · change partialExpect pHi (H_hi 2) (w_hi 2) A ≤ 0; rw [hEHi2Z A]
    · intro j; fin_cases j
      · exact hKvLate _ _ heHi0 he'Hi0 le_rfl le_rfl
      · exact hKvLate _ _ heHi0 he'Hi0 le_rfl le_rfl
      · change kvConst d * Real.sqrt (E_hi 2 * E'_hi 2) * lam ^ d ≤ (1 / 72 : ℝ) * G
        have hZ : kvConst d * Real.sqrt (E_hi 2 * E'_hi 2) * lam ^ d = 0 := by simp [E_hi, E'_hi]
        rw [hZ]; exact mul_nonneg (by norm_num) hGPos
    · rw [hEHi2Z ∅, add_zero]; linarith only [hE1Empty64, hGPos]
    · intro s hPosS hStop _ hNotFailS
      rcases hEnvS s hPosS hStop with ⟨hGoodS, hVE_s, hTE_s⟩
      have hInvEnd := seqGridSample_disjoint_and_fullBand1Invariant hmLe hn hPosS hGoodS hNotFailS hDisj0 hInv1_0 m₁ le_rfl
      let stEnd := (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st
      have hSand := seqGridSample_upper_microscopic_sandwich hmLe hn hPosS hGoodS hNotFailS hVE_s hTE_s m₁ le_rfl
        Base wt (fun f hf => (hWtB f hf).1) placedNewPts (fun _ _ u _ => by rw [hSt0Eq]; simp [initFullState])
        reqLine1 exclPts (fun _ _ _ => by rw [hSt0Eq]; simp [initFullState])
        stEnd rfl (IsStkStateValidRes r_tgt.template stEnd)
        (fun f _ hV u hu => by
          have hMic := (isStkStateValidRes_iff_microscopic hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 r_tgt.template stEnd hInvEnd.2.1 f).mp hV
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
          exact hMic.2.1 _ (Finset.mem_image.mpr ⟨midSlot j, hPlEq ▸ Finset.mem_image_of_mem _ (Finset.mem_union_right _ hj), rfl⟩))
        (fun f _ hV e => by
          have hMic := (isStkStateValidRes_iff_microscopic hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 r_tgt.template stEnd hInvEnd.2.1 f).mp hV
          dsimp only [reqLine1]; rw [hMic.2.2.1 (s1Slot e) (hS1Mem e).1 (s1Dir e) (hS1Mem e).2])
        (fun f _ hV e u hu => by
          have hMic := (isStkStateValidRes_iff_microscopic hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 r_tgt.template stEnd hInvEnd.2.1 f).mp hV
          rw [Finset.mem_singleton.mp hu]
          exact fun hPl => Finset.disjoint_left.mp hInvEnd.1 (hMic.1 _ (Finset.mem_image_of_mem _ (hS1Mem e).1)) hPl)

      have hC := hCompEval s
      have hPoly2NN : 0 ≤ hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s) := by
        rw [← hC.2.2]; exact Finset.sum_nonneg fun _ h => absurd h (Finset.notMem_empty _)
      unfold stkResValidSet; rw [← hC.1, ← hC.2.1]; linarith only [hSand, hPoly2NN]
  · as_aux_lemma => -- **CASE 2: `k₀ > 0`** (`m_l1 = 0`, `Base_k0` + `I_prom`, EXACT `v_center` mean-match via `stkRes_weighted_k0_pos_mean_match`!)
    have hk0Pos : 0 < k₀ := Nat.pos_of_ne_zero hk0Z
    have hPlRefNE : r_ref.template.nonRootPlacedSlots.Nonempty := by
      by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have : k₀ = 0 := by dsimp [k₀]; unfold stkResK0; rw [hEmp]; simp
      omega
    obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup r_ref.template.nonRootPlacedSlots hPlRefNE
      (fun i => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r_ref.template.region i)))
    have hk0GeDiv : n / certMassDen ≤ k₀ := by
      have hPos : 0 < paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r_ref.template.region iStar)) := by rw [← hSup]; exact hk0Pos
      exact (stage_entryTick_ge_div_of_pos (n := n) _ (hElig.2.2 iStar hiStar).1 hPos).trans_eq hSup.symm
    have hOldFrozen : ∀ j ∈ P_old,
        paperRefinedCellExitTick n p.R0 (band3RegionResCell (r_tgt.template.region (midSlot j))) ≤ k₀ ∧
        1 / (20000 * (certMassDen : ℝ)) ≤ concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j))) := fun j hj => by
      have hjT := (Finset.mem_filter.mp hj).2.1
      have hjLt := (Finset.mem_filter.mp hj).2.2
      have hjPl : midSlot j ∈ r_tgt.template.nonRootPlacedSlots :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT⟩, by simp [midSlot]⟩
      have hG := hTgtPlGood (midSlot j) hjPl
      have hFr := concreteRhoCell_frozen_of_lt_entryTick hnDen hG.1 (hElig.2.2 iStar hiStar).1 hG.2.1 (by rw [← hSup]; exact hjLt)
      exact ⟨(by have h := hFr.1; rwa [← hSup] at h), hFr.2 k (by rw [← hSup]; exact hk0Lt.le) hkLeN⟩
    have hOldGe : ∀ j ∈ P_old, c_old ≤ concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j))) := fun j hj =>
      le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (hOldFrozen j hj).2
    have hS1Ge : ∀ i ∈ r_tgt.template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx p.R0, r_tgt.template.sig i d = true →
        c_old ≤ concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region i)) d := fun i _ d _ => by
      have hB1 := (concreteBeta1Cell_bounds hn hM hDiv80k hMSize hSn hkLeN (band3RegionResCell (r_tgt.template.region i)) d).1
      have hDivLo : (n : ℝ) / (2 * (certMassDen : ℝ)) ≤ ((n / certMassDen : ℕ) : ℝ) := by
        have h1 : n - certMassDen ≤ (n / certMassDen) * certMassDen := by
          have hDM := Nat.div_add_mod n certMassDen; rw [mul_comm] at hDM; have hML := Nat.mod_lt n (by unfold certMassDen; omega : 0 < certMassDen); omega
        have h2 : (n : ℝ) - (certMassDen : ℝ) ≤ ((n / certMassDen : ℕ) : ℝ) * (certMassDen : ℝ) := by
          have hSub : ((n - certMassDen : ℕ) : ℝ) = (n : ℝ) - (certMassDen : ℝ) := Nat.cast_sub (by omega)
          rw [← hSub]; exact_mod_cast h1
        have hnGe2 : 2 * (certMassDen : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnDen
        rw [div_le_iff₀ (by unfold certMassDen; positivity)]; linarith only [h2,hnGe2]
      have hkFrac : 1 / (2 * (certMassDen : ℝ)) ≤ (k : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by unfold certMassDen; positivity) hnPos]
        have hLe : ((n / certMassDen : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
        have hM := mul_le_mul_of_nonneg_right hDivLo (by unfold certMassDen; positivity : (0 : ℝ) ≤ 2 * (certMassDen : ℝ))
        have hEq : (n : ℝ) / (2 * (certMassDen : ℝ)) * (2 * (certMassDen : ℝ)) = (n : ℝ) := div_mul_cancel₀ _ (show (2 * (certMassDen : ℝ)) ≠ 0 by unfold certMassDen; positivity)
        rw [one_mul]
        exact hEq.symm.trans_le (hM.trans (mul_le_mul_of_nonneg_right hLe (by positivity)))
      exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (le_trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hkFrac certBeta1LoConst_pos.le) hB1)
    let Base_all := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).filter fun f =>
      ∀ i : Fin (2 * r_tgt.pathLen + 1), i.1 ≠ 0 → IsSlotActiveAt st₀ P_old i (f i)
    let Base_k0 := Base_all.filter fun f =>
      ∀ i ∈ r_tgt.template.nonRootOpenSlots, siteStateSig st₀ (f i) = r_tgt.template.sig i
    let BaseAct := Base_all.filter fun f => ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win
    let I_prom := (S1_tgt ×ˢ BaseAct).sigma fun ef =>
      (seqGridCandWit spec st₀ m₁ (band1LineOfPtDir ef.1.2 (ef.2 ef.1.1)) {ef.2 ef.1.1}).filter (seqGridWitActive spec st₀ A_win)
    have hUFin : (Finset.univ : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))).Nonempty :=
      ⟨seqGridHiEquivFin spec st₀ m₁ A_win (Sum.inr (Sum.inr (⟨0, hn⟩, ⟨0, hn⟩))), Finset.mem_univ _⟩
    let edge_prom : (Σ _ : (Σ _ : Fin (2 * r_tgt.pathLen + 1), PaperBand1DirIdx p.R0) × (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n),
        SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) := fun x =>
      if hU : (Finset.univ : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))).Nonempty then
        (if hw : seqGridWitActive spec st₀ A_win x.2 then {hiWitCoord spec st₀ m₁ A_win x.2 hw} else ∅) ∪
        (P_new.attach.filter (fun j => x.1.2 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
          (fun (j : {x // x ∈ P_new}) => if h : x.1.2 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then
              hiWitCoord spec st₀ m₁ A_win (Sum.inl (x.1.2 (midSlot j.1))) h else hU.choose)
      else ∅
    let placedNewPts : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Finset (Fin n × Fin n) := fun f => P_new.image fun j => f (midSlot j)
    have hPNewLePl : P_new.card ≤ r_tgt.template.nonRootPlacedSlots.card := by
      rw [hPlEq, Finset.card_image_of_injective _ hMidInj, Finset.card_union_of_disjoint hDisjP]; omega
    have hCardP : ∀ f ∈ Base_k0, (placedNewPts f).card + 0 ≤ d := fun f _ => by have : (placedNewPts f).card ≤ P_new.card := Finset.card_image_le; dsimp only [d]; omega
    have hDegProm : ∀ x ∈ I_prom, (edge_prom x).card ≤ d := fun x _ => by
      dsimp only [edge_prom]; rw [dif_pos hUFin]
      calc _ ≤ (if hw : seqGridWitActive spec st₀ A_win x.2 then ({hiWitCoord spec st₀ m₁ A_win x.2 hw} : Finset _) else ∅).card + ((P_new.attach.filter _).image _).card := Finset.card_union_le _ _
        _ ≤ 1 + P_new.card := Nat.add_le_add (by show _ ≤ 1; split_ifs <;> simp) (le_trans Finset.card_image_le (by simpa using Finset.card_filter_le P_new.attach _))
        _ ≤ d := by dsimp only [d]; omega
    let candWit0 : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Fin 0 → Finset (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) :=
      fun f e => seqGridCandWit spec st₀ m₁ ((fun _ => Fin.elim0) f e) ((fun _ => Fin.elim0) f e)
    let pairAct0 : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) × (Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Prop :=
      fun fw => (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_dist0 := (Base_k0.sigma fun f => distinctWitTuples (candWit0 f)).filter fun fw => pairAct0 (fw.1, fw.2)
    let I_diag0 := (Base_k0.sigma fun f => (Fintype.piFinset (candWit0 f)).filter fun w => ¬ Function.Injective w).filter fun fw => pairAct0 (fw.1, fw.2)
    let edgeFW0 := fun fw : (Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      seqGridHiEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2
    rcases stkDev_compile_seqGrid_upper_polys_ex spec st₀ n k₀ m₁ (N - k₀) A_win hDisjCells L_lo L_mid
      (m_l1 := 0) (d_base := d) Base_k0 wt (fun f hf => (hWtB f (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1).1)
      placedNewPts hCardP (fun _ => Fin.elim0) (fun _ => Fin.elim0)
      I_prom (fun x => wt x.1.2)
      (fun x hx => (hWtB x.1.2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx).1).2).1).1).1)
      edge_prom hDegProm with
      ⟨H_hi, w_hi, hCompW0, hCompDeg, hCompPE0_raw, hCompPE1_raw, hCompPE2_raw, hCompEval⟩
    have hCompPE0 : ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
        (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        partialExpect pHi (H_hi 0) (w_hi 0) A =
          ∑ fw ∈ I_dist0.filter (fun fw => A ⊆ edgeFW0 fw), wt fw.1 * ∏ i ∈ edgeFW0 fw \ A, pHi i := fun pHi A =>
      (hCompPE0_raw I_dist0 edgeFW0 (fun _ => rfl) (fun fw => by
        simp only [I_dist0, Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, pairAct0, candWit0, and_assoc]) pHi A).trans
        (Finset.sum_congr (by ext fw; simp only [Finset.mem_filter]) fun _ _ => rfl)
    have hCompPE1 : ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
        (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        partialExpect pHi (H_hi 1) (w_hi 1) A =
          ∑ fw ∈ I_diag0.filter (fun fw => A ⊆ edgeFW0 fw), wt fw.1 * ∏ i ∈ edgeFW0 fw \ A, pHi i := fun pHi A =>
      (hCompPE1_raw I_diag0 edgeFW0 (fun _ => rfl) (fun fw => by
        simp only [I_diag0, Finset.mem_filter, Finset.mem_sigma, Fintype.mem_piFinset, pairAct0, candWit0, and_assoc]) pHi A).trans
        (Finset.sum_congr (by ext fw; simp only [Finset.mem_filter]) fun _ _ => rfl)
    have hCompPE2 : ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
        (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        partialExpect pHi (H_hi 2) (w_hi 2) A =
          ∑ a ∈ I_prom.filter (fun a => A ⊆ edge_prom a), wt a.1.2 * ∏ i ∈ edge_prom a \ A, pHi i := fun pHi A =>
      (hCompPE2_raw pHi A).trans (Finset.sum_congr (by ext a; simp only [Finset.mem_filter]) fun _ _ => rfl)
    have hDiag0Emp : I_diag0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw =>
      (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).2).2 (fun a => Fin.elim0 a)
    have hEHi1Z : ∀ A, partialExpect pHi (H_hi 1) (w_hi 1) A = 0 := fun A => by rw [hCompPE1 pHi A, hDiag0Emp]; simp
    have hUnpBase := stk_base_unpinned_expect_le (k₀ := k₀) (k_eval := k) hn3 hm (by positivity) q hQD
      hStk0 hQSlWinK r_tgt hGoodTgt.2 hRoot0 P_old P_new hPartP hDisjP
      (fun i hi hNO => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, fun j hj => absurd hj (Finset.notMem_empty j)⟩) hNO)
      Base_k0 (Finset.filter_subset _ _) (K_fac := K_fac) (le_trans (by norm_num) (le_max_left 2 _)) hcOldPos (min_le_left _ _) hOldGe hS1Ge
    have hIdealLeKFac : ∀ j ∈ P_new, stkResIdealFac hn M_dir RB2 r_tgt k₀ k j ≤
        K_fac * (concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r_tgt.template.region (midSlot j))) := fun j _ => by
      set c := band3RegionResCell (r_tgt.template.region (midSlot j))
      have hBetaProd : (0.225 * certEpsDir) ^ D ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d) := by
        rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
        exact Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; positivity) fun d _ =>
          betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) (hBetaCap k₀ hk0LtN.le d (c.band1Band d))
      have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c := Real.exp_pos _
      have hBtPos : 0 < (0.225 * certEpsDir) ^ D := by unfold certEpsDir; positivity
      have hKGe : 1 / ((0.225 * certEpsDir) ^ D) ≤ K_fac := le_trans (by
        have : 1 / ((0.225 * certEpsDir) ^ D) ≤ 2 / ((0.225 * certEpsDir) ^ D) := div_le_div_of_nonneg_right (by norm_num) hBtPos.le
        exact this) (le_max_right _ _)
      unfold stkResIdealFac
      calc (concreteRhoCell n k c / (n : ℝ)) / ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c)
          ≤ (concreteRhoCell n k c / (n : ℝ)) / ((0.225 * certEpsDir) ^ D * concreteQSlCell hn M_dir RB2 k₀ c) :=
            div_le_div_of_nonneg_left (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (by positivity) (mul_le_mul_of_nonneg_right hBetaProd hQPos.le)
        _ = (1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by field_simp [hBtPos.ne', hQPos.ne', hnPos.ne']
        _ ≤ K_fac * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKGe (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) hQPos.le
    have hBaseK0IdealLe : (Base_k0.card : ℝ) * (∏ j ∈ P_new, stkResIdealFac hn M_dir RB2 r_tgt k₀ k j) ≤ C_e0_l * V_tgt := by
      have hPLe : (∏ j ∈ P_new, stkResIdealFac hn M_dir RB2 r_tgt k₀ k j) ≤
          ∏ j ∈ P_new, K_fac * (concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j))) / (n : ℝ)) /
            concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r_tgt.template.region (midSlot j))) :=
        Finset.prod_le_prod₀ (fun j _ => by unfold stkResIdealFac; exact div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) (Real.exp_pos _).le)) hIdealLeKFac
      exact le_trans (mul_le_mul_of_nonneg_left hPLe (Nat.cast_nonneg _)) (le_trans hUnpBase (mul_le_mul_of_nonneg_right hCe0_right hVtgt0))
    have hE0Empty : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ C_lhi_tot * V_ref := by
      rw [hCompPE0 pHi ∅]
      have hWtStrip : (∑ fw ∈ I_dist0.filter (fun fw => ∅ ⊆ edgeFW0 fw), wt fw.1 * ∏ i ∈ edgeFW0 fw \ ∅, pHi i) ≤
          W_max * (∑ fw ∈ I_dist0, ∏ i ∈ edgeFW0 fw, pHi i) := by
        rw [Finset.mul_sum]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
        exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
          (hWtB fw.1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1).1).1).2 (Finset.prod_nonneg fun _ _ => hpHi0 _)
      have hPerFW : ∀ fw ∈ I_dist0, (∏ i ∈ edgeFW0 fw, pHi i) ≤
          ∏ j ∈ P_new, K_fac * (concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j))) / (n : ℝ)) /
            concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r_tgt.template.region (midSlot j))) := fun fw hfw => by
        have hfB : fw.1 ∈ Base_k0 := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
        have hfG := (Finset.mem_filter.mp (Finset.mem_filter.mp hfB).1).1
        have hfInj : Function.Injective fw.1 := (Finset.mem_filter.mp hfG).2.1
        have hPA : ∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win := (Finset.mem_filter.mp hfw).2.1
        have hEdEq : edgeFW0 fw = P_new.attach.image (fun j => hiPtCoord spec st₀ m₁ A_win (fw.1 (midSlot j.1)) (hPA _ (Finset.mem_image_of_mem _ j.2))) := by
          ext a; dsimp only [edgeFW0, seqGridHiEdge, placedNewPts]
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ, IsEmpty.exists_iff, or_false]
          constructor
          · rintro ⟨u, huA, rfl⟩; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
            refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]
          · rintro ⟨j, rfl⟩; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hPA _ (Finset.mem_image_of_mem _ j.2), ?_⟩
            rw [dif_pos (hPA _ (Finset.mem_image_of_mem _ j.2))]
        rw [hEdEq, Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (hiPtCoord_injective _ _ h))))]
        rw [← Finset.prod_attach P_new]
        exact Finset.prod_le_prod₀ (fun _ _ => hpHi0 _) fun j _ =>
          hPtFac j.1 j.2 (fw.1 (midSlot j.1)) (hPA _ (Finset.mem_image_of_mem _ j.2))
            (band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j.1) (by simp [midSlot])))
      have hCardLe : (I_dist0.card : ℝ) ≤ (Base_k0.card : ℝ) := by
        have hNat : I_dist0.card ≤ Base_k0.card := by
          refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) ?_
          rw [Finset.card_sigma]
          calc ∑ f ∈ Base_k0, (distinctWitTuples (candWit0 f)).card
              ≤ ∑ _f ∈ Base_k0, 1 := Finset.sum_le_sum fun f _ => by
                  have hC1 : (distinctWitTuples (candWit0 f)).card ≤ Fintype.card (Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) := Finset.card_le_univ _
                  simpa using hC1
            _ = Base_k0.card := by simp
        exact_mod_cast hNat
      have hProdNN : 0 ≤ ∏ j ∈ P_new, K_fac * (concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r_tgt.template.region (midSlot j))) :=
        Finset.prod_nonneg fun _ _ => div_nonneg (mul_nonneg (by positivity) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) (Real.exp_pos _).le
      have hUnwt : (∑ fw ∈ I_dist0, ∏ i ∈ edgeFW0 fw, pHi i) ≤ C_e0_l * V_tgt :=
        le_trans (Finset.sum_le_sum hPerFW) (by rw [Finset.sum_const, nsmul_eq_mul]; exact le_trans (mul_le_mul_of_nonneg_right hCardLe hProdNN) (le_trans hUnpBase (mul_le_mul_of_nonneg_right hCe0_right hVtgt0)))
      have hCe0Le : C_wt_l * C_e0_l ≤ C_lhi_tot := hCe0LeLhi
      calc _ ≤ C_e0_l * (W_max * V_tgt) := by have := le_trans hWtStrip (mul_le_mul_of_nonneg_left hUnwt hW0); exact this.trans_eq (by ring)
        _ ≤ C_e0_l * (C_wt_l * V_ref) := mul_le_mul_of_nonneg_left hWtVtgtToRef hCe0_0_l
        _ ≤ C_lhi_tot * V_ref := by have := mul_le_mul_of_nonneg_right hCe0Le hVref0; exact (le_of_eq (by ring)).trans this
    have hE0NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 0) (w_hi 0) A ≤
        (C_wt_l * C_ep_l) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * V_ref := fun A hANE => by
      rw [hCompPE0 pHi A]
      by_cases hAd : d < A.card
      · have hEmp : I_dist0.filter (fun fw => A ⊆ edgeFW0 fw) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw => by
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeFW0 fw).card ≤ d := le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _) (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1); omega
        rw [hEmp, Finset.sum_empty]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCwtl0_l hCep0_l) (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hVref0
      · have hWtStrip : (∑ fw ∈ I_dist0.filter (fun fw => A ⊆ edgeFW0 fw), wt fw.1 * ∏ i ∈ edgeFW0 fw \ A, pHi i) ≤
            W_max * (∑ fw ∈ I_dist0.filter (fun fw => A ⊆ edgeFW0 fw), ∏ i ∈ edgeFW0 fw \ A, pHi i) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
            (hWtB fw.1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1).1).1).2 (Finset.prod_nonneg fun _ _ => hpHi0 _)
        have hB := stk_base_partialExpect_nonempty_le (k₀ := k₀) (k_eval := k) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
          hm hmRB2LeN hRB2955 (by positivity) q hQD hInv0 hDisj0 hHS0 hStk1_0 hPre0
          (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWinK r_tgt hRoot0 P_old P_new hPartP hDisjP hLive A_win
          (hiWitCoord spec st₀ m₁ A_win) (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
          (m_l1 := 0) Fin.elim0 Fin.elim0 (fun e => Fin.elim0 e) (fun a => Fin.elim0 a)
          Base_k0 (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1,
            fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2 i (Finset.mem_filter.mp hi).2.1⟩)
          pHi hpHi0 (K_fac := K_fac) (le_trans (by norm_num) (le_max_left 2 _)) hPtFac (fun e => Fin.elim0 e) hBinv1 hInvTgt A hANE
        have hCand0Eq : ∀ f, candWit0 f = fun e : Fin 0 => Fin.elim0 e := fun _ => funext fun e => Fin.elim0 e
        have hIeq : I_dist0 = (Base_k0.sigma fun f => distinctWitTuples (fun e : Fin 0 => Fin.elim0 e)).filter fun fw =>
            (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e)) := by
          ext fw
          simp only [I_dist0, Finset.mem_filter, pairAct0, placedNewPts, hCand0Eq, Finset.forall_mem_image]

        have hEdEq : ∀ fw ∈ I_dist0, edgeFW0 fw =
            ((P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
                (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h else hANE.choose) ∪
              ((Finset.univ : Finset (Fin 0)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
                (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then hiWitCoord spec st₀ m₁ A_win (fw.2 e) h else hANE.choose)) := fun fw _ => by
          ext a; dsimp only [edgeFW0, seqGridHiEdge, placedNewPts]
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ, IsEmpty.exists_iff, or_false]
          constructor
          · rintro ⟨u, huA, rfl⟩; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
            refine ⟨⟨j, hj⟩, hjEq.symm ▸ huA, ?_⟩; rw [dif_pos huA, dif_pos (hjEq.symm ▸ huA)]; simp_rw [← hjEq]; rfl
          · rintro ⟨j, hjA, rfl⟩; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hjA, ?_⟩; rw [dif_pos hjA, dif_pos hjA]; rfl
        let edgeR : (Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) →
            Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) := fun fw =>
          ((P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
              (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h else hANE.choose) ∪
            ((Finset.univ : Finset (Fin 0)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
              (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then hiWitCoord spec st₀ m₁ A_win (fw.2 e) h else hANE.choose))
        have hSumEq : (∑ fw ∈ I_dist0.filter (fun fw => A ⊆ edgeFW0 fw), ∏ i ∈ edgeFW0 fw \ A, pHi i) =
            ∑ fw ∈ ((Base_k0.sigma fun f => distinctWitTuples (fun e : Fin 0 => Fin.elim0 e)).filter fun fw =>
                (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e))).filter
              (fun fw => A ⊆ edgeR fw), ∏ i ∈ edgeR fw \ A, pHi i := by
          exact stkDev_edges_sum pHi A (f := edgeFW0) (g := edgeR) hIeq hEdEq

        have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
        have hPathLe : r_tgt.pathLen ≤ p.Mstk := r_tgt.len.2
        have hCw1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 C_stk1)
        have hMfac1 : (1 : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := one_le_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac))
        have hCb1 : (1 : ℝ) ≤ 1 + C_b1_late := by linarith only [hCb10_l]
        have hStep1 : ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r_tgt.pathLen) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) := by
          have h1 : (A.card : ℝ) ^ q.Mfac ≤ (d : ℝ) ^ q.Mfac := pow_le_pow_left₀ (Nat.cast_nonneg _) hACard _
          have h2 : C_w ^ r_tgt.pathLen ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCw1 hPathLe
          have h3 : (1 : ℝ) ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hMfac1 (by linarith only [Nat.cast_nonneg (α := ℝ) d])) hCb1
          have h2K0 : 0 ≤ ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) := mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hKfac0_l _)
          have h4 := mul_le_mul (mul_le_mul_of_nonneg_left h1 h2K0) h2 (pow_nonneg hCw0_l r_tgt.pathLen) (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac))
          have h5 := le_mul_of_one_le_left (mul_nonneg (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac)) (pow_nonneg hCw0_l p.Mstk)) h3
          exact (le_of_eq (by ring)).trans ((le_trans h4 h5).trans_eq (by ring))
        have hRhs0_l0 : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (add_nonneg zero_le_one hCb10_l)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_l _)) (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hCw0_l _)
        have hUnwt : (∑ x ∈ I_dist0.filter (fun x => A ⊆ edgeFW0 x), ∏ i ∈ edgeFW0 x \ A, pHi i) ≤
            C_ep_l * (egloL n)^(7*q.Mfac) * (n:ℝ)^(-(p.eta1/12)) * V_tgt := by
          rw [hSumEq]
          refine le_trans hB ?_
          have := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hMicroBinv (mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (le_trans zero_le_one hBinv1)) hRhs0_l0) hVtgt0
          dsimp only [C_ep_l, V_tgt, P_fac_tgt, S1_tgt, C_w, RB2, p] at this ⊢
          exact (le_of_eq (by ring)).trans (this.trans_eq (by ring))
        have hWt := le_trans hWtStrip (mul_le_mul_of_nonneg_left hUnwt hW0)
        have hFin := mul_le_mul_of_nonneg_left hWtVtgtToRef (mul_nonneg (mul_nonneg hCep0_l (pow_nonneg hLPos.le (7 * q.Mfac))) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12))))
        exact hWt.trans ((le_of_eq (by ring)).trans (hFin.trans_eq (by ring)))
    -- `H_hi 2` (`I_prom`) bounds: `m₁ / n ≤ n^{-γ} ≤ ε_win`!
    have hm₁DivN : (m₁ : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
      have h1 : (m₁ : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr hm₁LeMhi) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
      rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne']; simpa [sub_eq_add_neg, add_comm] using h1
    have hm₁DivLe1 : (m₁ : ℝ) / (n : ℝ) ≤ 1 := le_trans hm₁DivN (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by dsimp [γ]; have hγ : 0 < p.eta1 / (16 * (q.Mfac : ℝ)) := (by have := p.eta1_pos; have := q.Mfac_pos; positivity); linarith only [hγ]))
    have hPromCall := fun A => stk_prom_partialExpect_le (k₀ := k₀) (k_eval := k) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
      hm hmRB2LeN hRB2955 (by positivity) (by positivity) q hQD
      hInv0 hDisj0 hHS0 hStk0 hStk1_0 hPre0 (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWinK
      r_tgt hGoodTgt.2 hRoot0 P_old P_new hPartP hDisjP
      (fun i hi hNO => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, fun j hj => absurd hj (Finset.notMem_empty j)⟩) hNO)
      A_win (hiWitCoord spec st₀ m₁ A_win) (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
      Base_all Finset.Subset.rfl pHi hpHi0 (K_fac := K_fac) (B_wit := C_b1_late * ((m₁ : ℝ) / (n : ℝ)))
      (le_trans (by norm_num) (le_max_left 2 _)) (mul_nonneg hCb10_l (div_nonneg (Nat.cast_nonneg _) hnPos.le))
      hPtFac hWitSumAll hcOldPos (min_le_left _ _) hBinv1 hOldGe hS1Ge hInvTgt A
    have hE2Empty16 : partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ (1 / 16 : ℝ) * G := by
      rw [hCompPE2 pHi ∅]
      have hWtStrip : (∑ a ∈ I_prom.filter (fun a => ∅ ⊆ edge_prom a), wt a.1.2 * ∏ i ∈ edge_prom a \ ∅, pHi i) ≤
          W_max * (∑ a ∈ I_prom, ∏ i ∈ edge_prom a, pHi i) := by
        rw [Finset.mul_sum]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
        exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
          (hWtB a.1.2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp ha).1).2).1).1).2 (Finset.prod_nonneg fun _ _ => hpHi0 _)
      have hBnd2 : C_wt_l * C_e2_l * ((m₁ : ℝ) / (n : ℝ)) * (egloL n / c_step_g) ≤ 1 / 16 := by
        have hE2 := hNe2 n hnE2
        have hLLog : egloL n ≤ (Real.log (n : ℝ)) ^ 2 := by have hSq := egloL_sq_eq_log (by omega : 1 ≤ n); nlinarith only [hSq, hLGe1, hLogGe1]
        have h1 : 32 * C_wt_l * C_e2_l / c_step_g * egloL n ≤ (n : ℝ) ^ δ :=
          le_trans (mul_le_mul (le_trans (le_add_of_nonneg_right zero_le_one : 32 * C_wt_l * C_e2_l / c_step_g ≤ 32 * C_wt_l * C_e2_l / c_step_g + 1) (le_max_left _ _)) hLLog hLPos.le
            (le_trans (add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCwtl0_l) hCe2_0_l) hcStepPos.le) zero_le_one) (le_max_left _ _))) hE2
        have hProd : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) ≤ 1 := by
          rw [← Real.rpow_add hnPos]; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by dsimp [δ, γ]; have hγ : 0 < p.eta1 / (16 * (q.Mfac : ℝ)) := (by have := p.eta1_pos; have := q.Mfac_pos; positivity); linarith only [hγ])
        have hM := mul_le_mul h1 hm₁DivN (div_nonneg (Nat.cast_nonneg _) hnPos.le) (Real.rpow_nonneg hnPos.le _)
        linarith only [hM, show 32 * (C_wt_l * C_e2_l * ((m₁ : ℝ) / (n : ℝ)) * (egloL n / c_step_g)) = (32 * C_wt_l * C_e2_l / c_step_g * egloL n) * ((m₁ : ℝ) / (n : ℝ)) by ring, hProd]
      have hRaw := (hPromCall ∅).1 rfl; try dsimp only at hRaw
      calc _ ≤ W_max * (C_e2_l * ((m₁ : ℝ) / (n : ℝ)) * V_tgt) := by
            refine le_trans hWtStrip (mul_le_mul_of_nonneg_left (le_trans hRaw ?_) hW0)
            dsimp only [C_e2_l, V_tgt, P_fac_tgt]; exact le_of_eq (by ring)
        _ = (C_e2_l * ((m₁ : ℝ) / (n : ℝ))) * (W_max * V_tgt) := by ring
        _ ≤ (C_e2_l * ((m₁ : ℝ) / (n : ℝ))) * ((C_wt_l * egloL n / c_step_g) * G) := mul_le_mul_of_nonneg_left hWtVtgtToG (mul_nonneg hCe2_0_l (div_nonneg (Nat.cast_nonneg _) hnPos.le))
        _ = (C_wt_l * C_e2_l * ((m₁ : ℝ) / (n : ℝ)) * (egloL n / c_step_g)) * G := by ring
        _ ≤ (1 / 16 : ℝ) * G := mul_le_mul_of_nonneg_right hBnd2 hGPos
    have hE2EmptyL : partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ C_lhi_tot * V_ref := by
      rw [hCompPE2 pHi ∅]
      have hWtStrip : (∑ a ∈ I_prom.filter (fun a => ∅ ⊆ edge_prom a), wt a.1.2 * ∏ i ∈ edge_prom a \ ∅, pHi i) ≤
          W_max * (∑ a ∈ I_prom, ∏ i ∈ edge_prom a, pHi i) := by
        rw [Finset.mul_sum]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
        exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
          (hWtB a.1.2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp ha).1).2).1).1).2 (Finset.prod_nonneg fun _ _ => hpHi0 _)
      have hCe2Le : C_wt_l * C_e2_l ≤ C_lhi_tot := hCe2LeLhi
      have hRaw := (hPromCall ∅).1 rfl; try dsimp only at hRaw
      calc _ ≤ W_max * (C_e2_l * ((m₁ : ℝ) / (n : ℝ)) * V_tgt) := by
            refine le_trans hWtStrip (mul_le_mul_of_nonneg_left (le_trans hRaw ?_) hW0); dsimp only [C_e2_l, V_tgt, P_fac_tgt]; exact le_of_eq (by ring)
        _ ≤ C_e2_l * (W_max * V_tgt) := by
            have := mul_le_mul_of_nonneg_left hm₁DivLe1 (show 0 ≤ C_e2_l * (W_max * V_tgt) from mul_nonneg hCe2_0_l (mul_nonneg hW0 hVtgt0)); exact (le_of_eq (by ring)).trans (this.trans_eq (by ring))
        _ ≤ C_e2_l * (C_wt_l * V_ref) := mul_le_mul_of_nonneg_left hWtVtgtToRef hCe2_0_l
        _ ≤ C_lhi_tot * V_ref := by have := mul_le_mul_of_nonneg_right hCe2Le hVref0; exact (le_of_eq (by ring)).trans this
    have hE2NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 2) (w_hi 2) A ≤
        (C_wt_l * C_ep_l) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * V_ref := fun A hANE => by
      rw [hCompPE2 pHi A]
      by_cases hAd : d < A.card
      · have hEmp : I_prom.filter (fun x => A ⊆ edge_prom x) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
          have := Finset.card_le_card (Finset.mem_filter.mp hx).2; have := hDegProm x (Finset.mem_filter.mp hx).1; omega
        rw [hEmp, Finset.sum_empty]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCwtl0_l hCep0_l) (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hVref0
      · have hWtStrip : (∑ a ∈ I_prom.filter (fun a => A ⊆ edge_prom a), wt a.1.2 * ∏ i ∈ edge_prom a \ A, pHi i) ≤
            W_max * (∑ a ∈ I_prom.filter (fun a => A ⊆ edge_prom a), ∏ i ∈ edge_prom a \ A, pHi i) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
            (hWtB a.1.2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp ha).1).1).2).1).1).2 (Finset.prod_nonneg fun _ _ => hpHi0 _)
        have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
        have hPathLe : r_tgt.pathLen ≤ p.Mstk := r_tgt.len.2
        have hCw1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 C_stk1)
        have hMfacLe : (q.Mfac : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := le_self_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)) (by have := q.Mfac_ge_66; omega)
        have hBwitLe : 1 + C_b1_late * ((m₁ : ℝ) / (n : ℝ)) ≤ 1 + C_b1_late := by
          exact add_le_add (le_refl 1) (mul_le_of_le_one_right hCb10_l hm₁DivLe1)
        have hStep1 : (q.Mfac : ℝ) * ((A.card : ℝ) + 1) * (1 + C_b1_late * ((m₁ : ℝ) / (n : ℝ))) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r_tgt.pathLen) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) := by
          have h1 : (A.card : ℝ) ^ q.Mfac ≤ (d : ℝ) ^ q.Mfac := pow_le_pow_left₀ (Nat.cast_nonneg _) hACard _
          have h2 : C_w ^ r_tgt.pathLen ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCw1 hPathLe
          have hA0 : 0 ≤ (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
          have h3 : (q.Mfac : ℝ) * ((A.card : ℝ) + 1) * (1 + C_b1_late * ((m₁ : ℝ) / (n : ℝ))) ≤ (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) * (1 + C_b1_late) :=
            mul_le_mul (mul_le_mul hMfacLe (add_le_add hACard (le_refl 1)) (add_nonneg (Nat.cast_nonneg _) zero_le_one) (pow_nonneg (Nat.cast_nonneg _) _)) hBwitLe
              (add_nonneg zero_le_one (mul_nonneg hCb10_l (div_nonneg (Nat.cast_nonneg _) hnPos.le))) hA0
          have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (q.Mfac + 2 * p.Mstk + 2))) (pow_nonneg hKfac0_l q.Mfac)
          have h40 : 0 ≤ (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) * (1 + C_b1_late) * (2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2) * K_fac ^ q.Mfac :=
            mul_nonneg (mul_nonneg (mul_nonneg hA0 (add_nonneg zero_le_one hCb10_l)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_l _)
          exact mul_le_mul (mul_le_mul h4 h1 (pow_nonneg (Nat.cast_nonneg _) _) h40) h2 (pow_nonneg hCw0_l _) (mul_nonneg h40 (pow_nonneg (Nat.cast_nonneg _) _))
        have hPA := (hPromCall A).2 hANE; try dsimp only at hPA
        have hRhs0_l2 : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (add_nonneg zero_le_one hCb10_l)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_l _)) (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hCw0_l _)
        have hUnwt : (∑ x ∈ I_prom.filter (fun x => A ⊆ edge_prom x), ∏ i ∈ edge_prom x \ A, pHi i) ≤
            C_ep_l * (egloL n)^(7*q.Mfac) * (n:ℝ)^(-(p.eta1/12)) * V_tgt := by
          refine le_trans hPA ?_
          have := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hMicroBinv (mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (le_trans zero_le_one hBinv1)) hRhs0_l2) hVtgt0
          dsimp only [C_ep_l, V_tgt, P_fac_tgt, S1_tgt, C_w, RB2, p] at this ⊢
          exact (le_of_eq (by ring)).trans (this.trans_eq (by ring))
        have hWt := le_trans hWtStrip (mul_le_mul_of_nonneg_left hUnwt hW0)
        have hFin := mul_le_mul_of_nonneg_left hWtVtgtToRef (mul_nonneg (mul_nonneg hCep0_l (pow_nonneg hLPos.le (7 * q.Mfac))) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12))))
        exact hWt.trans ((le_of_eq (by ring)).trans (hFin.trans_eq (by ring)))
    -- EXACT weighted `k₀ > 0` mean-match via `stkRes_weighted_k0_pos_mean_match` (`E_bad = 0`!)
    have hNewInAO : ∀ f ∈ Base_k0, ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win := fun f hf j hj => by
      rcases hPtApprox j hj with ⟨hcA, _, _⟩
      have hfAll := (Finset.mem_filter.mp hf).1
      have hfG := (Finset.mem_filter.mp hfAll).1
      have hAct := (Finset.mem_filter.mp hfAll).2 (midSlot j) (by simp [midSlot])
      have hNotO : ¬ ∃ j' ∈ P_old, midSlot j = midSlot j' := fun ⟨j', hj', hEq⟩ => Finset.disjoint_left.mp hDisjP hj' (hMidInj hEq ▸ hj)
      unfold IsSlotActiveAt at hAct; rw [if_neg hNotO] at hAct
      exact (mem_seqGridActiveOpen_iff spec st₀ A_win _).mpr ⟨⟨_, hcA⟩, Finset.mem_inter.mpr ⟨hAct, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j) (by simp [midSlot]))⟩⟩
    let pF : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Fin r_tgt.pathLen → ℝ := fun f j =>
      if h : f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win then pHi (hiPtCoord spec st₀ m₁ A_win (f (midSlot j)) h) else 0
    have hValEq : partialExpect pHi (H_hi 0) (w_hi 0) ∅ = ∑ f ∈ Base_k0, wt f * (∏ j ∈ P_new, pF f j) := by
      rw [hCompPE0 pHi ∅]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      let toDist : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → (Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) :=
        fun f => ⟨f, Fin.elim0⟩
      have hBij : Base_k0.image toDist = I_dist0 := by
        ext fw; simp only [Finset.mem_image, I_dist0, Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, pairAct0, placedNewPts, toDist]
        constructor
        · rintro ⟨f, hf, rfl⟩
          exact ⟨⟨hf, fun e => Fin.elim0 e, fun a => Fin.elim0 a⟩, fun u hu => by rcases hu with ⟨j, hj, rfl⟩; exact hNewInAO f hf j hj, fun e => Fin.elim0 e⟩
        · rintro ⟨⟨hf, _, _⟩, _, _⟩; exact ⟨fw.1, hf, Sigma.ext rfl (heq_of_eq (funext fun e => Fin.elim0 e))⟩
      refine ((Finset.sum_congr hBij.symm fun _ _ => rfl).trans (Finset.sum_image (g := toDist) (fun a _ b _ h => congrArg Sigma.fst h))).trans ?_
      refine Finset.sum_congr rfl fun f hf => ?_; congr 1
      have hfG := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
      have hfInj : Function.Injective f := (Finset.mem_filter.mp hfG).2.1
      have hEdEq : edgeFW0 (toDist f) = P_new.attach.image (fun j => hiPtCoord spec st₀ m₁ A_win (f (midSlot j.1)) (hNewInAO f hf j.1 j.2)) := by
        ext a; dsimp only [edgeFW0, seqGridHiEdge, placedNewPts, toDist]
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ, IsEmpty.exists_iff, or_false]
        constructor
        · rintro ⟨u, huA, rfl⟩; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
          refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]
        · rintro ⟨j, rfl⟩; refine ⟨⟨f (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hNewInAO f hf j.1 j.2, ?_⟩
          rw [dif_pos (hNewInAO f hf j.1 j.2)]
      rw [hEdEq, Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (hiPtCoord_injective _ _ h))))]
      rw [← Finset.prod_attach P_new]
      exact Finset.prod_congr rfl fun j _ => by dsimp [pF]; rw [dif_pos (hNewInAO f hf j.1 j.2)]
    have hPfB : ∀ f ∈ Base_k0, ∀ j ∈ P_new,
        (1 - 10 * ε_win) * stkResIdealFac hn M_dir RB2 r_tgt k₀ k j ≤ pF f j ∧
        pF f j ≤ (1 + 10 * ε_win) * stkResIdealFac hn M_dir RB2 r_tgt k₀ k j := fun f hf j hj => by
      rcases hPtApprox j hj with ⟨hcA, hLoJ, hUpJ⟩
      have hAO := hNewInAO f hf j hj
      have hfAll := (Finset.mem_filter.mp hf).1
      have hfG := (Finset.mem_filter.mp hfAll).1
      have hAct := (Finset.mem_filter.mp hfAll).2 (midSlot j) (by simp [midSlot])
      have hNotO : ¬ ∃ j' ∈ P_old, midSlot j = midSlot j' := fun ⟨j', hj', hEq⟩ => Finset.disjoint_left.mp hDisjP hj' (hMidInj hEq ▸ hj)
      unfold IsSlotActiveAt at hAct; rw [if_neg hNotO] at hAct
      have hxF : f (midSlot j) ∈ st₀.openSet ∩ spec.cellPts (band3RegionResCell (r_tgt.template.region (midSlot j))) :=
        Finset.mem_inter.mpr ⟨hAct, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j) (by simp [midSlot]))⟩
      have hEqP : pF f j = seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl ⟨⟨_, hcA⟩, ⟨f (midSlot j), hxF⟩⟩) := by
        dsimp only [pF, pHi]; rw [dif_pos hAO]; exact pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi ⟨_, hcA⟩ _ hxF hAO
      rw [hEqP]; exact ⟨hLoJ, hUpJ⟩
    have hMeanMatch : |partialExpect pHi (H_hi 0) (w_hi 0) ∅ - v_center| ≤ (1 / 16 : ℝ) * G := by
      have hBndMM := hNmm n hnMm
      have hM1 : (q.Mfac : ℝ) * (10 * ε_win) ≤ 1 / 4 := by
        have hC : 40 * (q.Mfac : ℝ) ≤ C_mm := by
          have hRem0 : 0 ≤ 64 * C_wt_l * (40 * (q.Mfac : ℝ) * (C_e0_l + 1) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 1) / c_step_g + 40 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) + 1 :=
            add_nonneg (add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCwtl0_l) (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (add_nonneg hCe0_0_l zero_le_one)) (mul_nonneg (by norm_num) (by positivity))) zero_le_one)) hcStepPos.le) (mul_nonneg (by norm_num) (by positivity))) zero_le_one
          dsimp only [C_mm]; linarith only [hRem0]
        have h1 : 40 * (q.Mfac : ℝ) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hLogGe1)) (le_trans (mul_le_mul_of_nonneg_right hC (by positivity)) hBndMM)
        have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
        rw [hEq, show (q.Mfac : ℝ) * (10 * (1 / (n : ℝ) ^ δ)) = (10 * (q.Mfac : ℝ)) / (n : ℝ) ^ δ by ring, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h1]
      have hCtrEq' : v_center = (∑ f ∈ Base_k0, wt f) * (∏ j ∈ P_new, stkResIdealFac hn M_dir RB2 r_tgt k₀ k j) := by
        have hC := hCenterPos hk0Z
        have hEqB : Base_k0 = (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).filter (fun f =>
            (∀ i : Fin (2 * r_tgt.pathLen + 1), i.1 ≠ 0 → IsSlotActiveAt st₀ (stkResPOld r_tgt k₀) i (f i)) ∧
            (∀ i ∈ r_tgt.template.nonRootOpenSlots, siteStateSig st₀ (f i) = r_tgt.template.sig i)) := by
          ext f; simp only [Base_k0, Base_all, Finset.mem_filter, P_old]; exact and_assoc
        rw [hEqB]; exact hC
      have hMM := stkRes_weighted_k0_pos_mean_match hn q r_tgt P_new Base_k0 Base_k0 Finset.Subset.rfl wt hW0
        (fun f hf => hWtB f (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1)
        (by dsimp [ε_win]; positivity) hM1 (partialExpect pHi (H_hi 0) (w_hi 0) ∅) 0 v_center le_rfl
        hCtrEq' ⟨pF, hValEq, hPfB⟩ (by rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero])
      have hLLog : egloL n ≤ (Real.log (n : ℝ)) ^ 2 := by have hSq := egloL_sq_eq_log (by omega : 1 ≤ n); nlinarith only [hSq, hLGe1, hLogGe1]
      have hC : 64 * C_wt_l * (20 * (q.Mfac : ℝ) * C_e0_l) / c_step_g ≤ C_mm := by
        dsimp only [C_mm]
        have hA : 20 * (q.Mfac : ℝ) * C_e0_l ≤ 40 * (q.Mfac : ℝ) * (C_e0_l + 1) := by exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) (le_add_of_nonneg_right zero_le_one) hCe0_0_l (by positivity)
        have hB' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (show 20 * (q.Mfac : ℝ) * C_e0_l ≤ 40 * (q.Mfac : ℝ) * (C_e0_l + 1) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 1 by linarith only [hA, show 0 ≤ 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 1 by positivity]) (mul_nonneg (by norm_num) hCwtl0_l : 0 ≤ 64 * C_wt_l)) hcStepPos.le
        linarith only [hB', show 0 ≤ 40 * ((q.Mfac : ℝ) + ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 1 by positivity]
      have h1 : 64 * C_wt_l * (20 * (q.Mfac : ℝ) * C_e0_l) / c_step_g * egloL n ≤ (n : ℝ) ^ δ :=
        le_trans (mul_le_mul hC hLLog hLPos.le (le_trans (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCwtl0_l) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCe0_0_l)) hcStepPos.le) hC)) hBndMM
      have hFrac : 20 * (q.Mfac : ℝ) * ε_win * C_e0_l * (C_wt_l * egloL n / c_step_g) ≤ 1 / 16 := by
        have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
        rw [hEq, show 20 * (q.Mfac : ℝ) * (1 / (n : ℝ) ^ δ) * C_e0_l * (C_wt_l * egloL n / c_step_g) =
            (C_wt_l * (20 * (q.Mfac : ℝ) * C_e0_l) / c_step_g * egloL n) / (n : ℝ) ^ δ by ring,
            div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
        linarith only [h1, (Real.rpow_pos_of_pos hnPos δ), show 64 * (C_wt_l * (20 * (q.Mfac : ℝ) * C_e0_l) / c_step_g * egloL n) =
            64 * C_wt_l * (20 * (q.Mfac : ℝ) * C_e0_l) / c_step_g * egloL n by ring]
      calc |partialExpect pHi (H_hi 0) (w_hi 0) ∅ - v_center|
          ≤ 20 * (q.Mfac : ℝ) * ε_win * (W_max * ((Base_k0.card : ℝ) * (∏ j ∈ P_new, stkResIdealFac hn M_dir RB2 r_tgt k₀ k j))) := by linarith only [hMM]
        _ ≤ 20 * (q.Mfac : ℝ) * ε_win * (C_e0_l * (W_max * V_tgt)) := by
            have hA := mul_le_mul_of_nonneg_left hBaseK0IdealLe hW0
            exact mul_le_mul_of_nonneg_left (hA.trans_eq (by ring)) (by dsimp [ε_win]; positivity)
        _ ≤ 20 * (q.Mfac : ℝ) * ε_win * (C_e0_l * ((C_wt_l * egloL n / c_step_g) * G)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWtVtgtToG hCe0_0_l) (by dsimp [ε_win]; positivity)
        _ = (20 * (q.Mfac : ℝ) * ε_win * C_e0_l * (C_wt_l * egloL n / c_step_g)) * G := by ring
        _ ≤ (1 / 16 : ℝ) * G := mul_le_mul_of_nonneg_right hFrac hGPos
    let eHiVal : ℝ := C_lhi_tot * V_ref
    let e'HiVal : ℝ := (C_wt_l * C_ep_l) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * V_ref
    have heHi0 : 0 ≤ eHiVal := mul_nonneg hClhiPos.le hVref0
    have he'Hi0 : 0 ≤ e'HiVal := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCwtl0_l hCep0_l) (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hVref0
    have he'HiLe : e'HiVal ≤ eHiVal := mul_le_mul_of_nonneg_right hEpToLate hVref0
    let E_hi : Fin 3 → ℝ := ![eHiVal, 0, eHiVal]
    let E'_hi : Fin 3 → ℝ := ![e'HiVal, 0, e'HiVal]
    have hE'Hi0 : ∀ j : Fin 3, 0 ≤ E'_hi j := fun j => by fin_cases j; exact he'Hi0; exact le_rfl; exact he'Hi0
    have hE'HiLe : ∀ j : Fin 3, E'_hi j ≤ E_hi j := fun j => by fin_cases j; exact he'HiLe; exact le_rfl; exact he'HiLe
    refine ⟨H_hi, w_hi, E_hi, E'_hi, hCompW0, hCompDeg, hE'Hi0, hE'HiLe, ?_, ?_, ?_, hMeanMatch, ?_, ?_⟩
    · intro j; fin_cases j
      · exact hE0Empty
      · change partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ 0; rw [hEHi1Z ∅]
      · exact hE2EmptyL
    · intro j A hANE; fin_cases j
      · exact hE0NE A hANE
      · change partialExpect pHi (H_hi 1) (w_hi 1) A ≤ 0; rw [hEHi1Z A]
      · exact hE2NE A hANE
    · intro j; fin_cases j
      · exact hKvLate _ _ heHi0 he'Hi0 le_rfl le_rfl
      · change kvConst d * Real.sqrt (E_hi 1 * E'_hi 1) * lam ^ d ≤ (1 / 72 : ℝ) * G
        have hZ : kvConst d * Real.sqrt (E_hi 1 * E'_hi 1) * lam ^ d = 0 := by simp [E_hi, E'_hi]
        rw [hZ]; exact mul_nonneg (by norm_num) hGPos
      · exact hKvLate _ _ heHi0 he'Hi0 le_rfl le_rfl
    · rw [hEHi1Z ∅, zero_add]; exact hE2Empty16
    · intro s hPosS hStop _ hNotFailS
      rcases hEnvS s hPosS hStop with ⟨hGoodS, hVE_s, hTE_s⟩
      have hInvEnd := seqGridSample_disjoint_and_fullBand1Invariant hmLe hn hPosS hGoodS hNotFailS hDisj0 hInv1_0 m₁ le_rfl
      let stEnd := (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st
      rcases seqGridSample_deterministic_sandwich hmLe hn hPosS hGoodS hNotFailS hVE_s hTE_s with ⟨hGoal1, hGoal2, _, hGoal4, _, _, _⟩
      have hValidInAll : ∀ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt,
          IsStkStateValidRes r_tgt.template stEnd f → f ∈ Base_all ∧ f ∈ BaseAct := fun f hfG hV => by
        have hMic := (isStkStateValidRes_iff_microscopic hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 r_tgt.template stEnd hInvEnd.2.1 f).mp hV
        have hNewAct : ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win ∧ f (midSlot j) ∈ SeqGridPlacedHi s := fun j hj => by
          have hPl := hMic.2.1 (f (midSlot j)) (Finset.mem_image.mpr ⟨midSlot j, hPlEq ▸ Finset.mem_image_of_mem _ (Finset.mem_union_right _ hj), rfl⟩)
          have hCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j) (by simp [midSlot]))
          have hNot0 : f (midSlot j) ∉ st₀.placed := fun hIn0 => Finset.notMem_empty _ (hPlEmp0 _ (hNewEqK0 j hj).ge ▸ Finset.mem_inter.mpr ⟨hIn0, hCell⟩)
          have hInHi : f (midSlot j) ∈ SeqGridPlacedHi s := (Finset.mem_union.mp (hGoal1 m₁ le_rfl hPl)).resolve_left hNot0
          have hPtT : seqGridPtHi s (f (midSlot j)) = true := (mem_seqGridPlacedHi_iff_ptHi s _).mp hInHi
          have hAct : f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win := by
            by_contra hNA; rw [seqGridPtHi_eq_false_of_notMem_activeOpen s hNA] at hPtT; cases hPtT
          exact ⟨hAct, hInHi⟩
        have hfAll : f ∈ Base_all := Finset.mem_filter.mpr ⟨hfG, fun i hi0 => by
          dsimp only [IsSlotActiveAt]; split_ifs with hO
          · rcases hO with ⟨j, hjO, rfl⟩
            have hPl := hMic.2.1 (f (midSlot j)) (Finset.mem_image.mpr ⟨midSlot j, hPlEq ▸ Finset.mem_image_of_mem _ (Finset.mem_union_left _ hjO), rfl⟩)
            rcases Finset.mem_union.mp (hGoal1 m₁ le_rfl hPl) with hIn0 | hInHi
            · exact hIn0
            · exfalso
              have hPtT : seqGridPtHi s (f (midSlot j)) = true := (mem_seqGridPlacedHi_iff_ptHi s _).mp hInHi
              have hAct : f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win := by
                by_contra hNA; rw [seqGridPtHi_eq_false_of_notMem_activeOpen s hNA] at hPtT; cases hPtT
              rcases (mem_seqGridActiveOpen_iff spec st₀ A_win _).mp hAct with ⟨⟨c', hc'A⟩, hxC'⟩
              have hCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j) (by simp [midSlot]))
              have hEqC : c' = band3RegionResCell (r_tgt.template.region (midSlot j)) :=
                (Finset.mem_filter.mp (Finset.mem_inter.mp hxC').2).2.symm.trans (Finset.mem_filter.mp hCell).2
              exact notMem_activeCells_of_ge_exitTick hk0LtN (hOldFrozen j hjO).1 (hEqC ▸ hASub hc'A)
          · by_cases hPl : r_tgt.template.isPlaced i = true
            · unfold Band3PathTemplateRes.isPlaced at hPl; split_ifs at hPl with hOdd
              · have hjN : (⟨i.1 / 2, by have : i.1 < 2 * r_tgt.pathLen + 1 := i.2; omega⟩ : Fin r_tgt.pathLen) ∈ P_new :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl, fun hInO => hO ⟨⟨i.1 / 2, by have : i.1 < 2 * r_tgt.pathLen + 1 := i.2; omega⟩, hInO, Fin.ext (by dsimp [midSlot]; omega)⟩⟩
                have hEqI : midSlot (⟨i.1 / 2, by have : i.1 < 2 * r_tgt.pathLen + 1 := i.2; omega⟩ : Fin r_tgt.pathLen) = i := Fin.ext (by dsimp [midSlot]; omega)
                have hAct := (hNewAct _ hjN).1; rw [hEqI] at hAct
                rcases (mem_seqGridActiveOpen_iff spec st₀ A_win _).mp hAct with ⟨_, hxC⟩; exact (Finset.mem_inter.mp hxC).1
            · have hiOp : i ∈ r_tgt.template.nonRootOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hPl⟩, hi0⟩
              have hOpEnd := hMic.1 (f i) (Finset.mem_image_of_mem _ hiOp)
              have hSub0 := hGoal2 0 m₁ (Nat.zero_le m₁) le_rfl
              have hInitSt : (s.ω_seq ⟨0, Nat.lt_succ_of_le (le_trans (Nat.zero_le m₁) hmLe)⟩).st = st₀ := congrArg (fun x => x.st) (seqGridProbSpace_prob_pos_steps hmLe hPosS).1
              dsimp only at hSub0; rw [hInitSt] at hSub0; exact hSub0 hOpEnd⟩
        exact ⟨hfAll, Finset.mem_filter.mpr ⟨hfAll, fun j hj => (hNewAct j hj).1⟩⟩
      have hPartA := seqGridSample_upper_microscopic_sandwich hmLe hn hPosS hGoodS hNotFailS hVE_s hTE_s m₁ le_rfl
        Base_k0 wt (fun f hf => (hWtB f (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1).1) placedNewPts
        (fun f hf u hu => by
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
          have hfG := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
          have hCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j) (by simp [midSlot]))
          exact fun hIn0 => Finset.notMem_empty _ (hPlEmp0 _ (hNewEqK0 j hj).ge ▸ Finset.mem_inter.mpr ⟨hIn0, hCell⟩))
        (fun _ => Fin.elim0) (fun _ => Fin.elim0) (fun _ _ e => Fin.elim0 e)
        stEnd rfl (IsStkStateValidRes r_tgt.template stEnd)
        (fun f _ hV u hu => by
          have hMic := (isStkStateValidRes_iff_microscopic hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 r_tgt.template stEnd hInvEnd.2.1 f).mp hV
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
          exact hMic.2.1 _ (Finset.mem_image.mpr ⟨midSlot j, hPlEq ▸ Finset.mem_image_of_mem _ (Finset.mem_union_right _ hj), rfl⟩))
        (fun _ _ _ e => Fin.elim0 e) (fun _ _ _ e => Fin.elim0 e)
      let PromF := (Base_all \ Base_k0).filter (IsStkStateValidRes r_tgt.template stEnd)
      have hPromEx : ∀ f ∈ PromF, ∃ x ∈ I_prom, x.1.2 = f ∧ (∏ i ∈ edge_prom x, bitReal (seqGridPiHiFin s i)) = 1 := fun f hf => by
        rcases Finset.mem_filter.mp hf with ⟨hfSD, hV⟩
        rcases Finset.mem_sdiff.mp hfSD with ⟨hfAll, hfNotK0⟩
        have hfG := (Finset.mem_filter.mp hfAll).1
        have hfAct : f ∈ BaseAct := (hValidInAll f hfG hV).2
        have hMic := (isStkStateValidRes_iff_microscopic hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 r_tgt.template stEnd hInvEnd.2.1 f).mp hV
        have hExDiff : ∃ i ∈ r_tgt.template.nonRootOpenSlots, ∃ d : PaperBand1DirIdx p.R0, siteStateSig st₀ (f i) d ≠ r_tgt.template.sig i d := by
          by_contra hAll; push Not at hAll
          exact hfNotK0 (Finset.mem_filter.mpr ⟨hfAll, fun i hi => funext fun d => hAll i hi d⟩)
        rcases hExDiff with ⟨i, hiOp, d, hNeSig⟩
        set l := band1LineOfPtDir d (f i)
        have hOp0 : f i ∈ st₀.openSet := by
          have hSub0 := hGoal2 0 m₁ (Nat.zero_le m₁) le_rfl
          have hInitSt : (s.ω_seq ⟨0, Nat.lt_succ_of_le (le_trans (Nat.zero_le m₁) hmLe)⟩).st = st₀ := congrArg (fun x => x.st) (seqGridProbSpace_prob_pos_steps hmLe hPosS).1
          dsimp only at hSub0; rw [hInitSt] at hSub0; exact hSub0 (hMic.1 (f i) (Finset.mem_image_of_mem _ hiOp))
        have hSt0Le1 : (st₀.lineState l).1 ≤ 1 := by
          by_contra hGt; have hLt3 := (st₀.lineState l).2
          exact Finset.disjoint_left.mp (hInv1_0.1 l (Fin.ext (show (st₀.lineState l).1 = 2 by omega))) hOp0 (mem_latticeLinePts_band1LineOfPtDir d (f i))
        have hMonoL : (st₀.lineState l).1 ≤ (stEnd.lineState l).1 := (hGoal4 l).1 m₁ le_rfl
        have hSigT : r_tgt.template.sig i d = true := by
          cases hTd : r_tgt.template.sig i d
          · exfalso; have hEnd0 : (stEnd.lineState l).1 = 0 := hMic.2.2.2 i hiOp d hTd
            have hSig0 : siteStateSig st₀ (f i) d = false := by
              unfold siteStateSig; rw [decide_eq_false_iff_not]; intro h; have h1V : (st₀.lineState l).1 = 1 := congrArg Fin.val h; omega
            exact hNeSig (hSig0.trans hTd.symm)
          · rfl
        have hEnd1 : (stEnd.lineState l).1 = 1 := hMic.2.2.1 i hiOp d hSigT
        have hSt0Z : (st₀.lineState l).1 = 0 := by
          have hNe1 : st₀.lineState l ≠ 1 := fun h1 => hNeSig (by unfold siteStateSig; rw [decide_eq_true_eq.mpr h1, hSigT])
          have : (st₀.lineState l).1 ≠ 1 := fun h => hNe1 (Fin.ext h); omega
        rcases (hGoal4 l).2.2.1 m₁ le_rfl (show (st₀.lineState l).1 < (stEnd.lineState l).1 by omega) with ⟨a, hWa, hWaPl⟩
        have hNotEx : ∀ u, a = Sum.inl u → u ∉ ({f i} : Finset (Fin n × Fin n)) := fun u hu hMem => by
          rw [Finset.mem_singleton.mp hMem] at hu
          exact Finset.disjoint_left.mp hInvEnd.1 (hMic.1 (f i) (Finset.mem_image_of_mem _ hiOp)) (hWaPl (f i) hu)
        have hCW := mem_seqGridCandWit_of_lineWitnessHi hWa hNotEx
        have hwAct : seqGridWitActive spec st₀ A_win (seqGridToWit l a) := by
          by_contra hNA; rw [seqGridWitHi_eq_false_of_not_active s hNA] at hCW; cases hCW.2
        let x : (Σ _ : (Σ _ : Fin (2 * r_tgt.pathLen + 1), PaperBand1DirIdx p.R0) × (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n),
            SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) := ⟨(⟨i, d⟩, f), seqGridToWit l a⟩
        refine ⟨x, Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr ⟨hiOp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSigT⟩⟩, hfAct⟩,
          Finset.mem_filter.mpr ⟨hCW.1, hwAct⟩⟩, rfl, ?_⟩
        refine Finset.prod_eq_one fun idx hIdx => ?_
        dsimp only [edge_prom, x] at hIdx; rw [dif_pos hUFin, dif_pos hwAct] at hIdx
        rcases Finset.mem_union.mp hIdx with hW | hP
        · rw [Finset.mem_singleton.mp hW, ← bitReal_seqGridWitHi_eq_coord hDisjCells s hwAct, hCW.2]; rfl
        · rcases Finset.mem_image.mp hP with ⟨j, hjF, rfl⟩
          have hjA : f (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win := (Finset.mem_filter.mp hjF).2
          rw [dif_pos hjA, show hiWitCoord spec st₀ m₁ A_win (Sum.inl (f (midSlot j.1))) hjA = hiPtCoord spec st₀ m₁ A_win (f (midSlot j.1)) hjA from rfl,
              ← bitReal_seqGridPtHi_eq_coord hDisjCells s hjA]
          have hPl := hMic.2.1 (f (midSlot j.1)) (Finset.mem_image.mpr ⟨midSlot j.1, hPlEq ▸ Finset.mem_image_of_mem _ (Finset.mem_union_right _ j.2), rfl⟩)
          have hCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j.1) (by simp [midSlot]))
          have hNot0 : f (midSlot j.1) ∉ st₀.placed := fun hIn0 => Finset.notMem_empty _ (hPlEmp0 _ (hNewEqK0 j.1 j.2).ge ▸ Finset.mem_inter.mpr ⟨hIn0, hCell⟩)
          have hPtT := (mem_seqGridPlacedHi_iff_ptHi s _).mp ((Finset.mem_union.mp (hGoal1 m₁ le_rfl hPl)).resolve_left hNot0)
          rw [hPtT]; rfl
      have hPartB : (∑ f ∈ PromF, wt f) ≤ hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s) := by
        let pickX : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) →
            (Σ _ : (Σ _ : Fin (2 * r_tgt.pathLen + 1), PaperBand1DirIdx p.R0) × (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n),
              SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) := fun f =>
          if h : f ∈ PromF then Classical.choose (hPromEx f h) else ⟨(⟨0, ⟨(paperBand1DirFinset_nonempty_of_one_le p.R0_pos).choose, (paperBand1DirFinset_nonempty_of_one_le p.R0_pos).choose_spec⟩⟩, f), Sum.inl (⟨0, hn⟩, ⟨0, hn⟩)⟩
        have hPickInj : ∀ f₁ ∈ PromF, ∀ f₂ ∈ PromF, pickX f₁ = pickX f₂ → f₁ = f₂ := fun f₁ h1 f₂ h2 hEq => by
          dsimp only [pickX] at hEq; rw [dif_pos h1, dif_pos h2] at hEq
          rw [← (Classical.choose_spec (hPromEx f₁ h1)).2.1, ← (Classical.choose_spec (hPromEx f₂ h2)).2.1, hEq]
        have hPickSub : PromF.image pickX ⊆ I_prom := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩
          dsimp only [pickX]; rw [dif_pos hf]; exact (Classical.choose_spec (hPromEx f hf)).1
        rw [← (hCompEval s).2.2]
        calc (∑ f ∈ PromF, wt f)
            = ∑ f ∈ PromF, wt (pickX f).1.2 * ∏ i ∈ edge_prom (pickX f), bitReal (seqGridPiHiFin s i) :=
              Finset.sum_congr rfl fun f hf => by dsimp only [pickX]; rw [dif_pos hf, (Classical.choose_spec (hPromEx f hf)).2.1, (Classical.choose_spec (hPromEx f hf)).2.2, mul_one]
          _ = ∑ x ∈ PromF.image pickX, wt x.1.2 * ∏ i ∈ edge_prom x, bitReal (seqGridPiHiFin s i) := by rw [Finset.sum_image (fun a ha b hb h => hPickInj a ha b hb h)]
          _ ≤ ∑ x ∈ I_prom, wt x.1.2 * ∏ i ∈ edge_prom x, bitReal (seqGridPiHiFin s i) :=
              Finset.sum_le_sum_of_subset_of_nonneg hPickSub fun x hx _ => mul_nonneg (hWtB x.1.2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx).1).2).1).1).1 (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)
      have hCountEq : (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt stEnd, wt f) =
          (∑ f ∈ Base_k0.filter (IsStkStateValidRes r_tgt.template stEnd), wt f) + (∑ f ∈ PromF, wt f) := by
        unfold stkResValidSet
        have hSubA : (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).filter (IsStkStateValidRes r_tgt.template stEnd) ⊆
            Base_all.filter (IsStkStateValidRes r_tgt.template stEnd) := fun f hf =>
          Finset.mem_filter.mpr ⟨(hValidInAll f (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2).1, (Finset.mem_filter.mp hf).2⟩
        have hEqA : (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).filter (IsStkStateValidRes r_tgt.template stEnd) =
            Base_all.filter (IsStkStateValidRes r_tgt.template stEnd) :=
          Finset.Subset.antisymm hSubA (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        rw [hEqA, ← Finset.sum_union (Finset.disjoint_left.mpr fun f h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1)]
        congr 1; ext f; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, PromF]
        constructor
        · rintro ⟨hfA, hV⟩; by_cases hK : f ∈ Base_k0; exact Or.inl ⟨hK, hV⟩; exact Or.inr ⟨⟨hfA, hK⟩, hV⟩
        · rintro (⟨hK, hV⟩ | ⟨⟨hfA, _⟩, hV⟩); exact ⟨(Finset.mem_filter.mp hK).1, hV⟩; exact ⟨hfA, hV⟩
      have hC := hCompEval s
      rw [hCountEq, ← hC.1, ← hC.2.1]; linarith only [hPartA, hPartB]

/-! ### 3c. Unified Weighted Late-Window (`k₁ < k ≤ k_act`) Lower 9-Polynomial Discharge -/

end NoThreeInLine.Closure
